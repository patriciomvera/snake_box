import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85769020735499) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8486466129995403804700) (lf 1351717) (lf 1351717)) (node (lf 13289160840) (lf 963875881829974080) (lf 13289160840) (lf 13289160840)) (node (lf 2056439) (lf 16845832296) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 954863185621057590) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 954857686116761644) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1008923972731666518) (lf 14698602707) (lf 14698602707)) (node (lf 3293443) (lf 5903624713299868942348) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 105561572507659) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1008905281033994292) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 1103464381473275916) (lf 14832853197) (lf 14832853197)) (node (lf 3391797) (lf 8191102047635353419796) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 123154363039840) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 1008911876090232890) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1130534358689366042) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 999887085186564128) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597573) (lf 918828887084204043) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 1035933474525855808) (lf 1679437) (lf 1679437)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552835717) (lf 100064014286859) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 9150620983040286703660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 1035947769519194202) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 675616916899020812) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 981901276059746388) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1116992771199549494) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 1130488178797658132) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440961) (lf 8191075027137100775446) (lf 3440961) (lf 3440961))) (node (node (lf 8117288054694580748428) (lf 136347495776267) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235326147) (lf 1026937269984591930) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 1130494776941264932) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506547) (lf 891803992664358950) (lf 3506547) (lf 3506547)))) (node (node (node (lf 4630585349) (lf 98959939239947) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 819749698637578284) (lf 15503515811) (lf 15503515811)) (node (lf 5436465223) (lf 1008918473831350348) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 6493920521460625080328) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695883) (lf 126450682773511) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1008905279020417076) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631495) (lf 1117019159881777254) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162395) (lf 891813890684928012) (lf 3162395) (lf 3162395))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 918834386655871030) (lf 12953526453) (lf 12953526453)) (node (lf 193520556818464) (lf 1130488178931875862) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178833) (lf 8191246163922941165590) (lf 3178833) (lf 3178833))) (node (node (lf 4362346527) (lf 8412526031313100505116) (lf 4362346527) (lf 4362346527)) (node (lf 15369543875) (lf 119855223881786) (lf 15369543875) (lf 15369543875)) (node (lf 876621) (lf 138001058676774) (lf 876621) (lf 876621)) (node (lf 3506559) (lf 909835981749305414) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1105927) (lf 1035926879402246196) (lf 1105927) (lf 1105927)) (node (lf 101166882275492) (lf 8412580083304722071596) (lf 101166882275492) (lf 101166882275492)) (node (lf 12396644407632502292496) (lf 1008922871877861460) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 7305631303900850290696) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 963875882702389312) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 918833287144243252) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 134702523547656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 6272586620770541846548) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 1035947770123173978) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362559519) (lf 981884781439172662) (lf 4362559519) (lf 4362559519)) (node (lf 15369789603) (lf 1130525562327777302) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 738678306798600224) (lf 3359067) (lf 3359067))) (node (node (lf 123158188531856) (lf 1035913683047759900) (lf 123158188531856) (lf 123158188531856)) (node (lf 56630687948871) (lf 8043699256020504772672) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248936113) (lf 138000118448170) (lf 17248936113) (lf 17248936113)) (lf 85770967138332)))) (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 1008892085552283676) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 981890278997311552) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056419) (lf 138001863278660) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 1008906381149601846) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 963864885371519020) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1035945569153761366) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 1008918476045942860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387137825643986964) (lf 1035926878798266420) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 1130494775330652172) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 101165002719252) (lf 3359031) (lf 3359031))) (node (node (lf 1279038238836817932) (lf 125351439925259) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620096901296) (lf 1116998268757737530) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 57731273252903) (lf 1130494776672829472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342697) (lf 828759099599880230) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 1026915279751708683) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 8412526040109193527340) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167996941) (lf 105561572851776) (lf 5167996941) (lf 5167996941)) (node (lf 8523800679) (lf 134706147213392) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046280383705464964) (lf 105562444922938) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1116987274044571692) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 1026943867457142880) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 117110136348821) (lf 1026937272333533268) (lf 117110136348821) (lf 117110136348821)) (node (lf 828762948696850582) (lf 7896071254737473241142) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 105785658228184424395685918) (lf 1130493676355878932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178821) (lf 738672809240461334) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615890572) (lf 9329164394) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 981902372551442490) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 138001058660388) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 909820590197129258) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 864790093830291508) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 981879282807029804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1026932873683042380) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 8191020976244990836744) (lf 25233924214) (lf 25233924214))) (node (node (lf 927837190414745734) (lf 9329000506) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 35737416605713) (lf 1116991671687921716) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101255893) (lf 1103463281693196296) (lf 15101255893) (lf 15101255893)) (node (lf 3293467) (lf 8191246158425383026700) (lf 3293467) (lf 3293467))) (node (node (lf 963870385950048390) (lf 1035945571099918422) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1116998273120780468) (lf 8043735279319965663286) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101321377) (lf 1130493676490096662) (lf 15101321377) (lf 15101321377)) (node (lf 3293521) (lf 6272613645666841002010) (lf 3293521) (lf 3293521))) (node (node (lf 6509830173) (lf 819740897981153308) (lf 6509830173) (lf 6509830173)) (node (lf 15369609413) (lf 1117015860944044090) (lf 15369609413) (lf 15369609413)) (node (lf 630829) (lf 1130514568285077542) (lf 630829) (lf 630829)) (node (lf 105562176487435) (lf 8781650087062056714310) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 581639) (lf 1116991671687872523) (lf 581639) (lf 581639)) (node (lf 101166882259080) (lf 864785694911365164) (lf 101166882259080) (lf 101166882259080)) (node (lf 1513262256791060496) (lf 1026937271729553492) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 8523735135) (lf 828753600028393480) (lf 8523735135) (lf 8523735135))) (node (node (lf 11879456905) (lf 1008911876090232843) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 9150539922645040398388) (lf 12953460881) (lf 12953460881)) (node (lf 1558295504352788506) (lf 1130512367248523272) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 6125039689778361270292) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 1117012563684425818) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523358255) (lf 1008906380545622070) (lf 8523358255) (lf 8523358255)) (node (lf 1876069) (lf 1130491477735243802) (lf 1876069) (lf 1876069)) (node (lf 3162463) (lf 7305658338692754096160) (lf 3162463) (lf 3162463))) (node (node (lf 3422855203) (lf 8412580074508629049372) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768159698950) (lf 9150503900445091135552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17181819056) (lf 138001058758704) (lf 17181819056) (lf 17181819056)) (lf 864776899690758172)))) (node (node (node (node (lf 286739) (lf 810742494416699403) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 9150611967044938924060) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 8486511185782886891584) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 134703462613062) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 1026920777309929483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3020201997) (lf 981879285223211052) (lf 3020201997) (lf 3020201997)) (node (lf 1531270608053633044) (lf 1117010363788755030) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465171) (lf 1117004866834595916) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 918834384642457654) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 999880488116797460) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638235) (lf 125352782102535) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602263833815416992) (lf 1026932871938015290) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798918) (lf 1130512368859136032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162479) (lf 909828290939273254) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 1116987274648551468) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 7084369473998944649260) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793849485) (lf 8486466156383682871372) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 1130534363252768862) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 116553870163979) (lf 647199) (lf 647199)) (node (lf 385067) (lf 7896026217641687826484) (lf 385067) (lf 385067)) (node (lf 12618104422856248573974) (lf 123153758896224) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 7453205258689818394636) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248530) (lf 116555346771979) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1107986675685179542) (lf 8486367065097252634678) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008928926708973774) (lf 134702523645972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 117654858416186) (lf 55531042086981) (lf 55531042086981)) (node (lf 197919140266084) (lf 137999715794980) (lf 197919140266084) (lf 197919140266084)) (node (lf 3539321) (lf 999907981276201030) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 954862086377865268) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 94565114003500) (lf 12416589991) (lf 12416589991)) (node (lf 7449862223) (lf 112158642618444) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 6493929528659879837704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3288473613) (lf 9060728890) (lf 3288473613) (lf 3288473613)) (node (lf 1369129474381430800) (lf 8265006135112823734324) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950551) (lf 1130488177992351752) (lf 16711950551) (lf 16711950551)) (node (lf 3440925) (lf 6493929535256949604372) (lf 3440925) (lf 3440925))) (node (node (lf 2214780937) (lf 1117010364392734806) (lf 2214780937) (lf 2214780937)) (node (lf 12953559221) (lf 954863185017077814) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 720660608143589402) (lf 3424597) (lf 3424597))) (node (node (lf 6510092321) (lf 8412535038512355262492) (lf 6510092321) (lf 6510092321)) (node (lf 15369543813) (lf 1117018059967332410) (lf 15369543813) (lf 15369543813)) (node (lf 61030076833871) (lf 134701315325990) (lf 61030076833871) (lf 61030076833871)) (lf 136348502523915))) (node (node (node (lf 1630343) (lf 100064618299446) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 8265060173910305767468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5704933443) (lf 8412697199984778100822) (lf 5704933443) (lf 5704933443)) (node (lf 2105569) (lf 891813890416492552) (lf 2105569) (lf 2105569))) (node (node (lf 1543675923) (lf 1035933474257109003) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 8412679166894570913844) (lf 3557187619) (lf 3557187619)) (node (lf 120410684874907) (lf 137997836746760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7305631310497920057364) (lf 3195179) (lf 3195179))) (node (node (lf 85772310036618) (lf 1026943869403299936) (lf 85772310036618) (lf 85772310036618)) (node (lf 8523276335) (lf 1035927976967716918) (lf 8523276335) (lf 8523276335)) (node (lf 57731139018789) (lf 1130500273828397082) (lf 57731139018789) (lf 57731139018789)) (node (lf 3318163) (lf 792721502327144480) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 954868681233039424) (lf 15503909063) (lf 15503909063)) (node (lf 811059) (lf 1130525564072607792) (lf 811059) (lf 811059)) (lf 963856091224653852)))) (node (node (node (node (lf 1106053) (lf 819749699509993516) (lf 1106053) (lf 1106053)) (node (lf 125906229436579) (lf 85770363551772) (lf 125906229436579) (lf 125906229436579)) (node (lf 927853687049044106) (lf 8486529200181396406336) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 1103512763877933126) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 100062672109579) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1026915280154820652) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916693) (lf 1026940568922259546) (lf 14295916693) (lf 14295916693)) (node (lf 3326217) (lf 8781316788803793485836) (lf 3326217) (lf 3326217))) (node (node (lf 5704425477) (lf 112158642372619) (lf 5704425477) (lf 5704425477)) (node (lf 9002857884217955877012) (lf 1008906378532044854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825498701911) (lf 134699570495500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 6493974572352735019030) (lf 3522875) (lf 3522875))) (node (node (lf 121506840682645) (lf 1117019160485757030) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033746499) (lf 112158642372666) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1130525562998865952) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 1071957877524906022) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1089541) (lf 94567329153068) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8043600165833586163756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990904631520952460) (lf 8412697194487219961932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 5903624711100845686792) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187975) (lf 119856096297018) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 819754095341912116) (lf 11879702699) (lf 11879702699)) (node (lf 16577716439) (lf 125352782151780) (lf 16577716439) (lf 16577716439)) (node (lf 3293463) (lf 7305658327697637818380) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 116557293273172) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 7822338321638029361206) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610177982670) (lf 137998642053140) (lf 122610177982670) (lf 122610177982670)) (node (lf 3342663) (lf 891813891356016662) (lf 3342663) (lf 3342663))) (node (node (lf 253975) (lf 8412490002516081475612) (lf 253975) (lf 253975)) (node (lf 11953940565910645915652) (lf 1026940568519524410) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1130534359360454692) (lf 7181262891) (lf 7181262891)) (node (lf 3359103) (lf 111063023288394) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221601413) (lf 981883684142137396) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 7822284272944942678060) (lf 11879620745) (lf 11879620745)) (node (lf 14966972615) (lf 8486466160781729382484) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 8191029983444245594120) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 918839886160166976) (lf 5435957257) (lf 5435957257)) (node (lf 1450159) (lf 9150449850652492824628) (lf 1450159) (lf 1450159)) (node (lf 2040021) (lf 1103473177297993736) (lf 2040021) (lf 2040021)) (node (lf 3178785) (lf 8191029990041315360788) (lf 3178785) (lf 3178785))) (node (node (lf 153933775552520) (lf 1008926169741606923) (lf 153933775552520) (lf 153933775552520)) (node (lf 12685058205) (lf 8486466144289054965814) (lf 12685058205) (lf 12685058205)) (node (lf 6913024035) (lf 1103490770423824406) (lf 6913024035) (lf 6913024035)) (node (lf 3408215) (lf 101165405372442) (lf 3408215) (lf 3408215))) (node (node (lf 105563922071696) (lf 963856087936090140) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377182341) (lf 136347495776314) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538181550126) (lf 138001058709546) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 810733703893778460))) (node (node (node (lf 1187977) (lf 864791188308672523) (lf 1187977) (lf 1187977)) (node (lf 783720904639398026) (lf 9150503889449974857772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 8412724221582542372950) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 8191246156226359771144) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 105562445267008) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8412697181293080428596) (lf 12282405043) (lf 12282405043)) (node (lf 9224362949183415074970) (lf 1103512759717183496) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244337) (lf 720657311219318804) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 123154362876000) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 1116992771602710582) (lf 4362477601) (lf 4362477601)) (node (lf 134155788370116) (lf 1130514567479771162) (lf 134155788370116) (lf 134155788370116)) (node (lf 3490145) (lf 8191237162221244547104) (lf 3490145) (lf 3490145))) (node (node (lf 11476983971) (lf 954848890023739420) (lf 11476983971) (lf 11476983971)) (node (lf 1630405) (lf 8412679173491640680512) (lf 1630405) (lf 1630405)) (node (lf 2056437) (lf 16443179088) (lf 2056437) (lf 2056437)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 90117) (lf 85771235967004) (lf 90117) (lf 90117)) (node (lf 55528894275619) (lf 963856089278496796) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 134706147819630) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 954863182198259723) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 954857687458938924) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 8486529212276024311894) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 6051198665889813790732) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 105562445430848) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 8486529193584326639668) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 1130485979237498892) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 747678908983590932) (lf 3424565) (lf 3424565))) (node (node (lf 10477894764999764770828) (lf 123153758814219) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695649) (lf 1026926274868150330) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731273482279) (lf 1103472079396962336) (lf 57731273482279) (lf 57731273482279)) (node (lf 3178857) (lf 828753601907441700) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1138823) (lf 918828891312324652) (lf 1138823) (lf 1138823)) (node (lf 15369412773) (lf 7822230229749414133804) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921925) (lf 9150620994035402981440) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147495) (lf 138003608223824) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552966797) (lf 100064887291958) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580074636) (lf 1035922480751755308) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761367) (lf 119855224012890) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 6272586616372495335436) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 981901273039798283) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 100064014319670) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418591) (lf 1103469879568367636) (lf 69825364418591) (lf 69825364418591)) (node (lf 3506497) (lf 720658410730946582) (lf 3506497) (lf 3506497))) (node (node (lf 8117414157133615939732) (lf 136348770959466) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13624729795) (lf 1035944469373550650) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 1130496975964553252) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 8191264187117543702566) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 98965375107124) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 864785690750566444) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1008918475173527628) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 828743704423596040) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 126452897726522) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1026919677798334516) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 136347898544234) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195163) (lf 909828289194442764) (lf 3195163) (lf 3195163))) (node (node (lf 118209782145171) (lf 1008923970718318603) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184565) (lf 9150503894947532996662) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401457250336) (lf 1103469879702585366) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211601) (lf 891795196571336726) (lf 3211601) (lf 3211601))) (node (node (lf 6509830175) (lf 810733701947621404) (lf 6509830175) (lf 6509830175)) (node (lf 125907840311491) (lf 1026943867054456890) (lf 125907840311491) (lf 125907840311491)) (node (lf 876589) (lf 1103490771497566246) (lf 876589) (lf 876589)) (node (lf 98965106622475) (lf 8191264204709729747014) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 73735) (lf 1035926877187244043) (lf 73735) (lf 73735)) (node (lf 96768164659336) (lf 8486367059599694495788) (lf 96768164659336) (lf 96768164659336)) (node (lf 1513254010252525584) (lf 1008922873220038740) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007229) (lf 720650712538939400) (lf 2007229) (lf 2007229))) (node (node (lf 10805715085) (lf 981890280943468608) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 918833288486420532) (lf 11879686289) (lf 11879686289)) (node (lf 1558297154224275530) (lf 138001058430984) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 7305604288900155785236) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 1035947767908483083) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523358267) (lf 981884782781349942) (lf 8523358267) (lf 8523358267)) (node (lf 15504007363) (lf 134700241584150) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 6272640670563140157472) (lf 3391835) (lf 3391835))) (node (node (lf 1335331) (lf 85770363158556) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 8412634137495366893632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2097390) (lf 1130525563669954602) (lf 2097390) (lf 2097390)) (lf 85765799510027)))) (node (node (node (node (lf 155659) (lf 85770967695388) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 9150593952646429409308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 9150566950839874437184) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 1130525565414785092) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 1008906378532012043) (lf 1155085) (lf 1155085)) (node (lf 3020251149) (lf 9150548925446248644652) (lf 3020251149) (lf 3020251149)) (node (lf 1744981) (lf 1035945570495938646) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 98964503085108) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832804045) (lf 1130496974353940492) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183))) (node (node (lf 1279039888305586188) (lf 1117018060974129252) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1153027620096901280) (lf 105561572507706) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 61029808365639) (lf 1130496975696117792) (lf 61029808365639) (lf 61029808365639)) (node (lf 3441003) (lf 7305703377987562766374) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 1035922479140667403) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 810742498040643628) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1116998269160849472) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 138004682096720) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980976582794) (lf 112155286781963) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 401455) (lf 819754092120686644) (lf 401455) (lf 401455)) (node (lf 12618104422856248672326) (lf 1026943868799320160) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 6272613637970259607564) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 1026937269984591883) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986675685277862) (lf 8043645207327418089526) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 105785658223678075989245982) (lf 1103473178103300116) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227973) (lf 6494001593950499291158) (lf 3227973) (lf 3227973))) (node (node (lf 2214846491) (lf 136348502573176) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1008923970718318650) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 1103490771363348516) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 918833289358835764) (lf 4630814725) (lf 4630814725)) (node (lf 11879637157) (lf 1008900880973905964) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 1035940071595622476) (lf 7449731147) (lf 7449731147)) (node (lf 25233924200) (lf 666607518621007880) (lf 25233924200) (lf 25233924200))) (node (node (lf 1187857) (lf 136348502523962) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 98964502691892) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761493) (lf 1130484879457419272) (lf 1761493) (lf 1761493)) (node (lf 3326235) (lf 909804097522712588) (lf 3326235) (lf 3326235))) (node (node (lf 117659959222406) (lf 1035945568885194763) (lf 117659959222406) (lf 117659959222406)) (node (lf 3959840811) (lf 8265096208204882935862) (lf 3959840811) (lf 3959840811)) (node (lf 15101304993) (lf 1103473178237517846) (lf 15101304993) (lf 15101304993)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 7084369465202851627036) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 123153758814266) (lf 13758931077) (lf 13758931077)) (node (lf 1639368545190641708) (lf 134701315129382) (lf 1639368545190641708) (lf 1639368545190641708)) (node (lf 116557292929035) (lf 999910174259544138) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1122439) (lf 1116991672963498036) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1035944470984310868) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 7305658325498614562824) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879587985) (lf 1026926277217255488) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 954862085505450036) (lf 1466419) (lf 1466419)) (node (lf 12765570287405265141786) (lf 1103492968507588616) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 6272613642368306118676) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 119855828156506) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523358239) (lf 8486529194683838267446) (lf 8523358239) (lf 8523358239)) (node (lf 57731139264549) (lf 1130493676758532122) (lf 57731139264549) (lf 57731139264549)) (node (lf 3211615) (lf 747685504442744864) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 864776897476165660) (lf 2886000675) (lf 2886000675)) (node (lf 14430036163) (lf 8265096213702441074752) (lf 14430036163) (lf 14430036163)) (node (lf 2097328) (lf 1130512369932877872) (lf 2097328) (lf 2097328)) (lf 918820095219302428)))) (node (node (node (node (lf 548883) (lf 810742500255236140) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 1026906485403975708) (lf 15369281699) (lf 15369281699)) (node (lf 120410416455883) (lf 1008911876761583680) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 138001997496390) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 1035927978913873974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 8412724198492798189612) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 8486511200076538052698) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 666609716033650700) (lf 3227913) (lf 3227913))) (node (node (lf 3557007381) (lf 1117004865827602443) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 954863182198292534) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 7305604289999667413014) (lf 3440955) (lf 3440955))) (node (node (lf 86322065875085) (lf 125353386295396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1035940071326974010) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 1130514567882424352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244399) (lf 101166210482214) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597587) (lf 1116987273641295883) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 7527091331768779194412) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960038027460) (lf 963882477557563468) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986667575) (lf 134706147213416) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 117656804573242) (lf 647215) (lf 647215)) (node (lf 385063) (lf 8043600170231632674868) (lf 385063) (lf 385063)) (node (lf 14430134471) (lf 1117015861346893920) (lf 14430134471) (lf 14430134471)) (node (lf 3162391) (lf 720652911562194956) (lf 3162391) (lf 3162391))) (node (node (lf 954862087049461892) (lf 116557561544788) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1107986125593821334) (lf 864791191127326774) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123160269373654) (lf 138001058529300) (lf 123160269373654) (lf 123160269373654)) (node (lf 3227975) (lf 747680006884605974) (lf 3227975) (lf 3227975))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128261) (lf 1117010363385823290) (lf 46734412128261) (lf 46734412128261)) (node (lf 197920146923622) (lf 1130525563267301412) (lf 197920146923622) (lf 197920146923622)) (node (lf 3187075) (lf 108864000032838) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 963869285364187188) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 1116987273641410604) (lf 11879637129) (lf 11879637129)) (node (lf 13893198023) (lf 1117004866230616140) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 828744803935240200) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 8456192011) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381414416) (lf 8412580087702768582708) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2040023) (lf 1103469878763061256) (lf 2040023) (lf 2040023)) (node (lf 3473693) (lf 828744804740546580) (lf 3473693) (lf 3473693))) (node (node (lf 2214764553) (lf 117656804900950) (lf 2214764553) (lf 2214764553)) (node (lf 12953559213) (lf 8043744286519220420662) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 828753601236353050) (lf 3490133) (lf 3490133))) (node (node (lf 87046201075363972919820304) (lf 819740901202378780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 125352782102586) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 1103512761730449446) (lf 61030076833839) (lf 61030076833839)) (lf 774704906874748956))) (node (node (node (lf 1122313) (lf 100059450884107) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 8486484176279750525014) (lf 6107619411) (lf 6107619411)) (node (lf 2105537) (lf 999900281473581064) (lf 2105537) (lf 2105537))) (node (node (lf 1812111379) (lf 105560230330375) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 8486466143189543338036) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675210) (lf 1130525561388253192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309867) (lf 7453205263087864905748) (lf 3309867) (lf 3309867))) (node (node (lf 119857237680266) (lf 1026943867054456843) (lf 119857237680266) (lf 119857237680266)) (node (lf 8523276319) (lf 1035927978309894198) (lf 8523276319) (lf 8523276319)) (node (lf 6778560549) (lf 138001058578458) (lf 6778560549) (lf 6778560549)) (node (lf 3375457) (lf 999900283084193824) (lf 3375457) (lf 3375457))) (node (node (lf 11476967587) (lf 918820093004709916) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 9150539929242110165056) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 134703463465030) (lf 679987) (lf 679987)) (lf 981870490002604060)))) (node (node (node (node (lf 1138821) (lf 864785695783780396) (lf 1138821) (lf 1138821)) (node (lf 12148121765) (lf 6715425585324827770924) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300426) (lf 1026926275271098432) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 1130534361642156102) (lf 2007253) (lf 2007253))) (node (node (lf 112710479126669) (lf 100064887128118) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 9150611975841031946284) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832803989) (lf 9150612001129799385178) (lf 14832803989) (lf 14832803989)) (node (lf 3178765) (lf 5903633720499123699724) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 112159515197516) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 1026920777309962294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701903) (lf 1130534357749841932) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309887) (lf 828750302432985110) (lf 3309887) (lf 3309887))) (node (node (lf 103914654638221) (lf 1117019159478976523) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 963886874261880890) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 134700912672800) (lf 135805726941383) (lf 135805726941383)) (node (lf 3482023) (lf 7453376409769309945894) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 819754097288069172) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8412535047308448284716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120960037978252) (lf 981896876067078220) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781975) (lf 6051198663690790535176) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433745) (lf 123154362794042) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 819754096684089396) (lf 11879702695) (lf 11879702695)) (node (lf 14967038103) (lf 1117018060370149476) (lf 14967038103) (lf 14967038103)) (node (lf 3408153) (lf 8191102043237306908684) (lf 3408153) (lf 3408153))) (node (node (lf 5838659603) (lf 116556688949259) (lf 5838659603) (lf 5838659603)) (node (lf 12953526455) (lf 7896125297933001785398) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 134700107366420) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 999900282413105174) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 774704904928591900) (lf 6375596055) (lf 6375596055)) (node (lf 11953940565911115702276) (lf 1035947767908483130) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61030076604459) (lf 1130496976098770982) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 12348883024) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 1008905281637974068) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 7896071249239915102252) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 8265123246295321624660) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 675614717875765256) (lf 2105589) (lf 2105589))) (node (node (lf 3288604689) (lf 954868683179196480) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 864790092957876276) (lf 12953460911) (lf 12953460911)) (node (lf 2040033) (lf 1130494775062216712) (lf 2040033) (lf 2040033)) (node (lf 3277089) (lf 675621314945531924) (lf 3277089) (lf 3277089))) (node (node (lf 153933775536136) (lf 1008926172627337306) (lf 153933775536136) (lf 153933775536136)) (node (lf 12684992669) (lf 963870382929657910) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 1130512368188047382) (lf 7181459523) (lf 7181459523)) (node (lf 3424599) (lf 6125057710773940551712) (lf 3424599) (lf 3424599))) (node (node (lf 123156108116112) (lf 981870486714007580) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172895966150788) (lf 8456585274) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911055) (lf 1130511270018580522) (lf 16040911055) (lf 16040911055)) (lf 810733698323546123))) (node (node (node (lf 106507) (lf 864791193341919286) (lf 106507) (lf 106507)) (node (lf 95669055742090) (lf 918828890439909420) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 8486511197877514797142) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 891787499989942280) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 981883683269722164) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 1130534357481406472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 738671709728833556) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 123154631311456) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 954868679756480570) (lf 175926222913568) (lf 175926222913568)) (node (lf 134155788370084) (lf 137999044706330) (lf 134155788370084) (lf 134155788370084)) (node (lf 3514795) (lf 891800692518862880) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 8486466149786613104704) (lf 13356277897) (lf 13356277897)) (node (lf 2007267) (lf 16845832272) (lf 2007267) (lf 2007267)) (lf 1026906486007955484))))) (node (node (node (node (node (lf 155653) (lf 1116978478555529244) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 981870489130188828) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 8412697187890150195264) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 963870384875814966) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 8043744281021662281772) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 1026938369899003990) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 6124985642184786214924) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 963882479503720524) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856932) (lf 1026919678201331764) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305045) (lf 1130488178260787212) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 101165002522644) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635348) (lf 1035953265466703883) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197630113) (lf 1035933474257109050) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616135) (lf 1130493677161185312) (lf 61029942616135) (lf 61029942616135)) (node (lf 3228009) (lf 891802893152731172) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1204359) (lf 1008900883591462956) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 7896017206044386557996) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 1035933475868033088) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147479) (lf 16442523728) (lf 8121147479) (lf 8121147479))) (node (node (lf 6346382602072256233604) (lf 105562176487482) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1116987273641803820) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 1117012562812010586) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326221) (lf 828747003226963980) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 981901276328181844) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 7527136373262611120182) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 1130491477332590612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522881) (lf 6125057705276382412822) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615939724) (lf 9060728938) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235342531) (lf 116555346772026) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 1130500274499485732) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 999890383050244134) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 864790093561856052) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 918828887084318764) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 1026932872340865100) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 7305577260705321746440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695879) (lf 126450682773515) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 1035926877187293236) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1103458883646619656) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244315) (lf 101164465651724) (lf 3244315) (lf 3244315))) (node (node (lf 100065692762246) (lf 1026938369496236039) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622837) (lf 918834387998048310) (lf 16711622837) (lf 16711622837)) (node (lf 193520556703776) (lf 1130491477466808342) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244369) (lf 8781541974282720559126) (lf 3244369) (lf 3244369))) (node (node (lf 2214830097) (lf 9150395794262824747036) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182403) (lf 1035951066443415610) (lf 125908377182403) (lf 125908377182403)) (node (lf 827469) (lf 1130512369261789222) (lf 827469) (lf 827469)) (node (lf 100064618266635) (lf 108858631127110) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 188423) (lf 98965375500340) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 864785693569187884) (lf 101166211170440) (lf 101166211170440)) (node (lf 12396644407632502292496) (lf 1026937270387376212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 8191075019440519381000) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 981890277923356683) (lf 11879456909) (lf 11879456909)) (node (lf 1581233) (lf 8412670159695316156468) (lf 1581233) (lf 1581233)) (node (lf 1558297154224275482) (lf 1103489669972656136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 7453178241490100633620) (lf 3162407) (lf 3162407))) (node (node (lf 50031738707987) (lf 119853881704459) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362526767) (lf 8412724203990356328502) (lf 4362526767) (lf 4362526767)) (node (lf 15504007331) (lf 137998776467478) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 828753601639006240) (lf 3440987) (lf 3440987))) (node (node (lf 2617548835) (lf 7896071240443822080028) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 8486421113790339317824) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17181819056) (lf 134701583761450) (lf 17181819056) (lf 17181819056)) (lf 864776899422322716)))) (node (node (node (node (lf 286731) (lf 85770362912779) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 1008892086894460956) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99739700883462732043010058) (lf 981890280339488832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 1026920777309929479) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 981879283881033772) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647172) (lf 1117010363385987158) (lf 186922681647172) (lf 186922681647172)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 3556941843) (lf 1035940071326973963) (lf 3556941843) (lf 3556941843)) (node (lf 99517816152213) (lf 1116991672091082804) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832803997) (lf 1130500272888872972) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 891794097059708948) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397525) (lf 1117018059967332363) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620096835744) (lf 981896874993221690) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 56631493189671) (lf 134702523744288) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457387) (lf 882806693175001126) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 1035922481624170540) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 810742499382820908) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436448781) (lf 954875278302806092) (lf 5436448781) (lf 5436448781)) (node (lf 8523800631) (lf 134705073422430) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046286980775231620) (lf 112159514787898) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 7084369478396991160372) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672278) (lf 1035951068054077536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 828750301761896460) (lf 3260687) (lf 3260687))) (node (node (lf 810733704834072708) (lf 1035944471588290644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986675685277846) (lf 8265006136212335362102) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123710025195727) (lf 1130496974890811412) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 828753600967917590) (lf 3342661) (lf 3342661))) (node (node (lf 2214846487) (lf 136347898544139) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1026938369496236090) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 1130512369127571492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 107764488208452) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 9463472261) (lf 9463472261)) (node (lf 12416508069) (lf 1026915279751823404) (lf 12416508069) (lf 12416508069)) (node (lf 6375989319) (lf 1035940072937799756) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 5903633718300100444168) (lf 16712130745) (lf 16712130745))) (node (node (lf 1140957193) (lf 136347495383051) (lf 1140957193) (lf 1140957193)) (node (lf 1369121227842879504) (lf 7896071253637961613364) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711868629) (lf 1103464381204840456) (lf 16711868629) (lf 16711868629)) (node (lf 3375389) (lf 5903633724897170210836) (lf 3375389) (lf 3375389))) (node (node (lf 2214780949) (lf 117654858416135) (lf 2214780949) (lf 2214780949)) (node (lf 3959775259) (lf 8412670160794827784246) (lf 3959775259) (lf 3959775259)) (node (lf 17248821409) (lf 1130494776001740822) (lf 17248821409) (lf 17248821409)) (node (lf 3375445) (lf 7305631313796454940698) (lf 3375445) (lf 3375445))) (node (node (lf 4362346513) (lf 7822239228152575868956) (lf 4362346513) (lf 4362346513)) (node (lf 15369674949) (lf 1035953265466703930) (lf 15369674949) (lf 15369674949)) (node (lf 1957999) (lf 137999850012710) (lf 1957999) (lf 1957999)) (node (lf 117656804573195) (lf 1071978764487688286) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1237127) (lf 98965107228724) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 7896125292435443646508) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 1117009263874359380) (lf 5839167571) (lf 5839167571)) (node (lf 2105593) (lf 747672310303211528) (lf 2105593) (lf 2105593))) (node (node (lf 792721505079361672) (lf 1026926274868150283) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3691421747) (lf 8043744285419708792884) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 1130514566271811592) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 6493974571253223391252) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 119855223881739) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523309111) (lf 1026920777712959542) (lf 8523309111) (lf 8523309111)) (node (lf 7047258181) (lf 1130494776270176282) (lf 7047258181) (lf 7047258181)) (node (lf 3244383) (lf 8191102054232423186464) (lf 3244383) (lf 3244383))) (node (node (lf 3422871587) (lf 9150449837458353291292) (lf 3422871587) (lf 3422871587)) (node (lf 15503777987) (lf 8412670166292385923136) (lf 15503777987) (lf 15503777987)) (node (lf 974931) (lf 1130514568956166192) (lf 974931) (lf 974931)) (lf 954848891969896476)))) (node (node (node (node (lf 548899) (lf 819749699241558060) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1035913684658733084) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 9150593972437638709312) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 1103503967784779846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017453136398098442) (lf 1035927976698888203) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 1008900881645305900) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681532436) (lf 9150593986731289870426) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 5704491029) (lf 1117004867103031372) (lf 5704491029) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 963870381587251254) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701915) (lf 137998105182220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 6051252714582900473878) (lf 3473723) (lf 3473723))) (node (node (lf 88521223348365) (lf 125352782102539) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 112157300195386) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 134700912476192) (lf 131407143526599) (lf 131407143526599)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 7822239236948668891180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713499443340) (lf 963882478899740748) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 119855827861562) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8264961099116549947444) (lf 7449468967) (lf 7449468967)) (node (lf 14430134423) (lf 1035953267077333092) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 7305649320498383061004) (lf 3227927) (lf 3227927))) (node (node (lf 7822230220957683957892) (lf 1117009264881107028) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 9150449851752004452406) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160269373646) (lf 1130512368053829652) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260743) (lf 8191102048734865047574) (lf 3260743) (lf 3260743))) (node (node (lf 253979) (lf 7822194192156302082076) (lf 253979) (lf 253979)) (node (lf 11953868503918561476612) (lf 117656200593466) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 197920146923620) (lf 134701181108260) (lf 197920146923620) (lf 197920146923620)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 963869282075574283) (lf 10000375941) (lf 10000375941)) (node (lf 12416508041) (lf 94566456180780) (lf 12416508041) (lf 12416508041)) (node (lf 14966972619) (lf 8043744303011894837332) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 7305586267904576503816) (lf 2105595) (lf 2105595))) (node (node (lf 2214731785) (lf 9329164346) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 8486367063997741006900) (lf 11879702701) (lf 11879702701)) (node (lf 1843413) (lf 1130491476527284232) (lf 1843413) (lf 1843413)) (node (lf 3490077) (lf 7305586274501646270484) (lf 3490077) (lf 3490077))) (node (node (lf 153933775552532) (lf 117656200593419) (lf 153933775552532) (lf 153933775552532)) (node (lf 12953559197) (lf 8265105215404137693238) (lf 12953559197) (lf 12953559197)) (node (lf 6778806307) (lf 134702523662358) (lf 6778806307) (lf 6778806307)) (node (lf 3539285) (lf 7305658335394219212826) (lf 3539285) (lf 3539285))) (node (node (lf 123705863938193) (lf 819740902544556060) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 1117019159478976570) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291503) (lf 1130534359494672422) (lf 69826438291503) (lf 69826438291503)) (lf 774704900767711243))) (node (node (node (lf 1188959098322862084) (lf 100064886734902) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 8486421102795223040044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839151171) (lf 9150566962934502342742) (lf 5839151171) (lf 5839151171)) (node (lf 17248821441) (lf 101164197412872) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812127763) (lf 105562176831552) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 963869284760207412) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 134699302060040) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178801) (lf 720657309608706068) (lf 3178801) (lf 3178801))) (node (node (lf 981870491076804746) (lf 1035951068658057312) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732417493144888000542) (lf 1116992771199942710) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 13134550210374361710628) (lf 1130511268944838682) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408225) (lf 101165808025632) (lf 3408225) (lf 3408225))) (node (node (lf 12013838499) (lf 918820094346887196) (lf 12013838499) (lf 12013838499)) (node (lf 127008023109831) (lf 954868682575216704) (lf 127008023109831) (lf 127008023109831)) (node (lf 1666396739890462770) (lf 134703731900490) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008892087498440732)))) (node (node (node (node (lf 1204357) (lf 918828887084204039) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 810742494819418156) (lf 11611185285) (lf 11611185285)) (node (lf 981896882577490058) (lf 9150611986836148224064) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 138002265931850) (lf 2007221) (lf 2007221))) (node (node (lf 95118293049477) (lf 1116992772206690358) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580123812) (lf 1026915281496997932) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295802005) (lf 1026940570264436826) (lf 14295802005) (lf 14295802005)) (node (lf 3195149) (lf 6051207673089068548108) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 963886877550231636) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 1035927976698921014) (lf 1499191) (lf 1499191)) (node (lf 69825498701855) (lf 1103464382010146836) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 7305631311597431685142) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 126452897923174) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 981901273039798330) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 1130534359092019232) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 891803991053746214) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 819754091852234763) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8486322023603420708908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 981896877409255500) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 6124985639985762959368) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 123154631229498) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 864790088797077556) (lf 16040468655) (lf 16040468655)) (node (lf 16577650887) (lf 1117019159479009382) (lf 16577650887) (lf 16577650887)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073))) (node (node (lf 5838725143) (lf 981902375571374166) (lf 5838725143) (lf 5838725143)) (node (lf 136902151184567) (lf 8043699250522946633782) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332689952801) (lf 137998642249748) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195211) (lf 101165136936982) (lf 3195211) (lf 3195211))) (node (node (lf 778271) (lf 6715425576528734748700) (lf 778271) (lf 778271)) (node (lf 13758931139) (lf 119853881704506) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164155175485482) (lf 1130500274633703462) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408255) (lf 122058139566174) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13221666949) (lf 1026919677798285319) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 8043645201829859950636) (lf 12416589961) (lf 12416589961)) (node (lf 16040845519) (lf 8412697198885266473044) (lf 16040845519) (lf 16040845519)) (node (lf 2105565) (lf 6125039683181291503624) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 954868683447631936) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 8043699249423435006004) (lf 12953460909) (lf 12953460909)) (node (lf 136354475983060) (lf 1130496974085505032) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326241) (lf 5903651739295679725588) (lf 3326241) (lf 3326241))) (node (node (lf 1269787) (lf 1026940568519524363) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 963870384271835190) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504023779) (lf 1130514567211335702) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 7305649331493499338784) (lf 3490135) (lf 3490135))) (node (node (lf 123158188531868) (lf 1008892084880883740) (lf 123158188531868) (lf 123158188531868)) (node (lf 1630279) (lf 136347898544186) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 1130512369530224682) (lf 16040911023) (lf 16040911023)) (lf 810733704162213916))) (node (node (node (lf 221195) (lf 918834388870463542) (lf 221195) (lf 221195)) (node (lf 94569476931722) (lf 8265096202707324796972) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 1008923971389489238) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 8412724202890844700724) (lf 12148170899) (lf 12148170899)) (node (lf 15101305051) (lf 1103463281961631756) (lf 15101305051) (lf 15101305051)) (node (lf 3326257) (lf 828753600833699860) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171361) (lf 963875879145439290) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099004218327990436) (lf 1130525562596212762) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539297) (lf 8191246169420499304480) (lf 3539297) (lf 3539297))) (node (node (lf 15235113123) (lf 8265105201110486532124) (lf 15235113123) (lf 15235113123)) (node (lf 1630345) (lf 963875880487796800) (lf 1630345) (lf 1630345)) (node (lf 2007251) (lf 138003608961118) (lf 2007251) (lf 2007251)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142603) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 8412724189696705167388) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979623499) (lf 8486484164185122619456) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1130512371275055172) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 981884783653765174) (lf 1400971) (lf 1400971)) (node (lf 3288703019) (lf 8486466138791496826924) (lf 3288703019) (lf 3288703019)) (node (lf 14698569923) (lf 1026938371241181270) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 981896878281670732) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856916) (lf 1026919679543509044) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305037) (lf 1130493675819008012) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635340) (lf 125351439925255) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869298094524989600) (lf 105560230330426) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 61029942616103) (lf 1103473178908606496) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309929) (lf 828755801064947750) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 1026915279751708679) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 8264952087519248678956) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 1116998268758081600) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 16845176912) (lf 8121147447) (lf 8121147447))) (node (node (lf 7526974222789667537028) (lf 105557411708939) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 94566456573996) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 8486529217773582450784) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 1008922873824018516) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 7822284278442500816950) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424664121374) (lf 1103472078591655956) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 8456585227) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 116556688949306) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 134702523777060) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408249) (lf 101166479114282) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 864790088797028363) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 954857684640153644) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 9150611993433217990732) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161192) (lf 666607517010395144) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695919) (lf 7114014731) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 98963160514612) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 1130480481410842632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277083) (lf 101164465848332) (lf 3277083) (lf 3277083))) (node (node (lf 117657878806662) (lf 1026938371845161046) (lf 117657878806662) (lf 117657878806662)) (node (lf 16711688377) (lf 7896161326730020814902) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 1103472078725873686) (lf 17248821471) (lf 17248821471)) (node (lf 3260753) (lf 82470352060438) (lf 3260753) (lf 3260753))) (node (node (lf 4362346525) (lf 810733703289798684) (lf 4362346525) (lf 4362346525)) (node (lf 14295867589) (lf 123152416636986) (lf 14295867589) (lf 14295867589)) (node (lf 827437) (lf 1103492970520854566) (lf 827437) (lf 827437)) (node (lf 9060171787) (lf 999907975907491910) (lf 9060171787) (lf 9060171787)))) (node (node (node (lf 319495) (lf 1116991672695062580) (lf 319495) (lf 319495)) (node (lf 101166882275464) (lf 9150449846254446313516) (lf 101166882275464) (lf 101166882275464)) (node (lf 1513262256791076880) (lf 9150611997831264501844) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153058959936684220) (lf 720650714149552136) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10805715081) (lf 1008911878707740736) (lf 10805715081) (lf 10805715081)) (node (lf 1450129) (lf 954862084163272756) (lf 1450129) (lf 1450129)) (node (lf 1558297154224209946) (lf 1103490769484300296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211559) (lf 6051252713483388846100) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 1117012562409111563) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8523358263) (lf 1008906379203444790) (lf 8523358263) (lf 8523358263)) (node (lf 1035953273856082082) (lf 1130534358420930582) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3539291) (lf 7231871362397781671968) (lf 3539291) (lf 3539291))) (node (node (lf 2885984291) (lf 8043645193033766928412) (lf 2885984291) (lf 2885984291)) (node (lf 12027736550504854511622) (lf 918839884214009920) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1949872) (lf 1130534359763107882) (lf 1949872) (lf 1949872)) (lf 864776894657298443)))) (node (node (node (node (lf 548875) (lf 85771236130844) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 1026906484061798428) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 8412724209487914467392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 1130514570432561222) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 1026920779659116598) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 9150566939844758159404) (lf 3288703013) (lf 3288703013)) (node (lf 186922681647124) (lf 117656200757334) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 5704425491) (lf 112159515033676) (lf 5704425491) (lf 5704425491)) (node (lf 101716973625493) (lf 864791188308705334) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832738461) (lf 138001058463756) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 909808495569223700) (lf 3359035) (lf 3359035))) (node (node (lf 88521223397517) (lf 1117018061242564708) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027619828400288) (lf 1008918473160097850) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029808136231) (lf 138001058627616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342701) (lf 891813892429758502) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597579) (lf 94567328989228) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 819749694074175532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 8412679180088710447180) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 138003608305758) (lf 7986798679) (lf 7986798679))) (node (node (lf 647185) (lf 116557292929082) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 7822239241346715402292) (lf 3154468903) (lf 3154468903)) (node (lf 12618104419007622332438) (lf 1117015860944126048) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 7305631306099873546252) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 1035944469373550603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 8412580088802280210486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099727) (lf 1130500273425743892) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162439) (lf 7231871356900223533078) (lf 3162439) (lf 3162439))) (node (node (lf 270367) (lf 6641602571436743295004) (lf 270367) (lf 270367)) (node (lf 46734412128323) (lf 1035945568885194810) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500755045) (lf 1130514568150859812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506553) (lf 108863999836230) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 954862082686615563) (lf 10000343173) (lf 10000343173)) (node (lf 11208532105) (lf 1035922479140782124) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 1117004865827848268) (lf 7449731143) (lf 7449731143)) (node (lf 17249018041) (lf 6124994647185017716744) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214731789) (lf 136348770959418) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8043645206227906461748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843415) (lf 1130485978969063432) (lf 1843415) (lf 1843415)) (node (lf 3391773) (lf 6124994653782087483412) (lf 3391773) (lf 3391773))) (node (node (lf 1543675913) (lf 117654858416139) (lf 1543675913) (lf 1543675913)) (node (lf 1414162721943142426) (lf 954863183674900534) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564941984) (lf 1103475377260806166) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391829) (lf 7453205266386399789082) (lf 3391829) (lf 3391829))) (node (node (lf 6509830161) (lf 8264961085922410414108) (lf 6509830161) (lf 6509830161)) (node (lf 14295801989) (lf 125351439925306) (lf 14295801989) (lf 14295801989)) (node (lf 69826438324327) (lf 1130525563401519142) (lf 69826438324327) (lf 69826438324327)) (lf 123154362793995))) (node (node (node (lf 1368199) (lf 98964502642699) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 8043699245025388494892) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 116556689129556) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 8191102041038283653128) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 1035933476472012864) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 8265105214304626065460) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 134699301863432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 828750302298767380) (lf 3162411) (lf 3162411))) (node (node (lf 120407060603027) (lf 119856096591962) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523309103) (lf 1026920779055136822) (lf 8523309103) (lf 8523309103)) (node (lf 7047258149) (lf 1130496975293464602) (lf 7047258149) (lf 7047258149)) (node (lf 3277151) (lf 747685506053357600) (lf 3277151) (lf 3277151))) (node (node (lf 6644097059) (lf 864776898818342940) (lf 6644097059) (lf 6644097059)) (node (lf 15503843527) (lf 8486457142587358347328) (lf 15503843527) (lf 15503843527)) (node (lf 974899) (lf 138000521101360) (lf 974899) (lf 974899)) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749693805658123) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1116978477548781596) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1008911878103760960) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 1130525565549002822) (lf 2040053) (lf 2040053))) (node (node (lf 81000834017453136196747268) (lf 100062672109575) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119232770189) (lf 1008900882987483180) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916741) (lf 1008926171754922074) (lf 14295916741) (lf 14295916741)) (node (lf 3293449) (lf 666609717644263436) (lf 3293449) (lf 3293449))) (node (node (lf 3556941829) (lf 112159246762060) (lf 3556941829) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 981884780365168694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332690001999) (lf 1130525561656688652) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506491) (lf 6125039690877872898070) (lf 3506491) (lf 3506491))) (node (node (lf 103914654638229) (lf 126450951569419) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 1117004865827602490) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 137999447359520) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309935) (lf 101166210678822) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7158066364012550996100) (lf 94566456066059) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 7896026213243641315372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960038027404) (lf 8265123241897275113548) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130775) (lf 5903588682303826657288) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 119852807700491) (lf 1187979) (lf 1187979)) (node (lf 909359) (lf 8412535051706494795828) (lf 909359) (lf 909359)) (node (lf 14967038151) (lf 1117018059967381604) (lf 14967038151) (lf 14967038151)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))) (node (node (lf 954862087519248516) (lf 1117009263874179083) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 864791192469504054) (lf 12416639157) (lf 12416639157)) (node (lf 123160269340878) (lf 1130514567077117972) (lf 123160269340878) (lf 123160269340878)) (node (lf 3293511) (lf 7305703369191469744150) (lf 3293511) (lf 3293511))) (node (node (lf 6375596059) (lf 7895981168451274506268) (lf 6375596059) (lf 6375596059)) (node (lf 11953940561512599404548) (lf 1008926169741606970) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960491) (lf 1103512761596231716) (lf 7449960491) (lf 7449960491)) (node (lf 3416479) (lf 111063023091786) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 981883680853491723) (lf 11074117765) (lf 11074117765)) (node (lf 12416589989) (lf 7527136367765052981292) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (node (lf 2056413) (lf 675614716265152520) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 918839882200645639) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 864790091615698996) (lf 12953460911) (lf 12953460911)) (node (lf 16711950549) (lf 1130493675550572552) (lf 16711950549) (lf 16711950549)) (node (lf 3522845) (lf 675621313334919188) (lf 3522845) (lf 3522845))) (node (node (lf 153933104447496) (lf 1008926172358901850) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058221) (lf 8412679167994082541622) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 138001058545686) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 8191102050933888303130) (lf 3359063) (lf 3359063))) (node (node (lf 123708011454621) (lf 864776894657544220) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311429) (lf 126452293746746) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503516619794991923246) (lf 1130500274902138922) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 774704907143184412))) (node (node (node (lf 1122437) (lf 864791193073483830) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 918828889097732140) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839151123) (lf 981902374967394390) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 891787498379329544) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 105560230330379) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 8265123228703135580212) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029609626) (lf 137997836943368) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211569) (lf 8191075026037589147668) (lf 3211569) (lf 3211569))) (node (node (lf 119857170497674) (lf 1035951066443415563) (lf 119857170497674) (lf 119857170497674)) (node (lf 1581121) (lf 100064014712886) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130512368456482842) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440993) (lf 882793493264105504) (lf 3440993) (lf 3440993))) (node (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023669) (lf 138002266783818) (lf 2023669) (lf 2023669)) (lf 1008892084880637963)))) (node (node (node (node (lf 1335429) (lf 918828891043889196) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 7084360466799689891884) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 1026926276613275712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 112710479093893) (lf 100064618856502) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580123788) (lf 1035922479409578028) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510330671253) (lf 1035947768177016922) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 7305586270103599759372) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626131) (lf 963886874261880843) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691307031) (lf 100062672142390) (lf 3691307031) (lf 3691307031)) (node (lf 69825364451415) (lf 1130485979774369812) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408193) (lf 720658409120333846) (lf 3408193) (lf 3408193))) (node (node (lf 6936696433977169445004) (lf 126452293746699) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161584323) (lf 1008922871206674490) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1103473179177041956) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 8191246172719034187814) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 98965106671668) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 819749697295401004) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 6272559592575707807752) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433739) (lf 125351036928011) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 981883680853540916) (lf 11745452199) (lf 11745452199)) (node (lf 14430036119) (lf 126452293779558) (lf 14430036119) (lf 14430036119)) (node (lf 3522841) (lf 882806691430170636) (lf 3522841) (lf 3522841))) (node (node (lf 5838921751) (lf 981902372551442443) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8412634131997808754742) (lf 16711622839) (lf 16711622839)) (node (lf 193520556818512) (lf 1103466581167652886) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342667) (lf 891795194960723990) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 8264952078723155656732) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 1117012562409111610) (lf 14295802051) (lf 14295802051)) (node (lf 876645) (lf 134702523793446) (lf 876645) (lf 876645)) (node (lf 3441023) (lf 130854232637544) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221798021) (lf 1026919677798285323) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 8265006130714777223212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1071978770998051014) (lf 981901275455766612) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105533) (lf 828750301493461000) (lf 2105533) (lf 2105533))) (node (node (lf 5436219409) (lf 963875882433953856) (lf 5436219409) (lf 5436219409)) (node (lf 1450157) (lf 8412634130898297126964) (lf 1450157) (lf 1450157)) (node (lf 1794139) (lf 1130500272620437512) (lf 1794139) (lf 1794139)) (node (lf 3178789) (lf 6125012668180596998164) (lf 3178789) (lf 3178789))) (node (node (lf 50029725442067) (lf 1026940571136852058) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362559543) (lf 8265123229802647207990) (lf 4362559543) (lf 4362559543)) (node (lf 15369789635) (lf 137998776270870) (lf 15369789635) (lf 15369789635)) (node (lf 3539287) (lf 738678305187987488) (lf 3539287) (lf 3539287))) (node (node (lf 1008911880453062800) (lf 1026906483658801180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687883331) (lf 7896125303430559924288) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407076245678) (lf 1130514568553513002) (lf 131407076245678) (lf 131407076245678)) (lf 819740903148535836))) (node (node (node (lf 352267) (lf 954863182198259719) (lf 352267) (lf 352267)) (node (lf 95668988559498) (lf 8412670155297269645356) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 105562176995392) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1008905279691817012) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 1130484879725854732) (lf 14832853205) (lf 14832853205)) (node (lf 3375413) (lf 7305658332095684329492) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 1117015860944044043) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557105825) (lf 981890277923356730) (lf 106115557105825) (lf 106115557105825)) (node (lf 134155788124324) (lf 137999044902938) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391845) (lf 909815091028377632) (lf 3391845) (lf 3391845))) (node (node (lf 8338730055520019054755) (lf 8412679153700431380508) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613961) (lf 9150548936441364922432) (lf 1613961) (lf 1613961)) (node (lf 2007219) (lf 16443179112) (lf 2007219) (lf 2007219)) (lf 1035913683047514123))))))
set_option maxRecDepth 524288 in
private def p29578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e43048b3320b20c1410090e6957309b4306860115713486306860104da0d3c17a8ab985de19e482e90df06c6348455c824d20b20ccc5994ab9a0ba021432c85f90ca61834300832d15720c5407c81769a4318343008d2120b23ffc1968ab89a4319642fc860d15ae2ccc19b83128cf30a0432a8d6f010e09ec15c834b858217a2136c26d06963484875836321e635cc86e824d04ae33446b68d7100c6035c82f86790dc943d60208074a1e735ac6b985f90c1215ec8788b3316da081482c50f186760cdc56b8205183543ae2fc860916ee43c46b590f3066e43aa879c6590bf21834304831321d543c66b9865521db095c2f54d2186960a0432c85f90c12195418e836d06be26a44d28c2921da35cc1268257068235b46b8838d16160c7c1428d411a0a051407180571fce00c40548d21045e046c2bc83d318dd43b62fc860d0c1235ac7ff90eb96162dd6102857b19710d2e1a58b7506da0d7c61490e121da43aa877c2e5071943b63068fff1616417404285f90ca618240bb80f921da15ec65c82051a523612876c26b070241e46858d0d05123692875c6590caa0e2c83c8d0f051236a2870c6590caa43a410083470682330c58583050e0e1c9c3d88fd496eb41741a5860d0c02437c1b190e1040243ac1268333166641641a38b75060a188487150eba0ba196430686010caa43aa870d05d0cb21834300865521c243ae1968b3321d30b941c450e18c1a438419b8fff1665438682e90df0bf218248708ab916660d1c5ba862121ca439e102857b16d9439618290e38e0e1c9c3d88648a1c317e4304833b0af6171c60d50df8bf21834304860116ee0cb4199824d0af6171c65c50dd84ba096c6b882831ad5070e06e80b50386118286dc0850ca603e40c98174a0b30cec1a08ab89fcf038c82c4a8f9fce3342545ca8f0a3e2a2a86cc6550bd5435e2d485dea1ab117429a50cd8732005a850c0e1214134a6694814d1a9142e605a90690de1342e86690b91a15434e3298ddf20023772868c7a30dd1433e06b80d1198d433614682851b451a4e3d18692a107019405a90830281432e05a86a70cf319e437a82d0a193037c05a50c78f761c3a862c6532002384a861c0db01ae3352860c305217f410432350bb8086023c85d869ca17b1bc485dc6f7059942e61418d06a0870bbc8218646a16f37242c78e0ea16b1ed434e50b3863a417a858ce132112388a857c057014942b603f806703d6423c13986e721571ed43785081a1021ba2854c067211d422622c9088a14f06ac0be80b50122429635387b30d35428e02c80a8a143020c02680a4a0ff112c2278e0e8d0f1ce405a86870d611a0e37286eb0cf21a0c347873720fd427e35580b48cff02d435386ab0cf219fc347873320ff41fc03a509d816a0f94355909b8f461cca84cc29704f5425e37587710e6d425637d82cca127019c0348dc4a123078c13f508f83d608da846c39909520fa2844c6532111422e018827ea113131429c505d810a4172843c0b50d4e19e437a82cca10b400470b46f78f6a1bda35ac7a30d69420e35a90818f461aaa37dc6830df541fe00483e4a0fb01f403f8d6ea0f741ec6d450598106065482c507b85063762359c7b30d651b1e3ca86c6a0cf419c3725079831e05ca83bc7b30dc941d63da86c2a0e707cc13f50718f661cba837c44100d206dc05a86a70d5619e433f87410e66118428983e2a0db02d4835c6c320d31ed435441738ca602140b950678f661a3a1c8c2e50721419634186eaa0c71bac05a86830d5d4176329905ca0c3021482e505f83d608d282ec0ff02ed416e16580b50dea1ecc353505980aa029282bc653089a112482ace1b200238827edcfdb0c89414e32a85e2a0a3194c827c08502ed1c36256814d091d1a2e345870ca0434084387504d891e1ee63a986490d131a243d7468d8d1a1ee2825c2e50ce617aa824c1c90a81026e04d843aa08f05840c250458ea60bbc3448705060d410e18390418f4e1c063db8700a07f1e9c32450378c3a40da346c68d0f4a192281ec6790e82118a81dc46d091d40e61ac8666a06f0be418a503582160c1a819c6170cda1942818d0230a8140be2f98306a05b18843244ff99ff200da815c1cb0a8140a62a0846d0eee409e3a8848ea04b11bc27247098f761c22811c74f0f6e1dd2810c7bb0dfd407e1768306a03b1b443a8c7ab0ea11d863b087bb0d991af634486bca0371eec3b050198e9a1d5e3dd87568e071b44174c7ab0e050b6e17482db0191405e01880330acd4056319813f09593f8630485fb1fc1404e1aa8666a0230afc13c500f8a160f4c219500d802e1ca43d98676a01714fc804c7a90f561dda803c6190af14016236848c898313142608108a007141c0ed4ff588823fd27f4c3a31fd1400604484530746107a7ffc61d06820d441894ffd86a6199a39ac7350d6f1e5435b4ffb8182031401b4ff983ea07dc30a4ff78bc617ac15e845d01913fd6004800107c63fb42314465887e11927f9c30f026d1da63d987689fe3141c21d4fef8172077a7f6c72f1fd71ecc3a04fe98112114c20b4fe799da13846794fe58c3a088c2bf4fe38a1e0d6c3334fe186aa3f7e28786668eff1edc3bf4fdd8a0e199a7edc7a51fb31eec3dc4fd78c4a19227eac6270c913f4e23e847f006d3f460fc82bf04913f3e289847309c5) (ReplayFast.packedGroup 6 0x18c1f250a38caa021c13d827f004e032417185ea82c7059470f8e2302ca02f4060843f01b2058c03e8063036a2e646f182b1016a1a9c35487b30f6a1d0437884630842101c211842504ea382c68b828121452e6603189f904fe373c0f982b3224a36ca0b2cb9905860af415280c7017e13840db816300fa018c3298165227a400420d841f08420e748ab8def1c26382406b844d2281455e0db807d00c60364221903d816a40f4353513d80c638746f68dc901b2110c0f580b50d4e1aa43d987b50dea1bc4166912d8b8609da6c0c53d11792e6632b86531732022422b915708352e660b282b1225a13840db816300fa018c8a68e1d01ea036422180b50d4e1aa435587b30f6a1e8c34787410d861bc439986e902ce2e642ef858122b6383c88c8dc9063e07ac11e4b999c3a036406080bd20de2e64138416589c206dc03e865302ca360404484570052107a896c06d02c6195c3298d81056244b404484570836107c064839d227a10ea896c4e1036e01f40318e1d01b2110c05a86a70d561ecc3d187410e661ba489685df0b02456c7079119211e37228adc44301b2018c233851307cd44b603e84e11c3a03640db8063088602d435587a30e661aa43da86f10d861a9c3d987410d1e01b406080bd08b6383c83782711732059c077801307c643362518146a0df018c8964b9982f2195c1408b99014a02ac02c8432973338742218657086e344c0468b990a2a11826c0c4e1036e01f40b2915d20de434a0b2ce1d088645520b1c16302ca36048665157883e0e7421d802922ad44f607290d89b031384329834d1b02009c01180290186031413f913ca19b01f41a68de3010e27e4160915d04fe373c70f81e303e60acc6d9803f1c46018c06c843f20c602d42c086a90bbe1ed422d867b219a385a8abc655019203942f54d8189c2058c03e834d22ae360404389f9058209fc0f1915b22bb021c160827f006a194c22b841ea2b7018c7078e1d1b92116c06c8443056645662ef858120c5455e1a6816320df455c22684e100fa195c32991550112115c20d841f084200d41c9839d08764564071906f01920b046f0515580c6377c70e808713f20b0406c9154a2af1134270807d0cae194c8ab808908ae106c20f8421006a0e4c1ce843b22b241bc6f082c104fd41be03e80d920dd456615282ab019209fc0728dd6a2af018c6c98ddf01aa021c4fc82c122ab09fc6e481f30566454e6d79125816a00fc8925151a232384a8a7ce310952359a88bc669222d1ac635880b4a26f16ec89a9136a29b35842708d5ca1bb0ac487d8ddd2232445233ec7a30cf9415632990549b03434c2708de28a5741f4329852b178205b407a90dc8a5736041a68d511bc619a4254852aa29702d4892c6a70f6644928a4cd8b02f634b28a3c42108c14516031803900e910462dd8410a287194c33484e1140944561589114a28302d435387b30d1e018c87a513f8ca61d143a587a30e3a1ccc35883e5016a0e4c1cc82b1227b107c6ef513b8a7a3faa89cc6930e8944de13a85c9081d44d6158834d002600540b6840b04ed19fe031867ea267400470f51318952420a83fd07f1c36111c710512f8d4e02d2896c00700e944ae83e8d6f03d6418a894c34d176d449e15b82b31ba942168428e1ea24b1a3c03a51238b762ef2831d063046d44862e78b1e8f3f1edc3cf85f4a23f07ac1a6828104e12d8e3298b6306be0d9c5e04c0d8ca62dfe5958c0d06da2dfa88ec4a30a7614ca88dcde7052636e288cc59f0bbd445e2dd8e1ea22b0adc6f3511386f20b42888c53d08cd415e2289056a103420411d4b638ca62d8c887c363162d443618f8d52a0d3005c05a90690cf51bce3b886f2a0e7021c8395109857a177a6c0d1091b010a4e0f98292a21701b425d8146a2130d346f35103836a01f4881472b8f461caa883c71d0e714416041829504f5440e1ba81670e3644063b886c8a14b429405a50ff8d5202d2835c34d016a41ac0b34feb816a119c7f586a6a1fb0af42f150fb810e27e2573cae706f50a4e043829304f943e6349869ea1ef0d3413850f380fe09c2878c2b904fd1c463db8710a1d71d2c873c71d0d49438637987710d4542be04180e5053242ba573c7a90e4127e60fc82bf04fd270e4fc8ae7022a270a4fcc113023627e286fc7710d0143766b086691acd424600e804d035205d282cc46f20991a263448752a0a340242a04fff8c42191a3b1c7b70ec51ea63d587a89b471abc05a475d8eba1dec3e0474f8f6e1d3a6b8c14d060d35ae177830684db09b486c4d2194a22a9c1b18a6496eb019c82f8235212235ba136c26d05be2dd4553836305ca29925bac2df14a109b686c826d17b617e4306860916ea35cc12b8d6b0af62f3c1028ac71ffe0cdc5c38367163d2dd65ed860d0c024174690832d16e9348682e8bdb0c1a1804128833316eb2c7c1b382e5170d2ae682083048cf30bbc18242d7810a2ae2136c28104da0b5c18e82f506da0d7c4d489a5185219e46b7827d006207e46b6831f028a350233cc9a9050218348708fff161619e455cc27d0e1f00c482846798bf218245ba8da285af09b4690870f0f761bfc14086590c1a180432a8ab920b20d8c6b88679010a41741968b3307120b5c13d8dd8a0b309b486f905d0cf135c62fc86091ae20cec19b8ad7060a08042bd90f09ae3)) (q (ReplayFast.packedGroup 6 0x1cf468d40c382c6194c06182b1069a09d422a8535080a1bbc8a990d88ddf0224329816308aa107c1ce90011c0e01f46e281eb0082018c03a868f0f661bbc6f84e098b8609c2202c4050ca6058c13a84550a6a030c32a84411c12454c2f54e098112194c22a841f073a0e4c0198029056201f40318dcd1c1207ac02080750d1e1ecc33b86e5002e417c07a831d028a357a202c65302c609d422a85350a7614e42518089083e0e4c20d842101860ac40da807d00c602d435386ab0f661e8c3a08733080a118486251538112194c20f839d0052106c15d80c901ca3fc2837d11d0976356a13ac1630ca609d421e853922ce41bc25b8e0ea2330b0c88c506f82c609d48b3843f0ca610f429c8d07896e384a232c6090c020af42ef8dad0b5109d606182b1036a058c03e80630ca602d435487b50d861bc439e827508ca346c6838e0e88cb09d406182b100fa06d403180b50d4e1ecc3a081630ca641bc29c84a321ae45146d08465223a383c8448d5ca28b194c29a853b21b2450615d846722a11196329816320de14d429d85390946030c158807d036a018c05a86a90f6a1bc435387b30e820d342888da103d609dc203911d08ca44de8588d5ea23b06d403e9156a1af36b470d507f80c64562837c45908ba386a13ac0c3056201f40da8063016a1aa43da86c30de21cf413a8d1b0d4e1ecc3a0868f069a3874837914104ed38360318deb801201d268dc34d056206d403e913684eb19542f580c3056201f40da8063016a1a9c3d9874102c6194c70682bb04ea388422e85351c3a14ec233427581860ac403e81b500c602d435587a30e661aa43da86f10d861a9c3d987410d1e0d340b18653226a37ac0af83e30842101c21284a3228a232413a8539050202f422e80a91a3538361ee81630c1218047068e2108ba3fb615e90d69c1b030c158807d036a018c05a86ab0f461ccc35487b50de21b0c35387b30e820d340b191351c1a37ac15e8e2a9c1b018c329815f07c6101c25182770a7207ac22e8dd49bd7018c3298db90a72128c1f485810bbe38aa6dcc45d1c55057e031865307c6447423040c3836a058c03e80c30806057c6dc915d1bd6415422290c49bd7113c2208e2a9b73100c86984411bc1057e32984550a72128c044841f073a0e4c01480352002018c0af89f922ba09fc89382b9016a1a9c35587b30f461a3c3998e0d080a37ac6e2440580c60f8a0afc65308aa14d429d8089083e0e4c20d84210806434c0af872f0f661d042308de08187058c8af80c31b5a41fa061cdb9056e06d40b1807d00c6194c05a86a70d561ecc3d187410e66030c87d8ddf080a341c6ee4405a1f6018c32983991bc2119c88e83e282bf018c3299152818736e415b81b502c6379c0af840502c606d403e80c31b43194c6838dc481870adc03180b50ca6368406180c70a7212dc6f5c0870d561e8c37486a70f661bd415b80631bd63fb4140827d0062078c11a831d063e05146ad4fed856e0b326d0c0870ca609ec1408d070d4e1ecc37a82b7059a37aa202c087056e01f40da8063016a1aac3d186e90e660f742028dc9216e08dc11d81e3002a0c7418f827f07d235740618fec880b01f403180b50d561e8c3998653073210146d080c722a714e425183e29b43021c35387b30d1e018c13f81f31b4200fc03a44058732021c03180b50d561e8c39986530b1e0fa42518539018e09fc0f1906282bf021c03e8063016a058c15c8293220a09ec13f828103c6057c6d684051c1d36b63298d0788b212dc29c44058d521ed433d86a70f661a6c03e80631b5a344401f840482bf01f403180b50d521ed433d86a70f661a6c683803f21323724684839902bd426603191529a0f1aa43da867b0d4e1ecc34d807d00c636bc68383990076057e0af808e9bcf0adc03e81b500c602d435587a30e66194c6ef8dbb1bce37748448459213235426f3c58f227a37826dcc16322be38846dc843f1c5536e66f3808713f2375489381b500fa018c32980b50d4e1aac3d987a30d1e1ccc6dc8e1b211211646b390998a7203d418f84a3210536e61cc808700c6194c1f18075094600ec01f85391a3636e40639098a2371aac3d186e91bce021c4fc8dd5224e018c88d82b903ca09fc11a802700620c7418f81451acd457e0da807d0ca6117429a853b22be43ec16191191bba45a48b1872f0f661d042338de0a2d3459c707843f1c25459e22384411c39459615582b31b79457e8af90d8a2c7194c22e85390946018c8aa916187320f8a8afc65308ba14e43048601057a177c25b85a8a2af03d418f9082a2a7163c831510585724412202d12d011e10140afc15f002d451e2c28e26a1eb451c20e416382c6414a706c06321ea38328a0c5c108c544b601d8092a147163c33f4fed8946052a705c3811bed37c6896827082cb018c04389f904fe37240f982b522a5058e329816502c6022480084570836107c70b842107260e7470580411c4601f403180d9088237c415281b5229537c622080d90bbe16042318fed22490a1e06b84470cfd058e0b28e1f00fa018c71180d9087e058c15282bd058237c46f181b5050e421a0b1c1651c46058c8518de3036a05948478e1ea27b10fc031839907c9423e2ef8581087e036403e8063056202d435486ab0f6a1e8c36186f10e661ba489a91251c2e44648478dcea24b) (ReplayFast.packedGroup 6 0x1d042338dfd08ae376406186531c5e0d3428c8bc092c30944009473d8562362a397c6ab0f461ccc35487b50d864564892444ba10202d20b2c2af20bd004e00980c30ca6059421e844b0a721194683844f1c55112e21e86530e5e415c718844f089644cc70d472f887a194c20290011c46112470e4165836a004c03e806302ca1cf42329127016a1aac3d187331c561cbc6d0816500261cf40da807d00c6119489380b50d561e8c3998e2b0e5e194c29c84a30a22447489b473d8186194c30486010182031c22c845d08aa36e47f68dcd1c3a16b42c78c9f177632842dd83631bce301c170827a82cb004c6e681b500fa018c009873d1a22449c05a80c30ca625848008e2b02ca0d345de911717810596329900107ba06d403e8e231b3a434c15c81649b3b01c406186530cd225bc6ce80c9057237826cec15d0cb2195c07280eb0dde365c0d2817d2285258689380c30ca6182430085ad1c3636742c78961177632841a6866921ce378a6cec6a90f6a1bc4061807d0ca6446c1a681eb1c122ef2688c405057a01c47108dcd1bc20acc0f5907e8e7b06d400980c300fa018c32980c1018e1cf489380b50d4e1ecc34d86df1c4638ac3348bc1069a3784377829304fe09ec01d8db1003e00c40f182810412023c181811302f204b469c4b99869a16e45de473d836a004c03e806308ae116c70e8dcd1c260e6415980b50d561e8c39983e504eb1624713416b8f6a1cf2009c16b002610f42208445087e119482a401382d6194c009853908ca449c25b82748a57021c15c80c884eb194c29c84a308ca01f40da8063016a1aac3d1873304ea41bc6e2445f8112106a13ac0630a55057e1a688b8802706d40b580c300fa018c22c845d08aa449c05a86a70d521aac3d987b50f461d0439e8733002637146e48dd507322e640af401380fa06d403180b50d521ed439e86f10d4e1ecc347860108ba182422c85ad08aa031406180131c1e117c706840c802701f40da8063016a1aac3d187330d521ed436180c30ca609d41a6816d177603bc00980f50b1e0f8c8668d6684eb01f40da8063016a428c88d416b84ea05ac61bc653088610fc842416b986e09d406190b7224e05ac70d473981d603220b5c07d036a018c0b580b4882312fc0a3416b8ca6400435487b50e7a1b0c0da80c300fa34446ed834d178205ac0bc87390822367239cc7391a1238126edc0710d521ed439e80c300fa439c869840d07f2108c6ed4d0981d6342270dc6531c2e386c3348bc112d60d346ee90e78572388285bc1b5018601f40318653080a0af42ef80710b02388485b8dcf1b760ac41a680b517821a9c1f887b317521d0428c8466a16f06d403e82b32133018c05a86a70f661a3c03a800720c53886043827b05c60322703c0eb03b536763348e1e986f09d403180c3186e414a688c6a70f661a3c7064d098702076261bc1b5087a031c060807d08ae116c7078dc5056602d435386a90f661ed434d86c30de21cf422f840d001244d46ee910504f63444140809288bf0acc05e80c100fa108421184251c0e344488280591bba447c054427587ba117c13a4b99882210946dd91051a111ce632a86570a9e030c3298e311b3a446c29e91288a570f741f183e707260e6486290b71c41117e22083dd00fa018c0da8739224e117c05a86a70d521ecc3da87410d8630dc251852b173203140608653028e439c019853b21e92e6606280c3229114ae03e81b500c602d435687950ede1aa43da86c3018e0304061815d0a56453c5cc827f0952078c84c8d4c986f1aac3d187330d521ed436186a70f661d040da80bd01821104061807d00c6194c1f183e70726004c20e816d02d210841a6817908c2446c29d81c90b1e076c6c44739836a031c06280c1088201f40318739094630dc05a82b10566373c6dd84a904fe35340188146986f1ce42518c3708ae110435386a90d561ecc3da87a30e821b0c3999159224a119c6b2853b21cf02f4062860d0c02052c0f0838106551ce622b81b5018e0304220807d00c638bc05a82b1056645546dd8399220a09ec1f18d0905021ce421290e7225938be03186a90d561ed43d186c30e6645641f14c3788ae06d422080c300fa018c32b86530caa153c71780b505620acc8aa8dcf1b763624882853d086e34242128c369c5f115c22080c300c61aa435587b50f461b0c399915907c64494251915f1acb35942c48dcf095235326b2ce2f095235928afc0c52293051c0da80c7018201f401880ef01ee09fc0b68169069a45228acc1b5018601f4009839902da0d348aa515787260e648628e1c9bd702d435386ab0f661e8c34787331bd60f8a0b1c2c302c5451e87d8de082c711042ef858102c51cbe22783dd0ca614e425180630e5e0e4c1cc90c5216e0f9a862c6532163022420f472f889e194c29c84a300c60fa42c78dcc82c7058c1f34275880a414a0b1c72f0f661d0423340c382c6030c06580d7019a03646f786ef069a345404182751fda346c8628fed0a2218343008e1d216244dc6e68333063e119458f85bb1c553fb622c8e1284eb058c06180d501b2194c13a85350a92365a68dc06f0576032213ac16308aa09d2377cd15220a3782202c6090c023fb213ac0c301b2033406b80af02c6018c6dc8e1d1bde34541cc91051bc209d43da8731228e0f9213ac6c30de2))) (q (q (ReplayFast.packedGroup 6 0x33c2399c01319ba09746ec446588b6424c22e843d20fa004c05a846505ca1ccc39e8cd104ba35ca39ec45d063a004c5b18a8f04ba37dc2708dfc8e6710f422d9093016a1aac3d186e901820af43998b751ad91cce21e845b212602d435587a30dd2117430686010e660cac82f8dc91b9e13845b142718d0e09c2399c43d08b6424c05a86ab0f461ba435487b50d861174009834d0d0e097411a8cda8d0f00440f5816d1b9213846e744658d5a1e543b786a90f6a1b0c21e8ddf1ade37846f18d8b09c214f429284a322bd104622e840485b701c420840c38186359a13acd6f0b7209b2009c01321b1058e15882ab1bad004e0099052818716ec6a84013857a004c32c86570ca6030c13a80c302c6004c20d846506de101416d8dad186d0b6e15e80c30bbe16040b18d390026018c3068601080a01c46d68e2105b625bc5b1833320ba35b4159912a88cb0f741b784048837195c32980850106022468284370e7a35e21b7c2e71a35030e0b18d390026194c300860b018210f422b845d08b625bc23280c31af6258470e905d02ee02046af84c701de12a463b8ba906de106a232c45b018234d2061c01308ba25bc22d8457087a03040b18d39057a194c300860b0186341c6bc8e1f00fe0ac482e81771aba131c07784a918ee2ea420dc36d2105030e20d90fb002611744b7843d018a030469c82bd0ca6119482e8177006203e4343858101860ac464f8d508d0f1834300824904a20cb2232c41b21f6004c22e896f087a02f40608d391ade0ac43438421084610946ba8d0500b20b7c054441b802611744b78457087a030469c82bd0ca6106c6e48d071af2387c159807f1b61106e009845d12de10f406082bd0ca6106c82e8177006209fc23286a785620acc6dd44658732020469c8063018602d435587a30e6635941f1441b802611744b7843d1a7235b415980c30b1235fa0b1cd39057a004c32c86570ca634dc0b182759af602140b98177004a03e46ce80c882c734e469b80130cb2195c329816304ea44646bb808502e605dc68d80f91b3909d63298d391a6e10148008163057a177c2c08275056201fc009806308ca25bc61b80b50d4e1ecc3a0841b2132372220dcd39002609b4203846282c70af469c8d370bbe160413a82b100fe004c031865307ba1104202816312de02d45dd86a70d561ecc3d187410e66456c2318d7d1c3e1084042841a9a73004c06a80cd01b2365c68a90791af534de009845d12de115c21e80c104ea0ac43298d371af641740bb8d5f01f2053c69c4d358026194c6bb905d02ee356c07c814f1a6934de0098653177635e482e81771aba03e40a78d369b6341740bb8d5d1b4303bc688c31f226109d613a90fb1a21367607280eb035134460098d6f20ba3544329808502ee03e464fc14f1a591bbe838868e84eb1bbc15e801304ea10142ef807107ba160471090d31bc236ec040843f056636b44b7909884eb1bbc15e80130182115c22e845b1a22327c683896f056609d2377c0cd01b21bba13ac081087a004c03180b50d561e8c3998bbb1af6258413a905d211a357a64fc0130ca635dc64f8ddc9a23004c3298d6d193e36ea683c0130ca635e46ef8c9fa11605da5ddc01304da101c343496f837206f46b0905d1af91a1e04080632079030e03180810d0e44f2009c0c30026035c06680d912de2eea606c2d901912eee32986090c0237bc71586ef069a36745de8bc11c4616ec2e78e1d1776400422a8c9f0b5925be00980d9019a035c06580c30ca637bc68a86ef057a0d3404188b5019225bc1288dfa92df116c4b786530c1218046e682750b522eea5b1cb6318192e661bc8c0c8e5f40042d6441f869a0c7c58b4013a1b2004c15d841f087a2e643978b99087a111c2268c9f8ca6388c70e91530a692e6621e86530882111421f8c3720aa14d488c91531c1d107e0da841e8e5f4544829441f8e5e107c00982bb21f6030c64f91511a0e37843298b98993f3fb44b78de11a22327c6cec653069a19a45e04d119c5625be22d8e128e5f107c00982bb21f601f4397896f20a52e661a68bc10cd238aa4b7c0630bbe37842c09157056242724b0c45d1c451cbe20f801321f6030c397911500fa018c05a86a90f6a1bc436180c30ca625841a68bbd02da00447044961883e451c009472f8ca6115c70e8b991bc1107e0da896100260aec03e8063083e437405a86a70f661d04397896f1a0f43ec0618653193e14e429a90d722a6341c1a68bbd0b7636b47074d07896e377264fc6531c2e378c7189001069a448c70f496fa232451470b472f80fa018c4b080130576107c86e80b50d4e1ecc3a0905312c2004c15d90fb00de030c32991192282377429e834d1b2222e439c441f92c21cbc82983dd00260aec87d841f02c7018c32985390a6a128c29d8162883f030c03986531bc6423c1a6841f1c3d1cbe39790528e7b1094483472f80260aec4b085df0b0243ec03780c300fa018c329873d01d6032404488b912de1cbc1b780b48e7b14441ee80c300fa018c03986570ca619542a78c9f0e7a362c05a834d0e5e107e45c841b083e0ef42004c9f8ca614f4888895b227d301e3298bc1176e14645d44961a0a6004c87d80c30ca6115c22d81b512c237745cc8e0e92c301f40318c07016a0ac400990fb12c23762603c96108ba004c87d86a70f66) (ReplayFast.packedGroup 6 0x2043298dbd1a5e34346d28dd7221a012414481e5046a28e437584070ee21a8c04b469d9aa6340c68f8d0b01a242ea205c6550cb20e3482e860d0c020ccc040815d04da2d8c204840b20ba078c8b2867d010a194c0bb80ef01f21a746c48d851a4a0c7c0f28049046a1aa600b90df0dd51a76329808502ee03e40dc916520ba078c34e80db06f2416c14082d7029a34a41418d2c8d3b0534697467da0ba35146a98d49035e036c1bc905b05020a0c16b8d5084e302040ae826d20ba021400986590c1a180432a8cdf199e09ec155806503720e348618cd504e20de416b89f905020ccc82d8409173109ee0408173031a05e483c905d0026337c66790cf198e332c15580650372010c33e808f0d3a1ed4354827b19e119f60098281050a0b5c66e40c3a1f601a44798d5b0d5a030a138d05d0026333c66a8271029a332a138c01319ba337c32c90db198e0a7c14285b91a4102d600980b504a2094c67141ff80660f6a05ac15f20ba0214329860d0c020ccc05a8177006243c435380850ca605dc01890f101d641e40ae826d20ba09c435582e50cfa195c21b81fe84e30e0412e82708cfb194c042817701de00940ae826d20ba195c15e80c9086e10f422e845b12de1ba46ef8d5d1c3a344c70f8e0f00fe19f2374c6e916c51aae3558d568d5f004c671427196c6004c32b8cdb19da333c18f8407086e09c205ac15f016a0b7c16b41c38e1e2d8a05ac15f016a097412c81c28d03013c34041ff83fe37da340c0850cb2195c329909083ff2d8c061840704e20c7c6dd85bb1ba9070e32c86550716057c82e860d0c020ccc3538df70c1218340ff8b6300d641740f1815d04da021432b80810812102c2038dd91aae1aac13884370866436c0268dc103d6417c37587710d5e1a043a483bd006e03bc00b81c31a4a01246c241c3838637ea387c4071aae1aac13846e9880e09c2355c31f1b8109c61388b2483c701940338d4c816b0574136905d010a004c66d8ced19aa333c15981af063e02d467d85bb19ba0ae4387827e816b02040338013057a33c439e843f016a1aac3d186e90e6608f40f181eb04fe3372399c2bd002616042ef845b19ee1624674415fa1b2057c129801304a2338a361d0b904ed1ab622d91188d0f0a0c84344658582177a138c27106c62d1220fc4590b59104606f9086846f019c11b44058d5a02d20afc15f21b109ee21f90c884e3194c58f8b17080e2c420afd05302be021c15c827f220a004c32b860d0c02182c21b840508ba116c13d8d7d1aee35e46688d6d1af63414138842506663504263831f09522cea13dc15f080a116c13d4405810e0ae413f80271c4109ee03e840502be021c15c827b050209fc8828293212610448b4841f04e211946e48d5d1c1e38746898e1f05660c7c07a867d8952034c8414465882218043068333212601f48828087057209fc0f1827b05020a4c23280f50cfa138416e8b628cfb388c70b8db31a2e0e64022842501a6024c00b867d0d3d119632b84370ca645346af8d03084a2e3461e836d1679107e009841f19d909c601880270c1a1804138441f8026336c6788cd7198e0acc022842501a6106e852809282bf057c8298405836a06e44b78d41211210420afc15f20a509d64e4836713ad057e0af82751af1057e0af841b080a01c422d8dad057a183430083330cae107c07480c9010610dc329834d10ea22e446488ad229a101c18f8dc8880b183430083330d4e41f4208841f0c16180420884c7080a0d3423286c3229a1a1c6e48e0f1c3e0c7c2548b148d87194c5b18b1717520e0409f8d568d0f195c8a684e11b9e0c7c58f840716220ffc21944658c161804263843d2126195c32a854f0d0e453423280f51b92383c70f876f1a211a1e3298b17180e373c18f8d6088cb10f4270914d1b9e36644b080f5063e037458c80b50d521ed436181c902cd107e30686010666004c3298cdb199e2a3c20f441b857a183430083330026195c3298cdd1bbe36ec6a8806b01d20c7c20d845b0192020c44d8887086e101c43e441b9aa2194c300860b082237742638de3095213845a9415f82be414a138c6870289057e399806d00260af420d80eb04e210142ef80c9211211940af8cd088cb0fc4484415f8026194c547815e84e3106c075801304e2334448482e508c909c622e841b01d6004c3b5827119e6242423283811bf91dae075801319da24247058465899e0782138c43d083603ac39986a720fa138413887b50e621b9c3b584651212128c292853b05ca0782484c06d0c1a18040a5868784ba0caa232c4e108b6424c21e806d0026194c66d8ce9069a0e645e084650a4a128c859814a88cb14641f1427188ba1bc436184e10ca60d3413885c31779106e15e806d0d4e004c32b86550d0e09b46bc8cd11af635a407480dd08ca101406490890106106c2a78d7d086e101c29e89088d0f0af439986a720fa1a1c20285df211216045ba8dcf1c3e3664711806703d610fc06e906296eb195432b90890a9e0af4036801316ea2a3c27080e9069a38746c98d8101912dd632a86572112153c1a684bf180d1a1e39986a720fa10f422e845b08ca1dbc3438d9901ba25823b7ce1d01ba364a343c34d2126195432b854f0ca613843438bc1176e1ed428c8731039e45846c846878de21b0c1a686871be11cf60098cd501ba)) (q (ReplayFast.packedGroup 6 0x1f4040846b08f634526a2c07d010233a46a0c46f1a73409c3b2434f8be60d3a69bc07d00fe34d43d387110e9e123c68bc5f31a2d34d6816899e872319cc1c84d2f8ce6199a696c7750eee1d3c3d4848f0bda1922694c127081534962b0855f006d348624683ad0875347e30c866699f701f403f835719f5345e1a788c49a2b13a44b141d583aa0322689c1290631344608e81889a1f01f404084fd0a0a342a686c90d132f17044cb4d0b92c6341e674892e9a0b01f403d81c9030d26164c285bf132d340e1ad882b9056170c4cb4cfb918a218c67bc2ef069d33ce0f9827887130b741c44cf180fa01ec0e5818699db1ea43244ce988de13a2671c0670e6e426c832909f001a08da66fc08301c6032266ec50109f1336e02c80a699af42d43984cd5873233461f286ef8dde01d2667c0411997035c03a4cc7809a029a64fc0ff028914be297848109e530de07f8170980f16142eb4bbb820a05c25ccc0d3008e10ac0494b758d1e01d25b1c199032e1dea59ec19b0ccd2c9601f807496232c44221844d1f812c467e584411f852a3e01980fb01fa070c2cdc5950b3618524fcc50d0ccd275e88383e2939301fc158906a92df04bc4b0c35906251b0e03f82b1069a1b0a484d067046d0dfe1c2837f0ccd23ce099850d034922b604785c90121221e833823490fb180c20447978f2e08e23ddc2f906251ede22c81c28f6b110c37847b38d321a0423347ab8bc2199a3d1c06d01911e861ad82a08f3b04bc09b80fb06251e6e1ca83e28f3308dc00a83e48f2f425c1f34795885602423c8c65f0bd51e3e25481408f1b047c10880368f1312ec0a54787894616040e14785a0ce05923c0c69300e91dee2a686668ef3187430b83488e9316243a490a88ee30e541f2476f88b6032214dc05701c60a6c0cd80a48ed70f247f090068743425434b439f87420e7c30a475b836e1bc23a9c44508c509ce153828303ce42f4139474b828e18fc1954331a1a208d2194c3290c0e0cc23a4d09707c91cfe03390628897019c225473d819e429a143c081050d1a0e03486828e7701fc87b473388864442396c2ab22251c9e159911c8e4b143c801471d8882449238dc07b22591c6615790ac8e1f016c7f9407580c601d20b3c07d02cd08d60338234812701ec049427380fe09ca0b4c07d02d105b603e816c87cb01a41f2408f80f6023a207c081081d0f8e03483e287d301a41f443e780d20f9a11cc067047108f6033823c8477019c11d414180ca0502206c0810819024603d8090812b01ec04a427780fe09da383c7ab0eb51b3e3db86ce8def1e8c3c246e38f461b8a378c7b3225d15ee3d9857a8dd71ecc3c846e98f661cea372c7270e491b8639387188db71c9c38346d78e4e1b5a35fc7270d7d1b563bd87788d831dec3a946ad8ef61b52355c79b0f191a9e3cd87808b971eec2e5457f8e3a15fa34ec71d0f311a1638e87888d031c743a5467d8e3a1cb233dc7710f2d19de3b887868ca31e5436d457d8f6a15f22fcc7b50dc117d63d085f48b971e742fa457f8f1e172a00bc685002d15f633d80168af719dc00b416580ce05922bcc0872021105e0448416815b020c05640a9810602a227dc6190af50c5e30e83168633187418c44198112106220ec08908390926037824884ff021c13f4279810e09e213ec08704f913d632984f489ef194c27b44f98ca613e2279c65309e5052e036814a814f020c05340a581060292055c083015505260368148828f01b40a344a18c3215fa20dc6190af9102e30d84a0862b187418a431b8c3a0c6a189c61d0625102630b865082e302140b84175810a05d21fbc65309f50e3e2018096870f01bc7e842cf802633b213dc01319ed068607b8144833f0684332819e84e309c40be817b1d2109c6758817f1de50516036814484db1bdc37841e385560b3a0e1c07107ed05de29a8537090213e20b9c7710e35058e88086ea82bf0e3c32f838681871c7439f40b58f661b0204bc0971bee030c0af8173031a41e4040815d0c1a180482e8097065a09b432a80b50cb20e2413d8b630812101c0bb90fb02c6355c03281b90386093c6858da91a66343c02480d10835070e05a80971bd105de0af815d0c1a180482e8097065a09b432a80b50cb20e2406190790cae1aac21b86e88187057c05a80970d5e02040ae860d0c024174196826d0caa19641c48b63081205dc87d824f02c6030c0b18de91b1e06e403280db06f241ec82d40c3810241746a28d530cfa0de4061417782be1834300905d012e0cb432a80b50cb20e24357840b20ba057413681c30d02021432c86570bf2194c306860902e605dc01880f903520c54051822f079215e204bc0b502be4174009809719da37b46ae825504b645940328dc91b5e0c7c0f282350dd61dc435181e320f205cc689817900f603441468045011d078e0af80b5012e004c67682551b92096c6d781e522ca41746ae8065063e08d437287b30dea183430083331bda057413686590caa0e346c980db06f22c3c165826f05020b5c6ef409782ba09b482e86590bf21834300808104e2095412d833303c6102c83c80e702e60a8c0bc818d05ae0c64353869d012e342c356837703ae020432981b90e1e416c21e8449081214d46e7831f14711c3e06f80d11a291ab60f084db0691025e35386590546078c30686010666) (ReplayFast.packedGroup 6 0x14dc7904e59818a01b40358ff30a6e39627f9c34301720784037806b1fe604fc7709003863e39727f9c34301720784062806b1fe614dc7324ff386863bce05c81e1004a006477984d91fd33fcc099833f1fbf01b40358fde93f30d544fc4e278d1e41c41f14cd799ae02421a1c66f00e201ac7fe84d309b210041d683470812187c31a8fe91f820d0c71385891f79389e449892d129211b409f8e269ffb18e419e8dd89fe718e419c8e209fdb0bac1994fe9818a18dc29b4fdf9cae3f7c721806d00d6394e0a68e529fbf01b472b806b1cbd3b4e0128019025e0d640994e579cae05440a98ed29caf3bbc0a78f1a9c8f395c0a68e469fa305447b94fcd817207841aa81da9f9701b40358e591cca05347244343817201bc036806b004a00647378f35029e05447ca8f011eda04cc1a181e09f933f2c7e385871f913f2e2c4858f1f993f0e31a90329f8301c47d84f4980de01b419448f186b623c2722ce450b12392a779c88903a221da775c701060d3b5e0a881531dad3b864a081d111bd3ac60a78ef09d5704fc751cf171e46162478e4e3186b23f7a717c5030ccd38ae49381d111b5389e25690190919388e09f88929c4301bc03682f9065d387e2ae85a89c3b11b470d90192029386e08d903a9c2f0aa439f4e138d0608da707c2b5046d340e23087818f021d12364c42f02cf0e7420b4011869a0a143648167000a004468146c98d921b1c37986a10e76001c0474e0d89c205b2681c2a71a05382e2418e0987521852702c4ef1fd108f6157823c8987040c26181489bfb06e40a0452f8a02104c2974ae588ae0ea420c49f795ca044c08d89f695cb270408a8ae49bf737ec3ec811b0fd937ee08a8113109937de0368147005603223b0c761030d37c631f86149b5b19d47fe45ed8bda17bc6d64def8a12153a6f6c55d200d37a617e81230631379e1ad80a3053d378e1e083d1006d07fe00e81fe9bc3020c04382290541242648480749bbf1d343ab84ac9bbb045481d4d85906a170c4d147d79b0a1f5a6edc6350811376633784089baf141c6d94dd58a1e10da487c5c9121d373e11184fa9b9b1e9c3808d6a9b9336f44114dc5a1c60c1a6dec5c1105d36ee1768113060d36e63d387010cf136ce0448083086d36460438d911b6605f40bf8eea9b67364404180871d0e05ec755490f8b86243a6d8c46f091d365e044808509fe365a6d7cdaf022a044c4284daf8fba046c3f74dad891e36a61838da58db61d52479c0830056006c04288f3033d36760418087053d365e23d84f89b27020c04382a09b030d5c6c04d7f86a635fa6c8c083010e02147518f4903023b826c7c5c31035362e6c588a306c621ea6c5c35f12070db44814cd5888e33526c2c5c3100535fe04180871b0920666bf88189b13204c2e188649b0b0b7414f4d8184360a82345c6490d161ec26aec61d1ab935fe2e1889a89cb14542724d7d8112021424084f89af700ac0a248b98a2a22e26bcc059015107ee0fd81fd0c291d8e7e785130ec61dd42a04d778a9214da6bac06703ca15ea6b9c419216220ae280882a9adf0acc0de909e841307941044d6d81ca0a540544d69884a108c7464d678aa6155c5b64d3781c63a4a69ac4410dde0f9a139c5bb04e53486270840c9a070a146814d1780b604ca681c08f21c243ca4cfc59f0491266e36386a1012125de89c846281e303c407a8e7e92c715f434842cb80be00da136c2a7059609b4879494b889e16141f2492f85f20d6418a472181ca02a21c5c2e90e4106661c581990ccd23c628780a30351225610d831290c719bc333482b890213d209bc0f902e104c609b801d02611df644a877d125d1ffe1e490068efb218c3ff882b133601f403d877d12ee13444a5811508da062480e848e8efb218c3ff807d00f61df4462c11503111df643187ff03921b5c3be882b1336267c2a0851909a6252a44ac8630ffe20ac4cd899f00fa01ec26b84cd12ee252c28c81c92092061c367877490c7340c4b1882b1336267c03e8081118a23c41aa866f1a2e25dc28a84e70eca1d8c38387750a8206fc431892f099a252c2399015112a0cf41c54863933e1454040807d09ce1d8c3ba85410eca1c1c415899b118a23c4337846f1a8a34844a586370236218c1a184089a43267c315814d0959345e415899b1a06258c46288f10cde0d540eb84d7125e351408d886306860e2a462c99f06c62312687c1d10a81340e68185030ca620ac4cd8d078c2e341a685c0a30545341e33686669a0b180c27d4cfb8c22106a4c2c5150a8120ae415898489d7147c275499788da24363a7848c905734144bb86711a6e34d43d387631a0a25dc6878997121a33ec30c882b0ccd33ee03e80810ca6342c4b183d31a0d20ae69a87a70e2233ec4154d1588f6102a686c2290631342e03e80810c16194c2058d0a9a0b343441580811a6a1e9c3b1807d1a6e34544978ce912c614043a787110d9e01fc68287ff0146345c6904d15933e01f40408d1509ce258c27f83cd081535961e9840a9ac318fc2634d5f8c7e0cb26aec3510ccd356e17c83169aaf0f4c20d47138e260ba46b54d538ce2199a6a8c1d7071534de0858d511a6e24ba6a8c10b00fa01ec6a887ff03121b443d48d349aa3042c4cf86210252218c32487a70e0235ac4624d4d8cbe178a6a4c6730bc5139e28a84e69a2b)))) (q (q (q (ReplayFast.packedGroup 6 0x29928e0c05501ca029263fc51f0a2a31fa8dfc1d1237546f62e18a2ca377414432442138ac2084c27d51178c92080488b51b988ae179a8dbc5c1167d46d61629130985f17046175185858a461204dc50f013546ce08d9144a303460433551b185be43728d7c5bf189146b62e786290cd546ae176879f207d2b762e08adc9873170461c51a98236447a8d3c5c31539469607180a48b4717dc2fd85a2a29b43f48a651a388ae178a8d0c6770e6d467e28c866aa33b170c51a518d8b7e46328cdc2ed0c62172a8ccc5c318dd465e5f885c314b129fe53f91970b8e31928cbc5c314ff29fc8cac5bf150144be8978c6ea1fb43f42f55109a21217aa8c9ccc30b862aa288cc46d2232407a8c8ca2d0b862c2a8c7ca1f0b862b5a8c4d1890b7e463a8c4d189141d451e8a38fd4a31f171c4dd50e585da43928c6c5c314c1462e2df91898b8626e28c1c66d2305461e045818a960b36a470d4a2b8eaa1afc0ad4a29945228ac2e38b04a30b06fc1bd4c0d85ce30328c1c639067e1022514c5bf0b8628a28c0c5cd0bc545fe2e185c114d545f62e089b2a2f708148bcc2ed060938261d38e08a2ef19742f151758b82170c53c51738cda178a8b8d0530b4e092c2f3516f8402414a8b6c5c30b8228828b5c2c50bd5311622b80c8953345ac54c85c70b8a29da54cca990b9231124f9c5c913e5313e55285c9189d45ae2e085bf0b8629ca570ca2b0b922b828b4c057014d459e08e911f8bda447a8a4c2df229130fe61f8ca90b8a310261fc5c10b7e30fa8aad155196d311e2e085bf188d45962df8ab6a2c717042df8be2a2c3331c151515fa24a10628adc4570bd140be8178492a2b317145f3515785be17aa814c519205145562e28c4ea2a717045f15151876240128a7c3a308a610628a6c4570bbd452610f829ca28f0bb455c5145a22e19228a1c121006d4106820864aa28307244f4476383921d8a1eac50b07aa34a289fc62119d944de19d8328a26b142c1e3812d08154236846837a99ef057467b513380660084099430985da0c22241c483006d44c65738648a25f16fc634512d85be0a8a895c3a9216144a617790558aae188c82a51279ad641047ff512587520e7480341fd83fa07cc27d5123879237b288fc649223b1e9c88dc7010e9e438288ccda5091d315628a851918a9445e2d587a698f7147c63d5115890a050c6b0438b87160dea889c5bf165d444606f903ca21b16fc5f651058b7e303a3b9d01b0ee54136236904c8f731ee424a48638c2e218a804d0090c95408667b90210cf116f62ab85cf0b7944061b18bd0a09b189482650f7879610ea82bd0571fa943d61e48400a1670b8485950f387ae10ea7edc5891fb543c610f84a0a1cf3c14777853d1e0d41be8378494a1c7072c0c24aff8b7e2fc257ecafd0b7e2bfa870d02f091d104615584109abb0b3c6ae4d0381b2340a008c2ab00211e36110878c939306d44e446c3836a1b0a6b9c4571ae535be0338d6e9a6b036469a4c07889e301a547c45b151d430e31290c2a0ff011483f4e0d836e383286fc03f04111e56069879489d711cc27550dd8ce217aa39dc2b10e7542b606e87328e5b036c396454d887e42b21c1c54d0705422602190889fe7143c7f950db81fe0b6a4cfc2c3133d1c6e066871a9bc30d5c6f04dbd8b9236f286cc25d0bcd435e2c78e12a1a701f403f8cf6a19f117416080c88d131a247eb41d783ae37ba866c6110b51432606b8e1399a2384a11ec1eb0479430e23684aea17b18bc312862b198142ee0f282b30469331e0708cc6a17311ec27a50b78aca00da7edc6211fb619aa859c6730bd142b61cb8423081915e60fc8578a153012c2b883b6a14f11542778534a14707c41244feb8556037c7f5509d80b202926d6c1db1b5a0762707c58f1c1d425e0368f228dc71a7c371820a8bfb17f42fb84c6a12b11bc246509388de2432346c68d0cd50e0e1c19018a1230e646ba508f89de05d2846c6d50e45422e12b84fa9e8701c40368f42a06301bc81850898302033c04850858c1e102a840c06b004a006430e861b0266332283fc28d012541f6338854ea0f7079411a507980e201b43078603098d41be3aa86db061541ae0e58544a0cf07ac39f42af855e42a21c7c0250032187430d8132859f03140358029218a0e3c16748b59ad622d2831c85320bf35ac459505da1c635aa82dc3631175415e3d38701203d07be0f781ed0b95415632285cb0f4925e64b885bf12f1357601280190ce6199c6ae83550259414e2ae84faa06301ac1314e318c3a38c2813c805039623ea39ec07d0e7916ae380830a8b4f16ac30185a6a03302e40f04f4d801e0fa2753cea71e9a05fc7574ea7830205ec7534d658d12401223cc4790a163592809c6210cd5404633990129fe7028c21d4e1783ca385a7f4c399081937366e6864a8ff7171c3fd4ef3829a1502770c0b91cb307847ef434389a613641a14e2b867e3d221a1ce2b1dc204fc72c814f02a20d0c05c81e100e201ac012801908020eb47798ff31fd222027f9c46d20621242779c02500323fa44444ee19cb238ac0a7815100e201ac4a084d9080224741d6854120461252715ce59068602e40f0807100d63bcc7f9815309b2100471583ad1dc218cc2368ddf09213fce062806d1fe5334600a800719a13bce1a180b903c203140368ef31fe7) (ReplayFast.packedGroup 6 0x3cd478b853107063f343fac4ff0ccd1a2e036807100de3cc422684a30bc225f426e806b1c9e18943e7806103d200f40a98f1720320e0463a81bd01ae0aac8a541e980de01b40388f3100d6393c05c8ecf093a3cbc1ca804103d2216c1a0812911ce07843fa81c71e2d07a6036806b00de393c2f0897d0f9e02e4030868b11120cec47381e11e2e45146e281cd03d20bcc4b1c96300e91a2e176868b06411786037806d004a00642f08f3909b2249c91b834510b604cc08d8ecea46f3ce4037806d0bc23cb279cce2b1e7222222f0c5e1230622222f0c5e11e73134c09f89408bc348dc42d834500de01ac133807100da3cf479c858912ea18d48fd85e1081148de18184d910b6009400c89270266046c038806d1db63b542c48975246e25e294cc941200e0eb41e69005124d4a5e4c0929311124a561b688baa52701c4037806d0c7a49ac3088332a46f1574038806f246d47ee038806f0b4d1aa60f286a921752c462888b1087230d441c851ed8a1647b283fc35923f5075e33a81d681a3034483f416f8a0605ba948c0f7028d06661aa8198a51f01447fc438b871635aa946c2df043609a26d4ce1b05de36a244ac35711294a2e80382131bc54a261ab8666a50f411c3818d6aa50b0454247528385de4a060898dc4a03b11bc08a848f203a411a93fc2bd0e71442688485e29b9f15746e75257810a020c92b527d86b6028c10f912c8873020c0448438a4f7021404484f8a4f3050c1975277865a0934199527585b217742f343d787ae47aa939c0e1015149c62af83c5200d004606880109ca3054c0a68e50a4d30f648f55261a4ba49a292fd26124bd49be83a86909857140c615526d8b3a1852546c7a7151a2a02935c63d0b512e261ec8b88a4b7158410b84faa45343ec2d28d7d8bba09fa0d4c1a9034a03e468b4c7f80ba04ca62bcc7f18ae3252615cd7d24a600da5bccb79185542f62b084fa9cbf42f49144e5785420a8c16a827e9ca70d640d481a5023e496a721ce571cbe394c721526994ca499e2e08a56a2b7456c04b526587a610ea931c3c508fa102a930c5c90b862e5292fca510b82291292ec5c90b862f9a92dc085006d49667c585e6a4af02dc8ec525581124952915c36706c628ba0b7c16f245537c62408df082ef05dc27b4795808e1e5292ac39d006d2c462248b10a18b431404b43a7874e105a8f4c147065d2f761588bdca20747a427c4bdd869a440a5bccbdd06be2de23a5c74b0651494e281848902de49448f884f8a4a3140c91984f5083205bc7fd515ba2b6117a59ac63d1e561852590cb211669493e197924d82061852925c4fb0c22157c2b083192493047c01b524785f60bf401b4b8986b20f145c44f2b85fe3caa7c5c0bb017a177a795c301006d31d67c584a91e551a36310868c971304a49224b3597120db459a4c578a3231d262acc5518ad49166f4831905f600da64bcc43080e325a0fec1fd04fd490e4c0896b0a26254a242c63f090a0c0430a4b17962e19aa6a9c5091aa52c5e1b383631632145458b52418146375262dc36306ce2c5262bcc570a3e316a91fcb7b06da2c9a590c36706c62c8291ec639246948ee07d80fd0c2940a608d9028a47302f40f052378c6a16a291ac301065548ce28184f2a4630bbc1768b18a45f22ec28c88b2a45b36e47ff522b891213d2914c6231915489e556836d1579486e015921aa44b2ccc09f8bfca447080412f513f8c5644fa1c8c341072148860df85111bdd487e9088312a43b11bc2368bf6a437006c09991dc8ebb18ac3ae866aa43314440eb521782d61d0a90ac0bd0a71484e0df9050a20703cc88150b78ac642da8f6c3c7086515962b291eca27f1d5c239851f095a04e4199475d8eba12b2877c6730f5e1b542a081bf21dd43a633990e88f7f44fc3df52118422088401b520f8c7a09142b183ed0b5148361f785a8996f170c60d4a9b9536170c65b50eba1d61182552c5c70b7e2a928d5c6272355465617385e69b4b171c8ca44939b4a124a2fac63305da17d2905c74f20754826176811b060d469e8d38cb8a3a714548e950258e021aea704c4571c1242c23b7c0710edd1d963b29024a40f042c24a52058a261502901c5eb240309642004da9823636a28ffc1a3034a015409950eda1da13ea6efc46d1bbd47f605e8536a39347247e751818f7a46028fdc125045a0c623b2c7650ea242528fcc3ff04c946063158519230147de2398513202947d66f19006960b046c58251f38a1e341a8f8c455083147be08d8db0a2db18ec8b651ed848216a28b6c3f10b51424e0e8837aa017170c5194c2da0161922540cc2d0b9217045404c2d985a170c5354ae1a2da2b82546d093151a17042e18a6e89cb11bc27251eb844a1282879c50f013e43ca8f4c4550a6d479e28c8e1ca3cb1884313862316e5478e0a3832895eb11cc80a4aed95da2bec2898af495db146428a8aeca3c302dc0f088f2a3bf02f429851dd810a020c0d351db8c4e189459451d983c206928ebc1a3034e038c0f051d5857209e28bac39d0831313e62785c10b8629ea627caa70b92314261dd175189d2a3654685c9187540d623585f32069474e28c8bf6a3a30f346f65035a06a102a8e7d0a108014736089830aa397146482451c98e0e1d92820d0410615471e0a284c6990b32142e38a88a38b07240c251c38b8e)) (q (ReplayFast.packedGroup 6 0xcec73945ad935618ac038806f00da3c2c78085ad06651f3e0368fcb0f9e3bdc0a88ed88f9f053c0a98f208f8f07a405c806d03c223ec7e581d11dee053c79046ff83d20d0c49e88bb0dfe0cfc77046ff859e02e419e8862871f07a4012801902660e3c26c88e6871f009400c8133025a14341c783431356232c1b18d5d11f516b6038806f0c22232c6b586ff1fb219ac2e6858f0b5a2662354c9811f29193635487cf0f8e193444480c5094614dc4bc81e900e225c40e88f7c92e31f3c80c46a98f9e1f1c3268889018a128c29b897903d202e403786a903c207447b646a9911219341a187c713561f3c4bc81e90d5224d44b88367113925c6236861f0c7a26642c7866b0f831d743de87c10e9e1b54779903a8d531f3c3e3864d111203142518537068626ac4bc88670fa207a405c806d00d601840f081d11cca3c847b9814f12e204fc09d83491dee1ef431e849d0e0226647bc830b07be010435448898f9e1f1c4bc864d0686254431f889d06ce26aa326c7c71e3622243e780b9004a006426c864d02663962444c9510c7e222278dc7c703d2128c47387cf0f8e25e431c81e90a32227c05c806d03c2074409f864d1e3525e60f488fb068618dc47f89278a32237a3e3c7cf004a006432187c7124e237c31f84cb069204cc77049278f9e1f1c49381e90a3223fa3e3c9270f8e3f7c30f81e912f219243d886e50c861f3c037806b03a20dec16283491dc2042c91191449fbf18fc49e47c78c861f3c01280190f8e13fc28181351fde3f7c1a4863f09b93f468b5837a8f8f07a40e889270f8e25e27e6c20104c51f1e30f81e90c921ec4372837b0f5e1b542a280df00c20aac0de84430c0a14443d387110f8e13cc0628029207a108420c4f4986be23424bcc92703d225e44368367107525e631f897910a53ce61198592924f07a43e7861f018a02e4038806f00d607844938f391e9218fc46f85371a5d3d2679c89270f9e02e40f08643004a00641a48fdf0266132c7a1c8df06ce221279cc7cf0172078432180c500da01ac25185371e720d244ab4f39924e18f43e780b903c2187c0f4868d018a128c29b807100de01ac69788ef0b9e23d2697c68d056e07447b68f7d1cca44c422789f92191249e30f81e90f9e249a4abcf3b1fa239ca493d1bf11fd1f3e30f81e90f9e249c6978f3912ae3d0c4a9896b08e63f5c3d387a50f5e1c043ab86d5095a15040a68f4892af1f3c69789270c0a255c27f8f4312a63f5c3d387011f993d0e4938f431e721a342e6806f124e190c3e7864100e2169a4abc7cf12ad410632184dc8f8f434c3e3494785da4a02482c40b078e0f3448285c5128d3ce669781e9124e1f3c302893d1e7214647edcfd70f4e1d3c3808e1b127213fc7e6cf4902163f0620583c7079a245c2e289929e9335ac4684f398f9e3ce44428f4380de01b489b4f3992a60db49174e2188da12aa697c1e90f9e214c062807100da14dc43685191a5e3d0409f8fc1067620ea697c1e90f9e214c4368519018a14dc493806f00da34bc79a8e211ffe1ebc36a81e910a621b428c806f00da031429b8f3500d639bc0a885409c43214c4368519027e20ec346863d0b0a2182697c07100de27e443085a70b9a1a324fcc58f1fb52606036831f1e75249e3e781e9124e219c429897d868625e628c886c924f1f3c493895792ae13724bac79f0e160c824b8c61f0cd60c7c2c7889d0c7a26624abc7cf059e02e401280190686193449e813310c73f7c7e681db0a06218a49ec1e92486146428a893c924f1364493494187be0f8483449278f9e25442fb82cf1a960cec44e813f0ce627e40f480b900da009400c8805025a076c0e481131d9924861e6900691cf26ac28c89509177221428c889e8f9f132c3e748b58ce60b842f547cf8c7e18dc3e78889913a216e4d5836d11951f3e31f87cf10da20ec1b6883e8f9f18fc3e78825a35222023e7c61f03d219243d387010f9e0d54412885b0f4e1d3c44491ef1271222628a90ee90b7187c32487a70e02248408d88b4904b0d542fb82cf0a0634ba3e7cdfb203d178631f87ce83d307a44a088bb111218fc3e785e103d2132c4a045e1924e216c2f091a912f91f3e19b8e2083d325e43e7897503d2128c062807100de15749358889130214dc18f81e9104a255c1b388e6904b01c40378f8f09523e523e7c1e90f9e17844be84a300de01b47eb87a70e9e20942d78971253218443018332904b3d242f0897d1fae1e9c3a7870106760cdc42d80b903c207a4251806f00da01ac7949041060e0804175826306660b7c3018825253208144b84f29829e05347334d4b80de01ac172826698eb0bbc2e5495783d20cec3e7c13f111107a66a585e1094613744be86250c921e943ab87a70e9e1f3c0f4807100da01ac2d785870b1225c47a284af096243d494c846b08e61444572895709fe13ca45dd29513011f3e63a87cf05ea22ea3e7d29712ea3d0c1ef81e90b1a31d411885e1094613744be86250c8a1ebc35e87a70efe01b43cf84771e721f3c7a34d7584463ca23e7c7cf00e201ac0308f2f16ea258c020857512e20f342004b75807e35d45ba4f3980da01ac72d4f2f81b203740ac4d4ba52e25d263ac88913023d2419d905b11cd1a2e226852683d301b4035806f1c9e352c2f0897d0c4a128c16780c509ba3cb40f4868b02a6) (ReplayFast.packedGroup 6 0x1540564f1b8452414a788c45d24fd3c2e1a4826087b713541ed4ef381ae3bca178c2f1060d3bce06d80df1cc5295e06b8a569dbf14f40e947f58c36194c3fa4e2b8a2a404a026c04d24e5376676f8dd91c553bb607c80fd09e93b8e286840a8f770cdc3dd4ee18cc619840d14edf830238aa76dc2b304753b661548ed18b1228321f9c63b0aca0fcc01b4ead984a2e141b68b309d4b113c86b4e73819a01d2732c2c104fd396619d824504c139467288e8e9c8339047424e519de205f47714e419dbe05f47744e2b9d5a05ec7524dd982fe3d2a435c98f106a08144354dc59dda3b9c371c045051a1b8c0684d49806204b253dd23b025929e607a816894eb07ec13c4a739e2212a47864a7182a23b6a405c80b1ca23902537c577167929ae15690ca84db079c141826c94af0a9c1684a458cfa1a92519c0ff028d28ae02781329443114c1d181c2941b338c1f28823801e005439f482183a207244f2481f903e305c0e489ee903f07440e38a0c903b170c2eb475d873a47c231cc451088a14fa2b5c06500ce0c8223bc0f70291081e08d8eea840718e453c8d4914da18943ae8a21104220741018a571fae1e9c3d287b10e9e1d5c372820708ee29c4338856b058a0dec0df81c7136637bc28884d514d611b408d84ad095612446e2813b072a012c2b883b705e240322b5c47721ba29c223bc81f0406081c31c8a791a9229b452b8fd70f621b943d786d50d7a1e9c3a7875d1442074470d837b14d60aac23b920514de13fc205810b02b600fc1d0c0d7074201d223bc81f040e183c803856f14e5081e31c8a791a9229b47eb87a70e021d745228a2084071d74510863914f2207c6a48a6d040629cc25082011fae1e9c3808a4484070b943ae8a210c7229e46a48a6d0b5e29d47eb87a70e02080c519833b048a208c13042038c7229e42d7875d144228ac10382030ad63524536813f0eba2884176863914f21894410881d1fae1e943848321056608dc37391ab08ea11dc2be4a2b8eba288431c914714f124f616190a290470804522481f8c7229e440f8a750b5e29cc1e68a6b075a352453686898d12401240fc75d144224f431c8a79103e28cc1e68a730ade451a40fc93d077e0f3c40f88230c7a09147958a2b14de29ec6a48a6d0c7229e489f87a51fad28ae1df83cf1046207c795863d0c363524536865308f613fc30a84d5145524f61d68a6b1a9229b431c8a79127a29ea522c6791489359621f84629a9318e453c875d1442132c8d48a6a967b017c1174a7786ce29ea31cc639067e28cc53d834706ce295a31cca7b0cda102431c8a3306da29123aeca7714f219b453b8a79068a29ec59e8a33081218dc53684db09b229c45358519027e11b43ae83670b9a352452b487d868a088c6b283130cbe21f427d4d658c2213ea53bcb3d146629dc53a85af14e63f9410983ad07a20f041e68a6b1aca29b440f8fd50f4e1d3c84a8a6f185634bc4d94d659aca3f5253bcdcf14ee29ca6aec6710bc529de2df8a769a5f045424a4b3d967a29e4623c639188d2cf617c83371a5e2cf453a4d2f9b9e2a62623c33920650fce2b183f30b512cf640f88230c4616bc539822306260c5c27d84a1042619940858de3079a03e453583a920b229ba57ac129125d28ae251860f15ea13cc53d914f15ca28aa57aca7b0a6e176c1f78a2b8bce169c1728a57048a0d9c51943a98c1e13d427c83a923e126763aa86e51fa12606515849492fb115420b49718a1610ea1c6c35107190cd619a9036871b0cd43dd42e186a60b84339838c92d7017c92a493d9aca40b249cc2a921912416623915491cf067459e48b381be118a444c0632295218e06f82cd08c61a0437e485b888e0e641f1478f83761e3a405c15302a23b4237fc4ff21711aa63138fcd21c916b6037806b04c9162e8288fd68aa3189482e438f83d20b3c1c786430aa23f5c3d786d50b1621b428c84dd2092186c3ec850d107e0d8c80888448b170e3c2a8864d0b5a1aa440581e90c86031429b84dd0dfe14642c5868d069217346a446ff8c4a01bc036889f0dfe0cca405c1e9018a14dc405833b2032216c949899c90b71894038806f00d6146434685cd23f634bc477480b9176227c449868d0b9a47ea2c5cfd70f4a1894038806f00da146434685cd06660bac7e4858a8d5319341c785510b5a202c354458b80e201bc0368f9f1e6a162c25385ca90170e3c0f485510a321a342e6831d0c8635241a446a9871e1aa42a847c78e560eda354cfd70f4a1d5c3128643027e13743548fdb127a2bd44b546a988d611ec49e84ac8b5b07a432180c50a6e01b435485ad09ba04fc79d893d08f63f6a354c1e90c4a190c062853700de01b4354889f09ba0cbc37fc8d10c260bac82e92810216202c2868fc08d5301c4037806d0a321a347d88f950b9a27e419485a7112516b603785190d5115461c788530aa2042c4a9862120ba22ca2a8c38f12a6031429b855103d21f3c909902c8aa3190c49e84dd08f613fc482438f871e25444a9864d1c563d0c6ec838f12a6254471583471e850e3e0f4838f12fa219a1c7c38f0c9a07a4038806f00da16b431982ed027e1bfc1a1851909b224e4236811b1c363b54767874d0b9615442c685a913391bfe42d85ad871e031429b864d03d201b437f88e7113a1f1c2d6886306763cea431c06b029e))) (q (q (ReplayFast.packedGroup 6 0x290474745b3a34216ca2ebc2c1010e039c0358e9312b60322078c2bf1d0e01fc15d8e8905863a6403282a5018e037c22286b121fe1a7483a85d70bb216ec3348e911d2a14e426f84ef1cfe03c41a6816c9b1312dc74a4283854e0a0a6c2c101249936060a881451cf935fe221913a903b20747414d6580d603a406446fd80fe0ac484f439f888210fc2218e8f1d223a5437e8a2085970e7c16543259d160c9473e474980d6039c1ff8e8d07fa3a3c749839508823a5c0118a4108ba032415282c105863a1c3a48e849a7312ec519495b83ca0aa406f845d08ae3a547488081088201a469c87372136419484f8235037606dc18e895b1cf934e61cc83e5180f162474b4bb5807e2de606c80749447288c1f24a4187fe3a341ca8e990dd63a2412c8a4096433a2412e8e8a963b037c2334a698b1208da141c283059929561928e8a94831614806894b144746842d849c780fe419a484c4451d251fbe2c387930fdd207612d8e8a89873a4c2c082a90f2633fc67e9099088211142218e8f1d323a5437e8e8102a2130c73e4793800600344844595810210fc84c44c387da0fc401185950b0201c4261831d1db641dc34780750072051c0818b348dfb0fc422c8d768987052426181010b351bd674b86eb855a037c37582cd0b0a110437a879310391bd615680df0dd60b342c286f70b8e16c2375c585055a037c22086f90dea1bf484d86eb0d02252c1f385d91166119c1c983990a32108474891f11d2926be74482ad01be3a9474289af136b093474549af9d123a5c156844101be3a0c01f80750d1e1a643758681180e1704459497b828a03fc0a58e7f036e257e25d8e9492b7327c73f49339c1e3a3a179c2df05e524968808c1c91e72fb41b18ba090cb214443285c711532dbc43acc1f06be2f4a432c5c710b32164597836d170521661b384bd86c62c6a145cead06ce0a2a259c4bd09661852428c8511462290c1b68a6890a348ac520835f14a921265908b7890872cb41b68b809037351c1448d009027204c4da811b135d204e08981151445203e28784328f0303643c087f2900712fc3fec14f1aa91fe602a81348fe7108c6b247ef856a42623f5c7eb0b0e162470c47eb9ba616146e147e9823604544e347dd9e460c7c7b747d788de34e4271479186c60d9c58c471996a215fe5d3835f17e910a65da8b5d06be3002207d0231b610e460e8908d0a810a2e1b18b1c833f04a40cf4271848a099a0cfc3590a1a4772016c01b005a08bc4518d9c805f11bc9424023805e0bc46de8022805f3614011819f11e63622011cd85033e00bc01182710fba364414588491afe204c421826f10c90a2e6cb88511086071c01184291b2109c66c2802f004609c41458d8520960e440418085038e103c19b8dd8881f3614011840e8853008c0428115069a3b72207c3371ddd0e4643a8d8b11a90a2e17887d684e3412c3f48d9111520bc4138826f11f109c61c8881a805f0a2c017827085e3020c0438d80805f020c0438d81005d09c6145819f1b0a00ac00d812d10b21f744258865080e09c2145c089010610d46eb84370a160f2400d802b025e10846c287910c86021414587f312b624944af81c9022a09c42d78ef51d020fe41ff84dd01a6394471c84a31fea3352145c089010610d400d802b086e142c097865d0bc60eb46eb84211b0a1e4432180850516364413883f909ba39442518447081d0a2e2e687910ff21fbc84a874d101e3f64715419f926613540cf8113003600ac1818179025a36141388d9101061fac4bd81c91dde3a0414584290e3215fc352871b02b638e435d825b04ba1c041788dc48e3336440418e8105161e4404285af0ade1c64773824d1c811fae0898ee484e30224041808504e23a9c7a781811d51067e4998d85010602143fe8dd51b5e067c3f588029b5f24cc3fe8dd506063614015801b025a23cc01747fd92660c0c6c28083010a1ff40cf850d11e6127421c802e8ffb1ff42df8802881f216c1cc873102d616e420749338f220c0c6c28083010a006c0158133033e36bc72980850606020c00d802b0266067c6d7905b223e24ca82dc303003600ac0998083010a067c6d78ee59d4e16e46c84ea78112020c04282711dc9394e88f87ee9bab142c1e984389b0b02dc6c281e103b635fc6dec0890106375401747a18106021c3d048a3803600b44514d9d86b636726c2cdd721ba0b7c017c90f1b7a080a011cd970046020c017802b003600b409781330a06394a4c7c35924ae143c48a8dbd0b8a37844c748a385be08ba0bbc6530182022404281768bcb0b7c2f2479191460b7c3c88d9c9147228c6c24903807616d473986850d31228e8c188a32306412c48148a390ea228c1af88d490eb0d8c1b38874920721ec48188a891e70d6c4794e519d4e3942828c3ff0941404e30390cca01b3a0c2b88e8c9fdf02fc06085de87130d4c1c44fdf8cbe455a7edc50b07a642146ab4cdd8066121c0b88cdc9f9b0a8407280a6842f158410b8d5685e70d5c10d829c82230bcc08883069f97196c2f54fc989de14c268dcd1b0b4907b60f281ed06093f0631390bf22f13df6838872899af034c42d842519ad3dce2128d028fd717043f549fb8cb63fda4e2c9fb023627127a5c10b0cc2198c30d861d23ba36ba535c0df14d53d0e31e83329e433e5c18f8f3c815b) (ReplayFast.packedGroup 6 0x338c41183e88387070c1218e9901fe39f4012802b057a3b9c75482431d3203fc73e81b300fa05b474780651ca610f422b845d0d623a4474a9107073212a41f141c381fe39f40e18e85063e05b474790851d12036c1218e9901fe39f40d9807d02da3a3c72980ef2106128c2548e9508ba14dc2a385ea84873b9c0b68e8f089e070c742858f01fe39f40d9807d00ca394c6d186b120ca441c1218e0f002a04fc1f4424382da3a3c22780ff1cfa06cc729807d03863a142c7844a83873b9c12180ff1cfa06cc03e816d1d1e394c0e18e991d1609544bd41c380fa03fc73e81b31ca601940e18243080a1adc0b68e8f01de00c41618249063a1e3c74a845d1db9090e0b6908c838705b474790851dce160407f8e7d036601f40b68e8f1ca63a2c12a867f1c6905b607f8e7d00ca394c67f8cfd02da070c2c0824309823a142cf8e99098a39fc03e81b31dce368c37d867b1b3a3a2416883670bb1131608281070b31130607f8e7d063e05b2228c79321310dbe2eb8e84848705b418e80ff1cfa00c44848e99133e0dba0e1ce930066090c0e18d891c3203fc73e81bb088611441fe8e3488a305b418e80ff1cfa0fe4746804104da0dbe18f8e8484db394c1c38e8700fe2222121c16d063a03fc73e8031018e10f422c845b04923a547498e991d0a06ec70c83fd0d8638d20b6c0ff1cfa0194729816d087a11642298e951d223a4c0dd80811c321ac434083f90fe63a320b6c2430d6e1a541fe8e3502da3a141368e8907f2333c746426d80560dba0b6c3fd1c6a090c35b86950d724194729827704da3a24057816c84db394c136807484ef332c136c0070469090e07f8e7d1ca603bc01981b91bfa128c0e1858107fa38d40a88e811d260e7c70c816d04863a142cf85e684871e4c225416d81fe39f40328e5301de00cc12182bb05723a1474381b900fe05b4773909e848703fc73e802500563aa211ecd9d1d0905b635a90d102821e1c11e4163863e08d207fce5301de00cc07f8e7f00fa1684806816d1d320af416082c31d123a1c74280db069a019c0b182431d1e41a474a8d731d223834224906c848716840b68e9905863a1412182c11d0e07ac7298c07046d090e2d0816d1d320b0c742806701fe39fc1608e87069a0af474480db201a031c03e8e5301de00cc37390d120ea1cec84f41638b4205b474c82c31d0a0b0474381eb057a3a2406d80c701fe39fc08181011ca633fc67e85810b363a3c4e38163046d05b62d082431d120ae415d8e871d0a05b4373826d0b020aba136c16d0dce16841218e8905763a1415c8e8703d624cc2d082431d120aec74280ff1cfe0ae4743834d0202031c01981c309823a5474b86690b0e2f5a0b6c0ff1cfe16841218e8905723a1c1a682bb1d0a07ac80680c71ca603bc01990ab20ea09dc0b685bb0de5090e1368e8f08a23a142d080c70066090c25f81c284db1144742826d1c6a018c07f8e7f0b420afc74380db201a02ec03e8e5301de113c6d189c90df605e4262837706f2076474044c581b60b42136c0ff1cfe16842288e85057e3a1c1a683e51d020de406d826d049e3a0a228c0db201a03fc73f807d098a3a54228872d1c6a408c06d8e1710391cb680686c38fde3a5a262c90900ce036c80680ff1cfe01f47298da30df6131471a83e50e5a3a02262d00d01fe39fc03e8e530b42031c01984c51d1e163c36144c5898a070c2c09098a01b03fc0da8e7e8d87112c18e87888b4303fc73f80ef0062403483386c70b42117422b90b91d29168683386c7201a3b9c07f8e7f0b423a140818101006233fc67e86c30b02166c7478ee5138f06d472980ef00660d344e3873b82da111c379c4df21623a42361c033201a3b9c07f8e7f00fa394c0da85a11d0a019c84a8da30de600c413f8e8703d61cec2e186c2a1733a44706834d1dc9428e85884190a0213d284ad0951d2a11342248e8f1d2235ce6b98a40a12b41a4846ce8f210b11047495069898a2902833d00d1dce03fc73f81b50b423a14033807d020604047298cff19fa101482d8e951d26110421f8e8f1d2213142cd8a20a0b7110c749500d9dce3a642d08e85201a408e2c38e96a01b03fc73f81b50b423a14729803104fe3a1c48489c68b4329542d04ff5807e22227a7c44f0e9225ee71a867f0b0a3a5a2d0c103020200c467f8cfd049225ec74785998b32168430a497b82060404018824901fe39fc729897b1dcf38647494ee584fe3a1a4bdc5d71c6a33f467f8edb1d32113c2c0807d12f619fa76ec78f02823a5425185370a9236f66de8e808e6b050439a885a9ca70a94018827f1ca53b6e2cb926c9d5b1a0458e4d7fa2722c7234ec1b11afd16562c382b5046e1bb4340869d0b293aa66b280c91c6a3a9e0758ea582a23a02729c2b11d0d1c762c0859f0e3a3a3a343c07f0d0d394634090ac9c33036406e8e189c830a4c74347ef856a1fba06dc0db01ae386674083e51c690b4615682d09bb303646e9c4431111371625483e69b7b05446d7c5d71c6936761288e8a8b2b0ad421e845908a6176474a8e931d2203642ca851d08cd364606c88889483116c0e1495b81d61e8a3a4c2530dea3a221f2c3e50baf095474543e587ca0ff474743e59d0a3a5c2c483ff1d1a0e543a48e95089a0f9439b9065055e3a1c4ad8e8b04b6097474185d71d11256e74b83fd1d26)) (q (ReplayFast.packedGroup 6 0x427c86886f10d1e002c742831f04ed002e00580b11cfa06e41368e3500c60014065800f0de21a3c0788e8d020a00e401f8e8303e2001405d80b9016e09b471a80ff0492160401b925507363a441438e8e820b02c473e81b904da38d403180050196003c378868f0385003e00580b11cfa001405c80ff00fe02040068e871d22003c74181f312d63a34078868f20ee058c4da8e8481e300141368e3501fe041c69b83e4801f0b14136820104c6001400580f11d0234dc1368e3500fe3a1c0078003058a032c1c380750d1e41c438e85e681e309b471a80b102a239f2005c0f11d0a04140b28e8d01023a44002807d1cfe002c001831d016239f41368d9d01da070c34786b31bfa128c1fc8e8f0f1e3a542a482d0838709b471a8005019601d20b2c0b11cfa00141368e3502ca05b67538e8882cb041403f8e87016239f4002826d1c6a059400280cb02da1a5c37d844b059905b613681071c6904160588e7d03720014065826d1c6a018c378868f1d2604140838e8c82cb34dc7524105816239f40dc826d1c6a001406580b9016e03fc67f8cfd1d160c8c19381051fea3a0a082c1f1059503c618e80b11cfa06e400280cb04da38d40a88e811a6e03ac74480f11d1a0fe474780bf000600344438cca81e3010408388890d1e003483b823481b714f429440b1816208f400280b101d63a0474980db094612fc25d8e8f1d2a11040d882b3020902c606d80b102da1a3c0b28e8501b6128c60384bb01e23a520b6c0ff028a3a240b28e8501b6128c18e895f055209b471a8005089a04140d88e811a6e2de413b800913ae1bb2082c005019604120b2c0ff14aa0512078c44d20e20f9a002c00502ca06e473e40db81fe051a058c4bf1d1d00160e18e87010e02c40788e8f00e207ac0028e85055209b471a80db00c605b484f80811d22114c06482c11d3207e42c0879283f3001474290230ef9070e05881eb000a3a14154826d1c6a036c031807f213e05b61368e351d261a4c0838e8d01e20fe4747410780822de2058c0b120b63a52058c0f11d1e12dc749826d1c6a02c40788e8f03d60014742843f1d22041c510416581e23a3c07f82da81e33a4c0f580051d0a0aa41368e3501b611046038e12817f018c84f88891bd64344003813f0469001600282c31d3207ac7498445057e3a1c03f82a5017e01bc06d826d1c6a03fc0b68e8303e21bd474781c31d2a05942c083f1048e052473e81b901e1070e1368e3500c603fc0de8dd30de200e43a0827282db00fc03a86970df60a0a002ce9300de07ac162826d1c6a3a5c01180c902da070c74786eb1d3207e422e845704923a54748831d037a0c94254873510b60014883869916f105b61368e351d2e07ac06d80ff05a63a3c2cf845908a60fd474c8e951d2209141208149080a05b2169c581087a09b471a81eb01b61bac74c845d08ae3a54748913d0e6e426c37d8745163a42b429d8e8103c20ddc52b82d31d0e112e1408578880b06ec73e43e980821e020f5ce8903d63a5a1f2cd811d010dbe3d98b7883d708f40f580230b0e162474c8e8f057a1dba157c31f112507ae0f5826d1c6a01bc74280711d1e3b9c15990851c2507ae11e836f1d3209b471a82b503d614ac7438ee7055e41dc34783e51d1e113c70943e584da38d403a804107f23a320f5c2b504da38d421e8ee71c263a3c2ca81eb1d0e0a4c0f28e8286df008c1368e35057a3a4c0648e1908b6115c7478e91227a1cdc8328cd5007e3a0c1258e85055e3902139c03707360e8c74687f31d2109b65908e9306de3a5c07f82731cfa09b41f282db1d1d0f9615484410b122c743a2909b21a21e62139c2a901b63a5c1f28e81035a0ff474784411da109b61f28e8101fe14f48858e94848711043b841f99d32117474a80691c3210f40f881f91d063a1c15381bd0d0d070e74480db08b6114c74c8e91038607c40fc8e8304e63a1a0e1c4531d22116474a845b1d32036c07f81bd1b5e05b60318081055a10f488888891ad200e41cd8ffa82cb0fe425b8e8d144201043c08e90820f036c2618e9681ff00cc0b68e8f038639fc07f843d089a111c0b28e94820b301c12140ff9dce03fc73e81b902da3a3c07f8e7d020a3a1418f810707d2301c729810508963a12083c26d1d2a070c73f8033018e041c04081659d2213bc8584107820a3a1407f8e7d00ca394c84f90d1020e3a6416081651d0d041e0b68e8f1ca6163c11d410581fe39f46de83e51c6a041415d82c31d3205b474789af1d2504160e18e7f020e041407f8e7d1ca603bc0188cff19fa3b9c20284c11d323b6c1f48249063a06e484144c19d26130471a816d1d1e36744d744059d2609b474a8ee7038639fc0b68e8f01fe39f472984a3027a101474c84c11c6a0544740854905a23a440408f4e880b03fc73e813d027e09b474a8ee702da3a3c0328e5301de0fa422e84050d6e3b72260c16d0e923a3a168c4551f9109b6773816d1d1e03bc07f8e7d04da1e3c35a82d11d0a06ec25480651ca6420c37e8e87057e0fa2136c2d11d0a03fc73e81bb02da3a3c2548e53063a36747448e8b01b609541268e351d0600fc03a869904da222488385811e990b4677382d087d300c403f8ee485a303fc73e81bb02da3a3c2548e530062090c2c78e9905a201fc7328e8685a303fc73e8e53037605b46d08e8e8487) (ReplayFast.packedGroup 6 0xd0c2d788eb0446451c422434380de01b4790433991f619b40d784db12f210220d7c8ff067206bc26d88fb0c42133c46f84db11f619243d3874f00e201ac26a88db08da0d0c422811b080212e61d684908687142433882cf0c3a0d641698d1f11b2454447541af867201c403681e9068623ec2ec88df035e144428a88e3090235844eb41af868623ec0f486210672176446f86490f5e1b543d3874f0e02132c46d90190f9201bc03680610d1a46ec61682b70c7206bc0e7903d0f9e12e4452836d10ee0ccc17c8845023635aa3e7c8db004a41e43e7810b061e125427d83b111d517660f480c5094614641c785370bb2236c09485190b1606fc3e7434383d2134c493834286731f9419c88df09a623ec310807100d6132c32488db0f4e04543a7849513c70eb420043398672275e43b836d11490ce619c87af0daa1e9c3a787e51bba236c26a91cb03d10ce62518339071e136c4eb43398672275e81688fa93ab073489880d702b51e360198025122e1e343dd49c7884a1c6a4e2c65b0bc526d687d829c8a3f0214064444f95da147c57b42438856011c1ca82431efa0eda1d3c4ed08aa0e9a1f3c44f07cd1d7e312875e935f01fc03d80811d7926a67e9840a934b194c30a84878912121c01b47938c1e1e4a4cdc44508cd25ee03a871d007a00124b5c4570831257e06f87f28f1f021c867475b80fa1d6a13ac2750f1e278a28fcb010a3e2bba499cdb90c8924be0d881bb1e45246e22291108a0f03540668eae886f19c428385eb086e0394443422b8456496c6f14917866e24ba484c61308fa11fc90881649167181c30885a4910f10dc84e843290b32a9454d48238b8e1714101481d9ad61c1435681c9208d17be1bd91310e3e15ee2f78eea841715ec36f820a8feb044c4ee422b8456401a3f7c5bf0cfd08ae692822b094109d63c782748f6b083c10e80368f1f1e3c4f7836d13951e7e4e2811502262ba23ccc36706c62aaa3c9c109216d1e3e1b1835f13a91e1e77c8f291e451e062df8c508ee7307c2df8c288ee34414609476f965e16fc59942b185660ac47c346978d2e304c0e38a088ec7216445441fb8c22181c306861303f648a20b8c17109f11d7e313862116b91d2e312862118ed18a662b8ca48b1f18a42c741858a1a06120b1c2b302c51d262268dc48e7718ac8cf4415882a337239bc44511651bce01886f28e6b067c8f04011836a0042223c4471fd108a633982288e5b11043cd41f783ee29ba38ec03b1ce51b2e32186ca83e306540f8470d831a05d2383c06b251d1bf61ac924a8deb0c0492746f3803a494a375c6531be11b2e3108e5e8d8f016c7fc46c380ca06e46d146b9858233ca35bc5db07de45c235ac127024242da358c5070d430f242194697839207444f54687a012412233fcac720962b5c1b18b0a87ab0f4c93890070c1e158477183d5228519ee09f82be8cd307cc73245e58c6a414c1268e1e8bb311b4312864923761e9c3d2874f0eae1c322ebc35b1a0d16ee1e490f08b4312bc0ac86bf0ebd167e08a904c8b330f4c6f645958e9605122c9c5bf2385163e2ab85cf0b250df60cb837d03b915e607581e08a57194c7174529827e0c8219ac13f0669138e7b28f2d02a239a217ac2f50f3d131622084628987011c1da8a4501211306032806302b1127e6dc902c8937184418082ff23e9120e33685e488b30f2425044538b5e188c860428388aa0a0a225c01f006204ba187c30f1a2d112607180aa880b10ec28090b108690f9615882b31ec50f161598d90873f1124690434d96f21104713433d8dde216a07ec0fd09050c9e2e285c1197108a61a987f482eb03e40ba41f181c6029e02a80a6830b07c428581850452170462984cd186908a60c283270936142c27f8505094614cc1a68c3d18a6310c2398513039208a45a290150e0e1ddc902422998860724332822915c6044c77b81dd067a3c1a1a6c5c103e10cd60898155204a407a114c339206d07c60c284d91985061619384ff0936142c2828185196226946288ca31352072411487750d9e2f6c82385c5189e044c65c81f1161508a690284cb191d0616193850b045217040c28625099630d20c2c6490a0a13fc2858c970b82126c0e48c3d0f4e1ebc36786d5209213848d7850b1236245c0c28c4f022607c457142298a0a13fc28583270b8230f462184cb0ec630d20f8c22903e10c9e28589f50b8228620f8c66503e233ec18c432598b62ca2191c5410ee6138a17ecc571965033e02380cf02fa266c0b442d38ce23f72168c21d22590b2e94582131a4a378c8f542c3848a169a15fc64b02aa1af43d742a59f4e0d347ac428786ae086c3dd4283873a42c213bc26f1f4d00860198021025909ce044806f05863112136c08908aa0322120cc730a32324a11ec67506aa35420fcd045092907c61e283d9093e49120f5c35705fa047c68641c38ca614040b6c61d251105961ac8d12820b17145e140ff8b7e2f1a078c6110c060caa061c21f20a502c622181bd0de100e622180d3084a13840b486cb0d8e030c350840d00120242007c0dd0f69002e1a88334800b02c473e826d1c6a3a94005800501d60aac744400b816239f4002826d1c6a3a9c0058e9308863a548428e8f000a09b407684b7073d002e0588e7d000a09b471a816d000a032c1368e3500c602c473e81b9001e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c40368019050202a4210823508d23cfa11ac44d07c227e44a9400d80e201b411c400383d21354038806d0006003411a82399d3e1624750423580f60acc444400d8f9e01b4012803f007600141878e9c800702fc0f4850909aa07dc31186490f4e1d3c3bf82390b1a16240068003000e00fc0208575056607dc32187cf00da018484f8deb21a208d418e83491aea24a42368490801b07a426a84cf03ee06bc31186490f4a1d5c03a868f20ee1da41598889001a1f2c3e68d45046a11b41b38527095908e605f87cf059e01c403680251ab23b54769830f03263c9c789803f00fa222415482b51e6e1eac7a2423383ee188c32487af0d7a02e4038806d02aa056401e82331e3a07842a4853b1e7e3d0406c844306dd08ce0fb86230c921ebc35e815502b200f405c806d0b12425c0f0853b1e8e08c606c844106dd07de2ec87cf035e02e4038806f00da160c0fb823109aa132c3f281e903c2254419b81d11d562272118c7cf0bb2160c0fb81af017201bc0358239126a046c08c810f10ce0cdc44e82330462078417a814f20050bd6038806f00da3a8a118c7cf0bb2160c0fb8239126a0464087811b10ce0cdc44e86310fa201c4037806d00d60184267895108da04fc1188f311c9e0f7c79980d912c6156417b897484631f3c2ec858303ee24d411c811b10ce0cdc44e84cf12a204fc236853b035e046408782330c621f44038806d00c208c417a8f1d0b4212bc2a487591e7e3d043a780d90886340c4b183af20090bd63e785d90b0607dc49a82390236219c19b889d046204fc23681af0232043c11986310fa201b403083df0b1a16242be869105ea2de47a342f5866e22740ac86bb05ea232a119c7d100e201bc036806b00c2054c0a681d1039a070472a8e4f03d208c411984cf128225420fbc1f70f9d160e0fb899884731f3c0fb82390f9e06bc038806f00d6009400c81d103d2133c4a8858302a204fc44e83370266391471e4583926a06bc11c81d103d2133c4a8846d0c5e02fc28481bf0b061d343ab84ad0b5b144483e4583899e40ec4a842398b5a07a426784db126a254411c889d027e1ee211cc5ad03d208e42a487cf099e136c4a8893500e201bc0128019066e04cc43387d30d7605542c18eff09523c022c1c33710ce11b4317807100d61f742008f0d075a160c248874d0b960bbc46547dd8b1229ca3e9c74f1c3508e62d681e909b6133c4a887cf00e201bc01280190fa6227419b813304711f4e038806f00da3aaa2d6c1af0a761f4c26985ac8fa71f4c3e745178b8e083205fc5d9035e02e4038806f004a00640ec851709a6132c267812f03d21f740e580bf133224d408a82399dd2205477840bf8a2e133c0f487dd035e072c26585d900c202fc11c8623226219243d387af0d9e1b54678902b0a8a1c9e22180df055606f4341d0870b9240f211cc115125902fe28b84cf03d21f740d781cb004a0064265812f094602e40ec807100de01b40358ecd1c723ba477880bf1a5a40ac2a2844d01b21c9c49c868319a244c431382388e4f188c32487a70e4e1b3c87140bf8172076428b84cf03d206bc3ee81cb004a0064265812f00de3ba40368ecd017e1f3c19b831f110102fe28b84cf0fba132c26985d90f9e01bc03683490c9a02fc496884d0c463fb494040bf817207640388517099e07a40d787dd0396009400c84cb025e37ec778806f1dd201ac71c806d1d9a17648b38d2d10c21f0c81585450c4606ec22680d9017e44c23eec5170996134c3f688050fba1f646fd911e8fbb1f3c19b87df0fc206ba28bc7cf0fba145c0fb88048a2f1f7428b87cf035e1fc46fd83370fc21f7a3f8c7dd0fe23f5c3d3874f0a2e40ec3f647dd8a2e02e40ec87dd03d2136c0d785d900e201bc03681c70ff624b449a891d1d4606bc7eb87af0d7a176449686230f96009400c812f017207643e7807100de01ac09f813b11020cdc4268dfb228a275471c8ee91de20f7c5ba47fb835e071c28b80b903b2009400c812f0fba07a426d85d900e201bc03681151d9a3ba477887fb133220562c48ef88ff704543e7911f063e167c442833710a51f763e7853b0fa70e3c1a284dc8a2f02e40ec85d90f9e06bc038806f00da01ac26c84d50fca07a419b87d3112625244cc8627027e074478b8e4d1e3a44c42c5851712711f4e26a81e90fca136405c81d90f9e01c4037806d066e1f4c44e8951204e3aaa3e9c7cf035e13540f486230fca0cdc3e987dd0ff61f861af87e08ff706bc26a81e9039621c23eec1af0c921ebc36a87df117640aa3e9c7cf066e06bc05c81d90446086c3e981cb0fba223c2e388148fa71fec3e947dd835e01bc03683670fba16bc4c948d98c26102a0fbc34503ed234610d8164914b1444346489f83a2162a2ecc1af2526176243bc2ed160921c68da9030908b0d6c68547e5899613541c747cf835e01bc03683290f9e0d8c1b388708f9f3d2444f40bf855202fa3e4c67102d91ee60aa920b0d7517662ec887106c6227a2ecc1af06be0d9c46845ad91960d8c4d5434382520d64771861306290ce631387b883ef134c26d838e835f16b4100834311de16b4037807111ea404c0d781f7112a088c8c641f7908a0d0c47785ad067201bc03881af00d6099c16f840103ee49ac8a388768b5b06bc2d64343867206bc037806d00d60ca443b82650402) (ReplayFast.packedGroup 6 0xa006c1291dc5002627f8d148007002426785d9016600343e781f700721e9c38080af0006053401490628167000c057814d001213540fb87cf027e02d40598551115d02d60fb85d90012133c01c87a70e9e000c057814d207502ce4408337109902be3e785d903ee002426780390f5e1af43d3870109aa000c057813f0166220419b884d016a045c0ad803f061502d600681af0f9e17640fb8009099e00e43d886e509aa02cc00180af027e220419b884d0f4e1c040f6816320ee1a3c37686810dce0dec3e5892d027618943d287570a7601c40358061199615f423a83df095639dc06f844308cd02ce00180af027604fc0fb86250f9e176400484cf00721e9c3a787a5017e142400682cf00e201ac030846d2076053c08c80b50c3a0d6405981ef02c61b9c05c857d07be39841c1866681730cdc3e240b583ee176400484cf00721e9c3a780af2076046c0d7883f06c621b2057c5d903ee002426780390f4e1c0426a891d015e214c08d905e8167252419b8e22807319247eb8623129100260d781e903a202e40f0800303ee190c05f8009071e00e40578fd70f5e1b5405a84a90166150a05ac07100d63ac473040b383ee07a40d781d100120e3c05f8643007202bc7eb87b10dca000c09e80b903c20034035844106f63bcc76c8f291df102be00680030f9e00a619b831f1109002601481af03d2074405c81e1001a000c2ec807100d6132c0048e611cce16244968981023621842f082ae8013128c01481af03d2074405c81e1000602fc0bc80c500e2053c08780b30dbe17e483880b50d221c740048ef51ef63ddc759885b03263dfc7a886c9036603d405740098996128c3e78071004a2de4004803f03823bc41878f5c838311041f1410f8006053c26584a3035e07a40e880b903c200340fb807100d601840128019060604cc2f7911f1de23bd40dc82b31de61f2c2208dea8167000c0a784cb094606bc0f481d10172078400687cf004a043c0598015000e07941a68ef5061e3d7a059c00d03d202e40f081af03a200a42658003029e043c3e78025016607341878ef5088220540e041cd9ebe11040e085891ec1070626584a303ee17643cb8339125902ce059800c821f1f3c03880251de20c3c7ae81e5016700fc28b90de805301c403589e2801b000c0fb8643017e06bc05c807100de01ac00681e903c207447b48e5d029e3ba47b580291ece01041ca834d094600e626e8129071d00a605c81e100de01ac72e80711ed207dc32187cf004a127463f8f6f09ba0c3c18184a31eb600fc5da8d35069a1a442d780150bf20832006c0bf0a1200340df85ad00d601bc001800d02a213540a68e3d1da6420405f8509059e02cc737400d8006003405f850909aa0b3c0378039021e07040a780291dd23db46c38ed30167151c33340298a7605e4062806f005215247d28f01031a06547ab8ebb036603d401d871d1a061a3c2108425016a02cc7d141c180de01ac72e85491cdd043e001800d017e142426a84cf0a7607dc2ec87cf059e01bc03581bb0952252448e86230c921e9c3a7810f029e046c72e8cd910a60e0c81c410f9b6214943b6909b0f360f8c2388490807314ec0bc80c500e201bc03580291f3a39ac7b4814f0a923bfc7cf818d032a06ec7aa8eb901ea00ec38e80391a061a3c7cd8421016a02ce20b80af89be05a2006c07100de01ac0068441088639ac7cf81510a923da2006c07100de01ac7368f9d02a211347b585491f49000e038806f00da000c798800d08823cca006c06f00da01ac0018e4f0f9e06bc00681cd004a07440f484d502a63b3c1878f25007e01d434c868108ce3cca006c1f7001a188c32487af0d7a01bc036806b0006393c0388f3101723c5c0aa81e1007a14ec1188f32801b01bc036806b0006393c0388f310bb202e4030877d001a08cc78b87a70f5e07842a4874f0d7a133c26a8f331e6a05544a4892d01b21104252803d021e33444b18395091900362ec806f00da01ac0018e4f00e23cc40d781f70f9e009400c81d1039a07040a981e91d9e133c26a830f026625244968f25066e3f5c312846d007e224c3d2905900ea1d5c34784ad0ed20d9c3454003835e07dc2ec8003041200340e881e9099e13544a4892d1fae189423687a50eae430c22684ac801b082405780b3001a176400181af04661ebc35e8155007a01d4347907704760d7c46142338bb207dc05c806d004a00647eb8fd51292224c26584cf0bc224b40f0813310c2046c7664209801a000c0fb87cf017201c403682090466078478e89391e32095c78a81e5046a3f5c7ea8796846b2b9c0d742338006003410485d9035e07dc26784d5129224b47eb86250f4a1d5c8618939226108260d781cd03820acc228400d800606bc0fb85d900e201b40358e55041207440f484cf09aa25244968fd70c4a11b43d28757095a1134006420983ee176405c806d00d6056472686bf03c21ec42678fd712910036036806b00e2395400181af039a07041598a0c800701c4036806b000639542c48e5a800706bc11981d103d213540e081cd0f9e07dc038806d004a054c001800d007e082476a830f1e4d08262678234801b07a426a84cf03ee02fc0bc80750d221a6485a85f90d0222b40068239046a1f3c038806d004a006476a830f02663c9c1818208847307a426781f70172)) (q (ReplayFast.packedGroup 6 0x114224fc36b00be2f341b5805f209630641b18cb486d716bc825805f06d62f14608836319590dae2d7805f0c9a0dac5eb84cb0d9619243d384ab0bf10dae2ec862100be16bc3be868b0d06127c354902d1182108426583c70f5e07442f08baf1fe61b54898851907e6293c2a182c706d6246a345c33715ea154434546a98b5e127c2e28b928bb316bc825805f170a127c2ec464d8b5e017c3268c6b235217e2326c5af00be1934354836317451aa62d7805f23521a0c14383630b8e293a345c36313c11a0e1b18ac48c9b18842d7904b00be2e145f780b50bb118be2e28c4c8bf32c2414385ef8b8e2a8a2f0d02d0f5e1b542f08363178917862f0851906c640ac4f045e186c62eba2ecc5c715aa0a1c53145a18c4244c416290dc8ab313f433344c183a240b43d786bd09821b54310902b0a8a44c428e851b01be0da43414551a05a1ebc36a81d10c4240ac2e385452262146c2e2836910c5145e1e78077080113e637f845502e311ec27f817101f213e2252c63d06560cb41238df6891b186c037820c890f265c3de4327875a4012138c327189104ae09584a482230abc205405f822218f412283f12026017c25d833280bf091413883f1004644540f7823500ee098c02f8400871b1234634413998d2167c50941118272044486e8023048a08d4138c5db07de169a09cc02306760b9445a8e5904e2014419d82450c7a483c1c68559045d0446088813902822bf209cc11102720504213c67f0b7e2bc209cc1390222109c0a087ee884f2c1c0a0c337084d0446088814108e32fe42df8bfc8283050408887710273091409c414182221dca09cd02d0f4a1d5c7ec862102710446243902d0f5e1af431082450a2e154408889fd02264a040e3815505d611c2088d02d0f5e1af43d387010c42160418e882106c60dac088853f13b104462d889ff0f06044c08886b3028205522a8d02d0f5e1af43d287571fb218842c085a10aa20d8c07f45518b62281c34281c702261a648a2815b13aa2c9228bc5510bb2145c1b18baa8a2f091481687a51fb2483c01185e10a2e149c2e68f430d1a38ac51983630a221bfc5d445e186c62e6a2ecc2450c7a40b43d287571fb2188490780230b42176428b85270b9a3d0c89f868d14660d8c28886ff176d17661b18b9e8b43091409cc73b0a32173416188b307ba3d0c09c84b08b1b0d8c5d6449186c62f0a243d20f048a008c2c6807300ee045c7a181390922207c24385ad1fae1ebc35e81588b1b1634248881f090e16b412286251fae44c43d387a5058a1c043ab826304020c1433c85f305d63d0c09c8a33095a144437f8bc100da2f2a243ccab190e284c24386250226445a248c58d241e091401185270a2e3d0c2ed8a33218a168424885ad8b7e323a248c50d0c3618f401186251fae1e943ab84910c2a08ec20591d7078e0d6c41145a19956321c5e984871fae0bbc1008ab88b1b154489745838b2611422acc03105fe47a22a8c643091613722a3c3bf006d127e2b7849e8a7f044c2b791448a4f14343098117079e34a228fc519113d145e122863d00460b0c2d2860f04760fe477144ab8e0215bc33c441188861042252c123006d126e5838c69016a2f4a248c63d08d6183c309926b06660f7409c84ae891b46a458344879fae1ebc35e8625241e091401181d122620b14131807300ee056408b847182723d0a228ccb714c1109e122863d05f20caa1c6c2f900160e3420bc0f7065d104e37a91e887e71464346438d821e0e32150c19f05410cd63b084e8844f072419a421586ae102c059847f08fa089c10a803687bf036466a43d5817a07621d7c3af07aa10942118ebe87ab3eac2158ec2875f3b147db84271f590e3e1538f86870708041b9c8f1230a2112035c35b00d50ce664f91d6861f04a448b42f788960c62055c0e501550bd610082e385be2112001c00313510b56001878e859f000c4d242cb8006121a15ac0030f250abe00186c68543000c484426d80061ed2115c003045508ee00186b48473000c1ea423580063032119c003093508c6001826c81fb000c07e420d80062cd2104c0031a4907de00189fa83df000c1f941ed80063c420f4c003059507560018c2a839b000c37e41b3800649520d7c003248d05960018b888233000c922411780063caa087c003242103260018738818b000c66f40bf8006075205cc0031fed01c600180c8806f000c01b406f80063f4a036d2050eee1894676406b81460a82030d073053d00a6001921e804f000c0929248804b000c051884505aa0b8c28781a70a3e49042098e570062413a00ccd85028d000e0018019068e00a200cc00305ca0064001806f00d60d041334019804e000c038806b004a006405c8029067620ec31386490f4e1e943d7874f1fb21d5c36a87e5109a04cc05f81e90c9a13744f186270f86000c1bb807100da01ac030848d08d6131c43685110cd6150429f83730c7229ac40540bf800619d431387e5099e2134429846d1bba04fc3ec9219095902e601380bf000602e419d87e5104902fe013806f00d61aa2013c0bf004e262a05fc07100de01ac20082630792087c48885c91061009e05f8569000601c40358027080240c445a8b3c817f000c1a08d4a817301bc0358266816b046c82e40b391b20c62057c12902ca184c771403982a2053466440299a96) (ReplayFast.packedGroup 6 0x8043b1832b0262017c321834903ba188434682750a2214fc198855121ce045491f436b936a3c2a197c38704361762195c66b103e1fa4777430f936a098a14fc2df05460a7c1078d7c840716bc1b541d78c461aa2088c38d061e04440eb8203189d088601184b084070e34187811103ae088402f84590402088c8f2866b23664642088c0230a1a24841e681110c1e0cac10441d7861e18641c682210046080c3388d5d21ba4424162845d08b6115c26781d70d62025c6a981e9093e0d641d6832e8a2b41fc258c2230399080e82582028483090428a8c7a84070c3c1c6851d00be08848f2802303d200cc37986490f4a080c2588fd9162e0d9c1b191208a3b0c3c1c6805f00461ffc87982090ffe157c301850f0d420f2432184dd0b16127c8dc85e7216217344528480861f088428e830e8517017c3b185af05151b7e2df8cbe8d93017c5b785af16e512167c59194880b132c28583c7090a47b2187c30f0b5e469a187c30f19690e362028c4f080a412c101836700be0e342a1c363163d1016825822100be10142a188a90b5e1b245b945438442101428ed04b00be1b7a202c02303d211641e48033062b101402b8542835f0f3c1df81ae844314748e88314824b18648084027824a08841088026840b19fc10291470cf22c7a240c48102de471a28ec6f5062a37b482983ad0402088c28e8c4e862b1bd454c412586b2258418d8125035d009e1ac8027035e0c5207fc0ff17850fb61de83ed08011bd6825912300be219236fc6df0b051bb63a7900515011b7e1b386c68d9321d42e388508d8f1b1c51d85bf147d1b1e2e185c716d91afe02d803685ef0bec17b46b7a35226f235ac2230d67073427d861120fd1aa6312862716b112c635484b10b822f941af8b928b1b0b7c7ef90f1043e163415144ab89560a72354cb710b8628f210cc21900dd05b60b682f322ba025a25ecb2f097a2dba345c627128d1a0e0b781428cd72bac8a38b508a3b19ac2f9851c8cd740b455c8ae08c9b170c51245f98b8619fa2eec84522a50fd62ed83f50b4d17668b0826289e73f7c8a443d9857a099a101d25d0406170453243d5824207a2165c2cb09e5050e1098225006d04ae2af85610255017e0a191b100be050c33890fd1aba4374011821303d2412c01983d90bb2088c2ee87bb2212199422e83d50a9d176602f814321ba357401181e9006619c487e83d9099e290424f83c9075a412c16284d5065f1b2c0198671221211741978def0de606fc89885d917ea2b6c2f0cc011b522e2a2ecc51d243a2a0224fd20109410f6617386b700e1044600e83d90222127a258cc4b0b922a7a088d2710c32008c803860f0c12180c088438d8b82170c101432f989e14742ec8ae1150211b408e89b70b86280a0a1c05f0046084c0f4801d071a0f34037814306570484771414380be0e344908603079a3f94250802303d20074109806f23a200cc119832f0962050c205865d0bf217ac12b832a865f017c1c689210c060f34250802303d247440198233099617e4197825b04ae17822fcc24b049e17862f38a4108010e3602f8213071a0b7c7ef821f053a39942f345dd804e245a2ecc5d90f4e40b4627438d8c86137402f802303d208cc0a1838d066e357a1c6c05f0c860e3457091a915010cc6560836315a10b362ec903e800f0b3400383310df117663a784951501168652085e28b1b336c0729258848f18f42ee82470b49147681687a7121a2a02260c4c115c50e361e4912308b20f5c87887ff0abe10142a18023047208cc26e851d0719162e80084b702dd101621a84050876115c8bb4543814a42bc92c451d89ba1ffc2af86030c12183c30c8143097e1c1c87a451ba1f60982260c5c10cfd12c607b812d00b6127a255d169053d127e01184a109f60f64104449b9026170c4e143c38786401a1c6c63f24ed077e05e81de8593405c91d405f8592135402f4139a3522b7a02fc05f059204e426786cb0c9a19c482580230bd612ac24f849b0719127e5f68ad3016a2e0a09cc64d059246c4825805f093e12442588139098227c42e489b88983071c2d041398272321a258ca610b922f8a255c33705f20d643c689610496478a24dc7bf0935127e26782c8893718843388d5d0bd61734162866b244244c2248c6711aba453421b44859442473c21d4451a2ae462a1b5c5c50b7e312a1b0d01709090c3e2e385bf153d0b261b582c91956412c2488c0e85930b2424f862306d6412c0118361183e26544c881d10c921e9c3d787010daa0da4509830f160e44c416284cb190e481464e847b17a635ac33c810b04023b8c1ff83bf079e098c2c5823f0a2205bc01b43698c921ebc36a81d120921514393913086c30dac1b083690a3e16321b4c4cb05910d86164849f06d6412c5c184cb17f20d841b4830f15a50da628c862305de40b41f987a70f4a16142c587010eae35c42584361a0962e0c31189e925061142164c36b20960b245e18cab06c6303a164c49f0c460dac825836917a6307c4ca8991093607448dd82870c9244c454e87af0b920b2416386d50a8a110c1b0903c86d3188c2558543098207441b1902d117e2e8456187a70f5e46ec48b874f0d7a1b5428e851b021612540ad854500820da46c844c186c622fc26089de8a870d8c8d48ba08957188c8258b8317da02d4228cad3050e))) (q (q (ReplayFast.packedGroup 6 0x36150800c845b0f1c54c422789aa05c4286864306b60ce439a84f902320d24030813f1e7904661ad811882e3018411683cd21e213541b281710982170c7f28a5f1362089c50f41718c8613540ee83cd1fca12841a482011eea451c0e3817087433dd47f2834886cb0184116864309aa077434b8f750692088c0f7422d845a0d941d0918c8957296c2e38bf887430d94116816903ae16fc26a918b0b86209c414836915250d960b481d706ca283c60d8989130e13541b48ca886cb08b42c1816903ae12ac03086450f621b943d786bd09aa1a5c1bd836500c204fc33d8159007a171c1d044ab940625344a78bfd06d2131a116c51f0c8601840b4822d09560d2426a81dd0a8f09d47ba451f8b7e08b2255c357043637a40a4851f095616fc09f816d0a8d147e10d83570a3e16fc6f48149027e13542a3c1dd04ea3c8a29fc5570ba20f842c8451f83ae19143d386cf02da16fc4ff894503f631e228ec5570ba63ce2116c22d00c2190c1a491b103ba1a5c7ba422d80c20d5c10d8de9029208b4912816d03ba1a5c791422d82d2086c282835703ae018432287a50eae05b434b835f045a042c28e422d8632232411691f7035e00245de451d80c219ea282cbfd09f30d7c5d844c789aa31f2260c5c314b512f603086450f4a11fc2df80498efa01245814129844604a2255c5bf17f111fe2df8c8288ef0f4c25044758f4e1c043d29035233501268a3804920ad106e2e0900a8257355c6ea812b1fb50f3e2e18a4c843b08744e5416d85be19c4282816d0bd100961ad80248533037c4cd40db8886036a0a0c0dd053104a60a0819f025107de05e81f6878b00cc37943c38abe0f0a1dcc0691bd50d4601f83c4801f06c400740db8362036a14cc1b11dbd08e66ea823883ef03040fb4169853213548e8886506a20dac2e085bf02d22cfa1b5cb3316b62d9c28f8b7686a3474443280af057e190c8a3820106b60b7c1b542bf8cfe28a42e085bf15be05a61e38ff28277190c1a4806109aa192c3d786d50cfe2ab45588ab503a24814559847b02763b8c1e6916482773dd432587af0d7a05e40858195031a0afc0ad8ec71eb204ec09e871d24de05a21a0c35f179d0b762e382dd14c90ce623b8338865f2db4195c5c7147d04368b791468093012438482ed0ad6043216eca3f06be294214cc0af0c860d24030829902623c2426e89c323620a7e2e18812853302bc321834900c213540ee8f7523a20a2e34b85bf04eb09d40e391410ee109d64f481d1140d09b60e48b2c843b07444e7417183a226fa0b2c05d0f3905060cf816482232ddc614835f17b502ce0b88419026e13e2057c141015e18ec1f8856505e649d413f40af82820b440a0811102820a1c1ab821b0996030c030875f043a142c1e380b3015e042c17982df21f6098c03982750c8908760a0821b06ae0bcc17882df21f608742ec41419b9e050413642838c2611fc23e810f062d09b64328351068243a211bd0010506131a116cc1306be2f1a10ec8d1015e37a417d83cf0a8d04360868709027e0c840f282b3046e1b9c2be855b08ea172a10cc65f0539085682b914702160804771860f083504a609480af1dc608b410c420385321c820fdccf106d104461a083510c3a086c16e889503f60a7204cc64922621e9c16286cf230e0a8a00bc0170cfa0ee2037c3cd21e10186011811100c201bc1ab8099023314340948215079e0efc10d81188133017c0888061013201bc16f82f3065e080c8f641ef879a1282037c09900c2044402f864300460b7c45a8fdf0bd6179c25e8387043a083c037834903de09b40908ee307fe24f4133426d82223f7c16f864300be026445a8387041e179c01180610bd612f410e81ef044219748f2820104da0efc001810b0c920a2c3d386c90e020c2426041ef9f16197432a81ef202e0a7c73284aa853f186c26583c70c8248ec00140a185520e8204cc0610222474402f82df0132132c28583c720963f7c3af8ff30142086c059810b061e01cc32482758f5e1af43b182750b7e055c0ad81c72449028604c811105be0184011850b078e10ec050805f09961d7c7ef904b23a2190c1b58201041e1d8c00185bf0216451433f409982220b7c030861b1fbe179c14f809904360bcc18781fb11a2331a04cc1111fbe0b7c2f3829f0bb617ac32e865524ea22d48d8806100be190c011836b043a083c1a4832b013201c2195c0230996186c66381ef03ba099c0a585970b3a48ec72141ef825a00dc1df800280c30444195806103de088692082df1bce080e2f391b908c907be030832b0222028c1ad82df053e179a030c111116a07bc030832b013a088414586c910ea16bc36f41ef82220184195802323620274179927521f609fc018904107e207ba030c11106560d6c02f864305be12f410180bb0132018415144bd85be030c10f88b5070d080e088832b05be0d6c02f8643116a12f41c382010516080c58485af160d12f608882df0bce008c93a85db00e1080e02f8203097a1b6c3d886490c4e188c5b544bd8cf245e458d43879e160e1c14e44b18b7e12f2168d1b1208102761ad809d05a10cae088838d06550cbe16f8357065e0bca1c6c0c30b761632195c11105be179c8ab865f06560bcc10d82f71cc90cae088904b22ae197c098805f0c860d2408882df0bce17348d881dd06d6) (ReplayFast.packedGroup 6 0x73454082cd022a26ca094c2230256170c2e08a76823300dc05a8099044612841d6806d0c4e046403086450f4e170c3a78a591a5e26c208cc06d044604ac2e19266816b190c1a48061006e02d400684cb02620a7c78440b58132190c10f80c3027500de04c81191faa1e9c3a7803706b2088c7f284fb075a18449038318806f02d47ea87af0daa190c04c8159042609f403083491f4e170c2db85b906ce3efc7dc8089224a115c858915f07ae08d401b90dd02de14446878a96816b02643218159016a088c27d86111b1e05a205ac1190132190c0ac86270b86290c05a8a1e8233046400684cb06ce15fa08cc099038a088c09484fb11ba04620e2c643001a02640ac821304fa01841a48fa7038a49a411c927103aa10742dc8fb8838b2dec1378a5882b3087c061815902773f7c10a40998132075a09cc3311601026609c821b0b7e07147ef820505be04ec11081c70c4e045404c422186ce284a09dc8450b820d9c62441398b7e07147ea87a70e020814245813913ee407c09d41398b7e0714102806105be04e4422820106ce3f0458341398b8204e20e2c2050c4e003425180610b7e23b432287ad0f4a1ebc3538fd90d7a08840578c190aae147411389e9022a307c8d685cf0b1e06f42c8831f089a05540ab81c50771089e10d82df0bb9088603086270c8a1e9c380920915a5085616f8386840b012488685bf06ce31a20f5c5c11721075e2c185bf06be0f3a09dc35f15850126265800d801a0124102813b169e2d6c2cf89d303ae088c44d86b283af081409d804916b600345a7859f13a62db42e28b410656086c171413b809207ac0eb8a89027608140e685c9186507ae102813b0446012400681eb0d120eb425041d7809214140068049040a02bc03081d70c8a04ec0f587a70e9e0c9c87841eb97e20d7c5d2413b809207ac6428061040a02bc0eb86450f4a1d5c00687a703d629fc09f90c308da12b422685110e9e37743d786bd02764622102c049001a19fc10291a9169d0816024867f001a018431386450f4e1c048bc8201040a190c1a484dd0942414c33890bd23f243f41244205809200340f5832f0cfe018431386450f4e1c0416e920918c907ae321800d03d507ee2df8b4c82b3378435941198c2205a2024c00d0232056416880490d8e073611184588093046402485c116750126030800d02320564057804905a2075c32287a70e9e073436341eba3621372024c04900c2056405781d70c8a1ec43728119001a07ac4e681c706f60b14441887f21ba0da45a541eb83d608848ce41eb8b822ce20cfc2bb04910566030864b0f4e0464006815915622d1c08d857b20862c520acc00d0092046432184dd02b2167c35b862502b211b48d8867100c2192c3d886e50f4a1d5c3d3874f0a121b1c2f582c506f606fc83e85111c4212b41ee814d0972127a0acd1b1233904660ac8119033e01b411184590b861704536419f823201242df82be82b3190c08c80491faa1e9c380800d09ba46c40ac92090c9905661af8b9a82333f540ac81190f4e1d3c0cf81cd864e3f920cfc627027e3f543d2875702b211b42568511218611343d786bd001a0184321813b09ba167c33884508277190c26e867102750566321800d023213748d88a7f04461164540413b8a7604fc6f781bf0cf605640a5803d1e8e3cbc1b741198c860d24030813a8093476c03086450f4e1d3c0068049164e2ca408c80af1c362ab208cc06100922ca40068b2708da2cc482a82eb23b619143d3874f1bba272c43d81190b7e14545974169a0fe073208cc04923b600345938aad016a2c3a024d1db00c219143d3800d023246c4024816904463f9422c83ad0dda17045ef4169823246c42c1404980c2190c1a48169042604ec02441698c860d2403084ab027704fc0a58f3c82330034820406d871a37840f5822a8093296c5be827d04ed0036006816903ae01241e684d50232226444d889716662d6c5b381d100da2d841b4800907aa274a08cc049079a43c4321806109aa003408c813b03ba0e840b8c1c7043904ee0b481d700c219143d3800d00920f3487887010a1a04a409d90350b8628f48948a2e8233170c5184049801a01245b682dd23620daa024c049001a05a40eb80610c8a1e9c36781190b7e13544e8888d03f62d9208cc171001a067c08c86c682e30124006816903ae018432287b10dca1ebc35e87ad0d4e1e9c38081710b7e2adc4e8889116ae2dac0e3811313aa14fc1bd815b06160554155803f027a22220b8c00d02d2075c03086450f4e1c043d285bf0a1a075c55b8b6b1ace05c481a83c7236d05c663a8b1a80931dbc006c171001a0f3409490f1042a08e4570400d82e205a403084d5009200348c681d706b61cd408c8205078e458a102c50d0c8a16fc56983651831003602484d502e205a40eb80610c8a1e9c3808c1b044e2994116800d0409089e47c92250a1a0184321835b02320ce41a48f3c809305c40b481d700c219141138049068212f411685570a1a0a821a0c22d00190afe1af8bac8093089c26a81710a1a05a40eb864306b60ce439a811906920d0423a80610c8a16fc3d280490aae0afc8cd83f91e7a129c7d944758682143403086450f4a16fc15f804906cb155c23a434186820f1c2df8c2e86830184322850d08fe155c150c475057d089e11382dd0681)) (q (ReplayFast.packedGroup 6 0x9e0e6802680ef093c1944027815e009c8c180af004e0a1c03b40fd924a32ea057c33702e1029676b8e468133001471b814f1d3501de61d802980520a1c0954035887601540528433017a44aa014c029039a00a47f28029044604ac19b8d5b00ba0be44b08035025e03dc682832c806b00a4111812b066e356c02e812309f6089c1044029815e04ac0d78a9904360854267812b042a18fc54c82f9035e412c30e8035122e0d6408f89610a1e495c01483bd07d6203c90186551c1500d610a8a990256017c0d7863f05f21874242803500ee084407e40778c3a026201ac01f079601dc200827b006903f6443863f05f21874052843b077a043c22580fd025e07fc07b8236821f187481b8d5b0cb20d840874215953204ac0d7821504372bd42024215953241043388d5d092244247188457012d026632b8665013240da01ac3eb0069084604480b7110d07fe20a85670dd506be82583370019067e12e85ea82e3412c0138345044105a615087911085052613e814903a2282a0a4c27d13d904861e38970823305c40b48e4a804f009c1ab83590cca197c08c8121033e05242f58d4d05ce4534443419f844613ec30883168293009c1ac819f0242412c0d781ff0422136c26981dd02920ffc7214211a096009c1ab816e835f067c1ff811909b2009c09084cb0c82412c1ac84d5033e0efc32c861d043a06bc14183170c2a08442b3419f804e412c1ab8fe510c904860138359033e0c4408c8121093a067e01383110942412c1ab88648233009c32f811920960d5c6e7816e8243112c1ff819e806b159c2594027a096009c30e800d006a0b4c3009033109100d601a822304362a6201ac121004e1874189860d1aa5009e090904b006a009c92b850f053900d601a821b045500d615f803522e6085215fc3c11fc90856825816e83ab08545504035a09604840ea82bf006a143c92b8027073610ca01ac121006a009c14ec2f1044d00d60ea845b006a267c14e90330c6a177c1fe83d8853b00d473282f305390afe04483a3004d07560ea8121045a47cc300903283ab075443e90330c0e225454c42a3807e0f7a150cbcb182e0d7c5b441d5a096075409082a1004e0a7444a86130c220eac1ff928c854300344c7429da09609de0068c3a83ab07540908089004e00d473282f284df09bc21441d5824207544b08223153107560ea90a702420224013839d2096100403c804d21aa140c8ec41d58c0e04840448027073a0d0c0ea827684df0c941b68c5b16f90756303812108ae120422f41c583aa0712136cfcd0539090638c923f06c60d9c589419f84d2067c1324227921e372210bc83504de233a0b7c00d10b1048613684db23620482095d04b0019048613682410242088c120826d209618740068671154a46242c18227038e05ba090d04b0c3a0c6c18981210256183402a807705a61004006914f042d0a7e1fb91a3214509b6825826d0436088c432427d8392071c60a426d84820c4c17b8121025601dc134826505760924136860704ef40cc26e426d87e21002120c4d9045b412c110421d9b2e0872115c2df0a360bca113c6530ab108860068848842f0ebc10b421d9af603040ee853512ae362c45e88b911a9085e5cb8b4306be2fa210ac5c31979081688184f483af39d47ba81511e7907561208ca10a26322a0e2c2411959061e62b82fd0c52144c64841718f0e054c538416f9422326c5e8901d18cd05b6329915a82d33ca472d416595162aa20accd9111120334762413b8276161c2c48fb482773e3c2c28f9882571e7418d41298176076a090c1650635046631a8345081104467ed8dd507a6142c931843b00ae000c10b80a5017a42c480740c38c4618945fd40b581861632036c3d30011012632984fd0f9100de09381210411003600680371666150c5bb4037806e012403680b5001a106a05ac6711bae10dc86e8d5d21fa0b9c22b807080db46c4024c00d009201b420d81cd00922192036c00d006e0774030864306923dd410e817104d90126030864b001a00dc02480b500da0a043d787b10daa1b942df828b111a22445b285410a8a06f4208837a816b01b488940499fbe003401b80610c86192c3d3870100920d240ee8215018616fc2a340498402087c2df89d1239a2ada01bc00d009200dc05a822309f6184440c8168816b003401b86c6809300dc00680490b8628d48d48a1a806f00343218159096100be1ca834c801b00dc006836702210036006802f00c2189c01b86450f4e1d3c53280b513d604645f88115092a0eb42e38fe518350466017803714ca00342c1822309420f4c92e40b5801a00dc01788f90d6a160a006c02f00c2189c01b86450f4e1c04006867f016a132c1af9209174902d633f901f02162994904917b17e2306c23c925c805f00dc017835f06ce2f6a04cc2c9025d00be16f80610c4e00dc32287a70e9e1c04006809913d636ec33f80af05e601b460d80b517e217140178be7181214bc23285e6816b3f7c16f803700c2189c32287a70e0202644f58dbb0cfe086c151808b0d9e05b460986970d0e14440c3815d0dfe30240b08b86813300dc0068099015e19fc26591a917e1026601b864302b2306c16f8fdf1842026410d884522b10266321867f042a0bb41008452806f189c01b80b50132088c25083ad00da046409485c30b82) (ReplayFast.packedGroup 6 0x3e5403c8f8f06023adc04e8f6501ce06ee097830f1f2104be0738e6900763e4c2218d0301b73e4c05e8421085645d47c6409d80f601a47c9812f01b63e4c221805d1cd203a47c482a71f0e06ec3a28743213605ac85a809d1f220e64212885b073e10342548f5309be4184796409d9f26027406886691f050276210842b12d60e747c6405d9f26110c065805d0e8a10b4230405d80e606fc7c980b71b7e370484d84e302a60b4c77e80f72522128c31f84b50e5a07047c6839300ba1274157809c81b73e6414c8f8901d239a40758f6500d23e4c15690ad0e8a1d0418987690baa036c271815309460b72189d09b07ce1d242518f2d02a60b72156cf6500f604bc7c9429980f601a47c980cb055a0a64058874086030394070826683e7128c51940799f263e54221807906023e441d181f31d6e03840728e691f120ab40dd8f990e8a25ac349842f062507ce7ca8f93088607cc3528681037507ce7ca807906023e441d180b7063639a407480e71f123d9415682a71f323e1c4b584212002034484485011f063bf477681f30d7d0c6e7c9844303761d1418cc6930e390c5e039831686033e4c22183010e8642d41558f8901ca03ac0748eb71eca10948448efd062f138c25f92908627041c7c643019f26032c23084251d6e039458e8f8880f33e4c7ca844300f23adc07080e3037639a40318f930886032c3a0875b09c6436c7a941bb9f26032c23340799f263e5422180cb00f601e4796806503761bc418040799f263e5422180cb017a02ec05b80791eca039c4ad8e691f1200ec6bf8074861f39a401d8f9308863dca03cc07b1f263e54221830f00f2003a188c281051a0a147c18cf31f0d0c3e7c980cb06031d0423082fd88560bde1fc8f8c80f3018c03c8e6885e33bf41788f9085e73e4c05e8421084a45d47c842f182f205f47a980f9211d0bae271815309760b769488efc85af422477e42d39eca39a4271815303423bf2135cd3d1a76199a0d3c1a704d633da168c21f022107565ea8cc103aa0d8c61141d58ce6455c0ea427d822636ec0e4827c858704ac3cf429f804e19fa134c4ef12f904263078611021108ee24e8c7e8457007c6a4420d8c86017c825834884073ee42128ec683bf074481441438e9e1c04101413782262072087d125083a4494087896b0bcd043e1728143021e0834853912501121a0c0a1810f026e30dc892820d0832077c12c82571c85050e27d8ae5224a10646a691730ac2043c278820d214e044405e84a107a2494466d8e571875043e087814309f5043e892860f23e2043c14f41438286083e892896a8287449404485e30832197422a84f50912050a106c0890ce217ac2f1812788ae08d204ec22b18fd00b6030812b0c7a09a40958245047649ac2d2845b005a0b0c04e8ee3024e483c30d90c50419027611d812b0ad2182c23e820f013a1232107c12b0c16091411d926b0a1a186c16887ab041e0ff4131420f8ad2083c54c42c3805a09a424b82c285a315a41ad8a98858715a430d812b04760914935809d073608341fd827a805b09a40138569005908ee0138569047600b601687a1153108ee307850d0476102c2b1812b0ad20b441ed84cb07f20b0c2e685bf0b8a310461983f318a10b462b4809d813a2a62134c12b0a1a09a430783c7087208ec7714269878e186c12282690c16184c23d82d123d909a6122926b04d20ff413d42698a1a10e430d82690c290b46704872e859f168420042cda3aa0d2a117c1f3004e08ba164c51908da1f0439d404d81be421c81e82810842013208bcef51cc6053c78f4021804204b408b8416837306e444440b588b202d215fc47701690ad685f830a85430c747d38f0917ba3d6214ec45d083d0a1e018801d045d0a0e7c7844d1f2905961448164842f085c4d14037879a00dc803427f881e2612136c63f04d9058608e8d4102c109f6381818a84db0c0493c4269a41e149a127d23d23c508165198204847f121c39d423789fe11ec102422b85f225bc6ad422380b608ba110c03105fe08fc8f4409f8a1e027c87b421da1f21c7210dc6731fc1085607b91fe82c305842724209827e32020ffc027022208241088adf042a0844088820900be27c40ff8b90842b0844088820913e22b7c3458b3e8423084410481110b8209c41b18bce8423009c088904b04122b4c4f481130d162cbc02f8dcd1705029e0538e56841308242e287808413171482585bf17ce0d8c5ca4203823a0c2c2b9902e83ff044c6e6408d811a101c76541fd860212920e6c0271e1505de16b8a74825f037434e40cf8356033a091c085011213da088d053016b02d4088835b0256047e16f84f3061e07f40e682c121b104460f784a1023e0f441d680b500c213ec85e86110c06048c30c83c50a0605dc0884123951a192a08fc0b50a1207fc09790dd0ce20d6c16285e32212117483e84cf037e1b2c8989260814f015405340b583de02d4013806115022b84091811f0b8627ca01bc60f006e3b8a0ffc12b05ca0cec8288268839b43ec07884fa835f48d48f14171804e2b82097c6191aa6182427d4123823a17b488e8644823f45f44dd40b3804202ca053c26d014e02ec13f411184120b3a087c65d075102be5cb8407177d015e02b820280db184415a4029821601b40884027804e460c0b8402782e20a1c013802910b1)))) (q (q (q (ReplayFast.packedGroup 6 0x1a943eb8f890d02257a00bc0451e5a053477e80211cd2013c1ff8f8d1f260ff47c78395004e037402e8f5301ea01f422081ad00ca005c04a804b804239a41ff8f8d1f260ff47c7839501ba3e5c22082591f0642a4395874508c5005e7cb8001084202a4140804b04b235b400b8f831f0e0ec41d981e70415012e7c48261009a0a5c1c7401784b235b47c18f87009615c40f38016812b01f47c480798556013202ec0f9025a04cc0bc819309163adc02dc42b0985011602280211cd23e4c51984a321b60ffc69c8f8f1f1a3e54396909b0e8a42b2022c0211cd23d4c0228efd02f603cc1ff8f8d07fa3e4c7cb8f8f01ba0e5402d8f8f00d21104000878900be017416a89c91f0d01767c78f99027616cc4a5405b80b60ff47c780691f26110406e803107fe3e347a98efd01e605ec0d58f950a7a018c75b807d1fd627247c48f8705720a5413c405b87fe3e348858f9507fa3e4c7c7814701ba128c396909b0e8a1cca022c0211cd203dc0138a2b0996051a010c1bf00e6054c2718efd01ee0b6c010402f804e04c2010c073037e03b41418f8f02a63bf427180f701aa051c251802704763e3402086ef0f35006603d82791cca0a047cc808f056e4292007c6990e39000605b80790c0e016c7b280011d6e0384734800f02f2054c1698efd05f20154010400f80023adc0728f8900323e5402d8f651f2614f4221800f1d5a1b72007c0011d6e03947c480191f2a016c7b28f9306f20502000c0191f2a016c7b28f930a7a110c065807b038211843a187410e8e42d4328802f0282024400080450076003c7c18e6904b23e241638094805f017477e805b1eca00bc0bc817d01b501767c980191f2a016c7b2853d0886032c021818100c63e3417990eb0121016e03c80bd017603140758eb71f1205ac02d869f017602f40628eb701ce39a401d802f1f26032c5cc89c701263e347c8842102cd016e02d8efd017602f40628eb701ce39a400c8f9500f2426c0a78f2d0202051c09784a31f1e027442d809a80b700bc00c8f950e1a3d4c0db80bb017a031475b807b01ce39a401d80eb1f123e4c00c8f9508860aac0ac402f89be00bc02e8f53014e3adc0be817f1eca3bf407380eb015a016c12f40ad80f2137c017805d1ea6029c75b817f1dfa03ec00c86ff0371029e00c80790c26137c02e84f50a02199437f8f53005e05e40718f6502f63bf407d80ad0ff20c3417d80a680bb00bc0bc8bbb00f100be00c8079005e3adc02e8f6501ce39a4064809d1f1e03a40978f2d02ea29e40af8f5282eb0c64362415f81ce39a403c8bbb031a053c77e412f82020b6a074c019037a3e52064c05d1eca039c0178eb7003206ec7ca409b825e3e42031c42b21d61e5202ec0191f2a3e4c29e81bf005e3adc03c806302820de47c480e91cd2138c0808147097e01747c7406380323e547c98e510db900be7c980191f2a110c06580e101ca038c7348f891eca018c29e81b1005e0de415581410db21da43ad852503e63d4a017c0e301c2138a00cc177013605d47b2807901c23adc10e80e91f12026c03c802f02ea3d9430886071b7e37040af837913ca00640d78f2d027e272a04dc1f51f1a05d47b28f9301923d4c0bb80e901c23e2475b80470856026c0af83790556235c39e844103c70ff47c740c982ee05e40fa8f8d02ea3d947c980cb01d203847c48eb70f2a032435186fb06f2078a0fac1f507fe39a210ec17d17763d4a0fac07302ef05d401780790c22181c6df8dc10032138a0bac02f017a35da0b5c281051a0a147c18f8703ea09e2064c0790c0e184c05d8dbf05020a140bb402f805e032425b8f8e819303247c680e11d6e011c7c9842b09461cb4398816b216a05d2017c4a301923e347c98e69096e3e3c020802e81933e4c064844107f23e3a0bbc1771f0d06e60bc80270269032605b80bd01760a647b280c91f120aac10e8eb701ce39a401d807b019612ec0dc8f2c853301e425d8f2d029a3bf401380fb0475087607080e31cd208747b241c1885a3e4a0bac0e11d6e039c7b290891dfa032c04882a702f205f426f80db82ea3d4a03cc0791f26032c06d8f8f05323adc0e080e71eca0ab47c6842b008e13143a28743213605ac85a872d054e128c26f9214855b0ffc0e0c2991d6e3e4c06d8f8f088239a40e0842100f20a6475b8f93084a3e44215875d1f190a9e06590890122111c178429980f2038407180ec843b12ec0a88f2c81db3d941758e6881b7036c1808eb681b701e41fc8f8d096e3e4c065842b01b63e2407580e91cd208743a98f9901da28843f98f9081db3e347c9842b011601e40658dbf1b82166c0768f91087e118429d91fc843b3d943a190b5062e0b5a076c4ed074e3fc48ef40db80f20fe47c68f930856022c6e08dbf017a12dc16283fd1cd203b40e085490a620fa42228f911f322884276859a80f33e4c05e80bb1f2a110c03c853d1eca039c0628e691d6e036c0e0cf93019625dc38e40db80f202747c780bb017a3e4c7ca853d1eca031417e8eb6813b02ec05e8f931f2a14f47b280c51d6e02747c880db017602f47c9853d1eca031475b80eb1f120c4405d80bd1f2614f47b280c51d6e039c734821d0e3502767c9853d1eca03ac7c480bb017a031475b80e71cd2110c1cc8425013a271c34f869b21361ba442d85130819027605d831080f3) (ReplayFast.packedGroup 6 0xb6016808501fd022602f8fff1795021626c8bc900be009c56091d103de2f141008623056900b60138ac1117a00b45e180370fe900b626c8bc9004e2b0402f85c71496042c32581130f4e1ec44ee877f0dca00b45e285530b8a01e41c18b8e80f315d42e283ad1fe62e3a035ca4b0b862f1a034c027021a2b02033c4d909a600645828baa808719b41e49123008501960a58f3a80c7460c5e4405d97662ffc1b18c9080b7034c031405980c20752029d04b183901468e491f68077044c505400f88420842002d0dd001e414c2ae8ded07f20014302824b0b510016028800509fa4374338854f0a5a49ec11a400f800a13f402886710a9e14b4884400580b619c402884cf09b637bc86e84d51aba014c2b48027042646c4098804f01560174002800f00f643b412b825d04a2157c2ae8ae5016a290402c81e901de0194066803b12f6240c3478f0d1e1e3bec8488f0280cb392471d81651c7d003e7838f051e123bbc8568061001d0176013849a80b719c46ae90dd08ba0af42ef90530aba092c8b6805b018214e202dd2150171014e33883c92246133c021845880a319c42f580510a96095c12c86af1a3e0a6c02983c91fe1014e33885e3041e0144112821300b6152c2a482cb0a9619c42f5805104ae09643578d1f052613cc172802706ba016c02e80510a9619c42f5825704b21abc68f829b04960a4c16285e321fa152426d81bf0c3215a40bc8197032202fc22d85db01e2133c11984130c3e014c02f91310541014e4d7800100ce014c0ea85b50b121e0c1588fb11d823ebc06980b080bb19c42f58051052613cc17284db04ed016e33885eb0a9615240288dd70246095c0118089010602147de8fbb1f723d6410184e1120d016601188351012268c48a808d12d1014e1528fb9015e2f62028c4db21ba128482982df079202d461d404f859a09e2026c5111055012e6ef8e1a808f49f4168404580aa03e40c9812c808717ac12c900724060e94167403d8c1e15dc2054033a35231a2017c50f06b6028c0d3806a803b0fe42f24019973e00645f5836318c50066339801922ae29f200cc5c318c1005e3c2871c802302ec15e8d1a801f1d1437b85b4801703643d940019f26002c00880171eca00042a581da8017006429d8011001e3e3c220800b002e3d940008dbf1b8200bc73480d900663f9c22491a51dfa108400e8059029e11847c68f2d0e8a0e540a3909b09460f8a019cdc11b7e000400b8f65002236b2017cdad2141006600880171eca00040ed4011801e3e3c220800b002e3d940008195031e067477e8f53003239a40a7803d1e5a00440f0802f036e3e5488584bb02060814299402f9cd201f46df8dc106fe3e241558d908023002c00b8f650336067400840198016005c7b2819b033a36fc6e0877b0002005c7b281e10016005c7b2819d001e36fc6e0837f1eca3e3c22080691f12063c7a9807d036a01e2007c3fd0016005c7b2800f1dfa07c47f3819507f200046df8dc1003210c46d6401983e21c94219400f9cd20fe47c680d9029e3cb425f8147146600cc7a9800f0f6e28845208f951f223e6427084230a9a485c3a9400f9cd2053c79684bf0296051c00083ef03f9002e0078f8d008e002c79680171eca00046df8dc107fe39a40a78efd003207645b185788033003c7c6800b1e5a0ffc734814f1dfa127400c823d005d006602380171eca0e140058f2d1b7e00040078f8d07fe39a40a78efd1b8206640ed40119b7e37043bd400b801e3e341ff8e690032005c7b2800b1d6e011c0a3802b008a052c0008f9700be00447c8804d0276169c12781d4802310940084019801e0bda005c4bf1d6e005c7b2800b008e0514015804501a63e3c03481a11dfa010c64f8f5302fe05140778031036a27247c382b90031002e75b800f1f1a011c025800b02f23bf4021826d0946165417f812f1f2e008c0008f8f19ae3e440d980531cd234d409d804d857a115c3d1400b9dfa005c7b280011c0e076426884c900161e7c02f8f968097003c7c6802701ee08ea023c00f1f1a0ffc133401180762de434890b501a6024468181790a76076a007ceb70856011c1d680110096003c02680891f2210d41cb83b5004e122c015801b109604cc08d8efc809b39a421580d3002e3d940228977020d003e0088e691d6e19f4007404b802239a47c48eb7063210ac34f87450e36034439b8281050a3e0c7cc86b91f0d004675b842b008e004400d801d00a23e0c7cb857100963e2406886e30d3e00543e3404b83c610ac02380171eca0f741ca8243076e04ec39481ed20e23e5439684a90946051c79640119f2e004475b82591f0610ac025872b21520e540f1404b8856011c069869f0522024a022c44508863e640f68f94804310f411a4011804e3adc21583ad01a6005c7b280011f1209840088f530042118c3a190b50f2a05e40ed81d90cea17aa010c0171eca0004220843f08863e3c7c88f95074609a4392843a802310ac06980171eca0004010895f0e6e11a42318f911f3214ec2218f95046204a4160817900223e1a010c42b008e034c3a287430e5642d43ca809302f205fc14082851dfa3e1c098822f091615a41dd4017804239a40228f2d029a3bf41fe83ff009e3e3c7c68f93072a110401380dd00ba3d4c07a80171d6e05f421580630f2a016c067804b0a7a)) (q (ReplayFast.packedGroup 6 0x191c3d387010cf22ef4058c5c11719020610f808480ff009c57d807f194a13642698bc118be36a463b407f80fe020454885c3194502060308081193a02c462f80b324fa459c50240b381020b4464e40b181023274265874b016204441008933178102c6265874b24fa28149418bc08123046c88d40818b7e328a03fc02715f501f68ff813080f71e7c02f82c280cf042c0174051816604c2024c0490b7e01443d3806680a3009c388807a8093014402480d1134d0126024806100fa1e2c3d4864a80fb01240288377001a02443be80b100fa01240288377001a1574829824700920184040807f20e6043c7d440b1809201441bb800d01221df4891899500a20d8c45f409180920144040807f0c4616f404889950f4e170c2e080050d9e20dc48c898324fa33c44064051a096014203ec5c1121501ee33f90d3118d014603380510f4d019e02480610c9501463888027019901260248051004e211c05d806700f61b441748dbb230621e203dc04900a2009c423807b0176044c03e81888093012405880bd004e204205ec0b1009202ec033807d00f6071c08981830da20ba46dd9183102d02c605e80270176019c06481c7018a018c058866d0d5a1c8c7e840c58176071c05e806700fa01ec08981830da21ab417487231b760c2c062828f212503168c1888a817b02f405d806700fa01ec0e381130b8e060c36882e91b76460c0028890817b009c05d806709a2031426b884e81770324067404980920324028807d010201ec05d896d101a2404065893b08de02f2065c067017603244068051120201244b6807d010201ec266895508e602f60e38334817702f405d80510195033642390d3114d02ee05d80670092033406d800501a5036e03e808112ca33a427589310992253a069c07d010216fc4ae8ce909ae24aa066c067019201f403d87670dae001406685bf0312135c01389f6819b014406640d186c6231a05ec0c9017a033e05d880c817b0144024806700fa020403d80bd12da24040e5833508de11cc49d84cd12a902f6024802700a2033c67880bd0d99033e024805100fa020442388e509ce1d9c36b80788093012446980c9009220340248067019e034426b898281a3012403e807b1276034c38b86ad1a220342069c04901a5033e02480cf19e21b3486380d3a1a60346013886e819f0144480404980a20124066c8c706c623da024c06700a2012433680cd114e211c1b68c47019d03361b188410b82070c45540498092434c06685bf117d033602490d300a2229c05d808100fe00140168cf10da6170435588ab0b7a448c3be40498176019c03e808100f601fc38a87170d561ab42df85bd0efa01240688d11019a036a024c0511e3623b4678804912e503460648051108e02c442f800500c50336033805100fa01ec68880cd11da24ac67884d712e5033603e807f20a6080481040bb819201443f183630fcd019e064880700a223f405d897f19e21b3486380671199032606688cd00a2033447e802710d20324419807d00fe434c06990210e22042c100871f06e6244c2e089a081930324066c051019a460c06888a706da21e2068c0cd23060d8c1b38872819b460c06640cf90f20d8c43940cd9202234c1af88a0819723a41b1802c817b02f4472896d06c622da05ed0c7203601f4040807f09ce13a41a788d280a3014426d80bc818b031436882e90ea2032c08e90e08197377442a40c580fa01ec46240bd80a202ee05d80051319019e86980ca80a3019c062805112ce01f4040802710d226b427387670dc202f2028c02701a2014406680dd09b2134c06740dd8ece1b8486980db89b222c2066c4d9109d0146066808109a63ff442a80511079034642b80d1127e1334491811b116e034e38990d281a3215c06884d9124503466d488b6819f01f40408ce91f9e247a033c0c512fe2564269894308e601f4040802709d2019c3b386e121a600b2066c11b1a89031606280cd004e01f403d80cf00ce00b43fb90d30e2e1ab468884d90031033e45a80cf0faa170c40040cf9ffa01ec06785c30cfe09f444c40cf9ffa01ec408827d102d03361aa866f0c2e14aa062c653018a201c28189a10b7e04944c640c5818a032e0138868818b031441980c98b862682062c0c5045224da062c07d00f6344436690c7017b434c46640bb8b7e268205bc027159902d60138abc816333c43ed409d813a018a052c0a5022d01de12d8076815f34c46998666815b16fc64440ab804e2bca053ca15023a31aa04ecd6b0059026e04d80d901a638da04dce63019a3aca04ac66d22ad024e01383488123017c323408d80be192a044c6c10be900763368ded003a376a042d053016901e608991c480d70cec1c44069a4b6120c73284f280c704e433980628087134c021845880cf19b4031d1570bf2289a016c0ff005a009c560923100c6019c5e4406380c602d410f806a80c700b40348b18805b01ac01688b5170100b6031802d0032009c560805f011a2f0c2e3808914961e9c3bf8701010a050c10089dd060a17c403c408d8122448c046409180d6017c5e286230c8e1e9c380877f005a00640138ac1010a08041858305023a17c44ee8079178649f4046cb8f0b822f1a042c027158200b400c808508b22f0c046814313b902363a78701004a3fcc08583ad205d02165c781110209) (ReplayFast.packedGroup 6 0x4400f813100f6349c6958d23199200fc06a815100ea00ac34784dd20ee42ec18e87890a9d007e005800104ba006c330865b0c2e186c30e8179003e334c0108a33199a00e407c819309ba08ec6628ff10a7633942008cef0a9e016c702843f19d50086000825d04a2007c66c800b0022006c33085fb0bee198c32d86170c36187477081a52266039426e854f0042169414e82bd00e1008630b861d0f6e339c2c4820d03a9007e005800104ae094400d801f1b06361c01880211a86015c06c8d9480af0794592868f20ee058a018c6610cc6348c0d1814f1466350a00fc00b00361984331815102a6007c0d18a331a39007e005800102a203540bc825704a2006c30b861b0c3a00846a384dd007e2c9429d86910d2a42d4328803101f2064c0998d01003e023c140881b23aa353a018c0d502f217dc2ff86171a7e06ac0e983770666024a010c6610cc6186c30e8a330429004600d86610cc6196c30d861d1b3633d401881531ac609ac51980f700f9000630b8dff0016006c008802104a6000402c81d500ae08d202cc0611bfd0046005801b004200442fd85f704a648346b240219b1a1984331865b19c201640a99291015d002e2fd85f7004208d4005858107de37cc2d485a30496094c22b8da719c237e41518df4801703ac01086171bfe018411a843d03aa015c000824b04a6369c67082e503c237e429d800b1769015e2c485871be6116c7014021870215e41288d090bf617dc01080110b520fbc05f40218c2e015c0ea82510a76097412b8069013602640108cd90b12161c05482348133367c2c485871b5602646db402181b22ed434c86810041026e6e585890b0e38447148099857a116c2ef40218042119a034c09919ea00fc11a843d1c4a03641b7405784a2185c1c08093063a017c6e88e250566015a02cc0591aa900c60a8825d19e9006e17286190c2e006c16f816e802317ec2fb80c7002100ae30b861b0c3a358c03d8d1c803700c433086630cb6186c30e824507ea08d400d802b00463d2c90d813504d5016667081511b19015e6ff809904ba41ec67a9077007e1a3c5bc40318c32187416f8031010e020c01188a31b6a379468c82891fde20bc41c882d0b9e38ca018c031046a07dc05c85fc8063015c018861704ba12fc6ff8df30002162402c40578062185c034805703aa026c0528dd119ea00fc67a8235087a07dc71682b3037a032c71240a58062185c034805703aa026c0528cd9007e02b411a80b988b62712056c4a31b861fac6e580d9067a049c6e340a58062185c034805703aa026c2c48587014a08d40fb80a9007e12fc70a82b3037a032470840a999ce116c67c40a58c2e01a40ea803105ca015c04d820104ca1de42fb85ff0665026e16f80990136095c6cf85890b0e36ac6db845b0469026e33086190cc6196c30d861d04ca338400082870b12345c6f98803015d01a60348061013336d412b8dfe80d30b94018820104ca1de402f8dd1063a33d471280d9164a1a3c83b90ba80af0b7c30c86170c3a008c451886b1b6900c6128825305761984331865b0c36187467080570492007c0188133015e05143fe405784a2094c30b8ce10496369c01f8dff05ce128c02f81d500ae12fc6f985851c0609cc6fc8df501b20cf202bc5ff1abd01462df829e809f0aac06f80bc8087454c60d403b805a282c00e92871929007601d8062802b0054336800509a603048fe80b8802b134c06e918305b20b9410980690c8600142b4801d049200540218057013213ec25083f907fe45cc0288ae51622013c91c814b01363f1473d8fa1125e03347c2409b8b6a1bdc3a2809b1cc242b473b409b8b6a1a1434c89030a0e2c9475a409981ba01a40218057002a19b4321856904ae09642048603200e0fe47388fb312063b02028cfc71cf2240c764401581ba0b9400285790029013e3369108802b084c06e82d92306007412482e705ca009c16280690cda001400a825721160974250860f0abe013c1d6845909b20f44054810f22e644242e6843d1ff6036c9198051015a033c8c1801d029619b4884843d0c8615a405281190a7a16d404d80990dee240c0628e5c81b7052c2e68459075a009c0708109021602b422780cf01b607441c5925e815b09041378169047e0e4456d80ad171503861d680270c8615a40ae80f901c209041378169047e1d9403f40e1838a029408c80cf0b1216d429e867701363c5c1f28048802b45cc06e866d0812180c27d825904260b648c1801d049201a42b491d50bbe052c21e81d700020ac400a40dd8cda17aa06dd1d30bc20212069c069043e034c45a84f305be43ec0e640d3843e3f7c08f40c1818214da068cb0d15b20d8c56440ad9b520212055c0ab01a630c2055c0ab015a320c068927d1402036c62c80dd22ce19b40ea40dda2ae034206dc0ad190611dc0568c83043e03460688a8681a7170464440d18b863222042d197010a2bfc10f8bec810b03445f98aff010a2fb2068cbf115fe2fb4034804322fd033e00c8139005a046c0fc405780ae03946bc84a08093012436140cd80920d42065c0491b2103260248dd8818b01246b740bd809240f205dc0490e7d00562c485b114461e0c00a907714d102ce2cc83d321e208e420240298c8e1e9c38080bb061600a405940bb8c8e1e9c380867913b6459c5ce40b380c2))) (q (q (ReplayFast.packedGroup 6 0x49f4003802e802f49f40038016803f140c00f40118ca6007a003c5c3000d001626d80050007001c2df8002800f0094008800706c600c2001c003005500d600191928067000c48240318006309a017c00314cd00960018bd8802f000c52940118006330a003c8b50006216400180070ce61dac61d400f800630ea003c00317b2009c001867f000e285c1778113060e1c143568005195e072409b818b003e30ec04584ff24c9001e0018a1705de044c18387050daa1b043568cc318da386c6468005195e058403c9049003e05740268c3a800700440078007000607fa003c017001e000c0038a98802f0804003800f0256017c01780250062401c01e81850072005a018c3cd001d0096017812b011a1e9c380820102160c2c00bc171000f01848d8801120960774012802f03fe087c13a82df002e0a047ba8f71049a096c7b78e670552028406b8006805f000c0074011a0960094007801100de000c01a8030802300440078003153100460078003044e00dc007c00f01020042007c02f001e0094019402fa096003c8d48044802300448d4800e802300448cc8a82802300442e1904b010a0d8c5d24011a09602141b18a46801f009c01d8a29008e009c012803b13822174008867f001e2b4c2e0802e801f004401d8047004e0094339835300c23ffc3d786bd001e0b8403590e9037e1c3c4fb8ab7049a3c0c18f8154801f0044023803b2096003c013802510ba2704569802f85be01847ff802721ba00bc031403b808e0e34013904b00750046013867f237a011c012838d0021011e8258027004a01245618027008e19fc2e18a1c8093009c01280490022011c8c84049804e00941b18ad3008e463a022c02511e5010e10d87fe807719fc2e18a1d143e0d8c516403584e20d8c021403183d62f3a017c7b10dca1ebc36a81cb205641ac1bd8443037a013a012c5c5004a00bc2df8b9517ce0d8c628402f916a00ba012c02f000600c4028812b011a1e9c3888701004a16fc01a85ab02362e9201ac02f05ea00c601791b12096000c0288303026204ac02f81dd0b7e270c34b8ef8805f412c2e385930b7e2a9c1b18a508057014c1bb80fc80530d6c0d4400d88e200540068bfe804b19e46b5820100cd0036238800d004a238401b400d801a009c566808d0f4e1c04042811b1ad62df2012c9e5004a300481687a70e02021408a874f091e17cc18380b6804b279400181ff001a080404687a70e02009c8e68acc800300047f1401d8002239a001c4d9000500263198528800708b400e805f0a160f1c21c84cb23da00ac01280090006400428b402580020f1c00e805f0056009c0128121099608ac24c8055226a03dc014915705be179c7328a8f043201dc200402981660484013840521424704111824504c5009600e808d0f4e1c0402f850b078e10e401384cb09aa47b404f802b00060094014402b8caa38040cf827a804b13541e38ff304720074265850b0872412c013809f23da048404687af0d7a000c0858045046e40042c181d10049000e00080090816000c80086050c2608842008e0921b100a6085809c804b056c0398400803b412c013802509aa13642658029030e14cc00f83c70a1605240ee802b08163bdc235801d0646100c8f6402b8002009c01284d509b2132c01481870a6605240ee8d99078e3de4285843b021601540158a7b006a43c407e856d1f0100ae00f80270c061ffc07e80d10076017490287750ae616aa014c02509aa132c1e3800908f600a407c82368053009c89a80550241009628583c70872136401b8ff310b1007e01284d3003d008623680891c35007e0128015004a136c013807f005e0084012802909b200bc015807f003e2d7c5a98b490592171c2e690b31471007e012802909b200bc015807f003e171c45a8a84803f18b4176801f0a46148462a813f1c36046c23682070e9a1aec38585cb02aa055c19085550aa603541b880ba803f14cc012813f003d00a6017807f005200945fb8c03159e2cac28c8e1d009100be03f80290062012c01785191805012e014804b004900c601480250062012e7fe8bf6806301fc0148025005e300c56780310093136404240318c560c741648e1b009636a43a7813d0eea0adc2a0863906ea073c0b98048805f3ff4012402b804a31c426c8c5d004e2be46d48bb8805300c400a802580fe412c015800d00ae170c02b802900b2016c0128bb924fa02c2012c05b00520164015808d0f4e1c0403286791ad608040858025022200ba032c05b004e016402b802915f249f456e405b8b7e015a02cca4920960d8c52e4057a09630241b18bbc805f00ac014806119323ffc893922d0f4e042c1008711005e30e201cd22d24bd00ae03f904b18160d8c5df40298052460c01c807f06ce00aa01cc07f221e00ae8258b7f230600a6825802b1816412c0138acf13ce459c0428c0900c217042df8be1180a132c2cc82bf01860804014402b805600c45de85c3071a2922018c02b177a16fc5dc402b86c601fa011c0910ee90086559836d157d007e1a380648037116489183c907860c5200bc31d001900460138b068017056c04886ba80033f2c0058001004637fa005c001010e198c01180830c2e094412e82571ba233d46f28d191b26085c00b831d0255000600d86610cb6185c30d861d00160004128825704ba) (ReplayFast.packedGroup 5 0x1c435d8157004208245b4402186ce0082007c01b001e009401a400f801e00ea018c007004e0032004c027001100ae01580a6800300c4000403d8062267201dc02b1b4900e60158c6a806f00ac6374035805631a2019c02b17450076015813100d23be2006c00d002a00ac028801b0b7e014c43b801c805300ac2878028801b00e40158051002a0244018800500b6013c8c0800c803f016c643400980b6007c00d8015005e0024035402f803600ac0304009823618c4176846d027e081c35d870b0eb2055c0aa8009095a12bc06a83e1018a1a4c03a803f0082124c184402d8056006c0038b6f008a2d3402d8b5703be00145b2401f8036001c00f4015800e005400d805b000a0124213802b002a018c00d8367156e2abc16485c70b9a019450d4015801e010c00385c7009500460088014804b00ac02883671699008e0e880230a81007602d800c8007000c002804c80070014001850f000e003c54c400380060074012803500ce0b7c0b64025800600d40178000803b00b4001802f004a00d402d814b00ae01742f5801d013e36cc1be819104a210ec1fc806d0b5100be001805f00ae182404b90c5074616a412a83ec805b001c54c4021800600942b4801f801e1b1a00cc02b0031000e00d80070005005600f80668007000c002802b006e00bc0138015005a0034028802106da479c037402180c601540278553004100b601b8367002b00ac01b8005004e00545a6804516ca2d5c0ef8ab6802b00ac01b8005002a003401e80510592171c2e68065008d005601b8027006600dc0158005002a00645aa8da90059005601880150b8e455c51b401583be005201bc037004e00ec024cabb06be2b2a01dc05b00d600ac01d8b511b522c8a01dc02b006e21dc1af8ba6806f00dc006800380b2000a01bc03b005e009c01b80490072154c010807380560142014c0a300520b8a038cb65223231e2037d04b016901ae825826e800740cc0014069a0960a2a033c5d700050196241800280c3412c120405fa09648e202ed1f30005016e269800280b318dc00140578c6a000a02ad04b1821014e8258b32801b412c0064051a0960212027d04b181d013682581dc8097412c5694049a0962b6a023d04b146101168258b2e8087412c50f403da0962cb201dd04b166d00e68258c1e806f412c61240358c9e000a00bc56f002d00ce8258799244d00c63368002805f3f0c001402b89b2000a00acb4f000600540fd4025867e000a00dd1830005002e08d800a802f15b4837400f812a000a003c0150007000c007800301a600ca001c003002e001c1c640178036001e0218007002e0d8c93e8034800f)) (q (ReplayFast.packedGroup 3 0x16c001801303a2046c2e380170b7e09fc00e8011151100660038027002a002400080050006006408d80170b7e171c61f801d00522a52005c021003e002c00d8b768043002402d85ac803f009c00a800b10ee00da005c5bf0013009c0038005002a00340048cab006a007c70d81d100790026003800d002a0d9c0164001800a0024000805b0156002c009800700aa00846534013800e1464013801500460032005c07306c600ca000c009004e005401c80010056016c055846d091e1d5436d901f00362dca000c0250016004c2f780010c5d00960038cb48017001c00d803100b600140138015005e002c08d809103a2) (ReplayFast.packedGroup 0 0x3800f000e0064013800d001600540048001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29578 : (runProg 6 (evenMask 217) (s29578,get4 s29578 0) p29578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h54 h64 h76 h79 h84 h93 h100 h104 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s29578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4107 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5024,Z864,Z864⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5624 u127 127),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u121 Z2954 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4330,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5273 u117 117),Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z5801 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3325,Z6886,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),(R Z4467 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5402 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2382 126),Z6034,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3564,Z7104,Z3564,Z3564⟩⟩,⟨⟨Z663,(R Z4670 u127 127),Z663,Z663⟩,⟨Z1649,(R Z5514 u93 93),Z1649,Z1649⟩,⟨Z2613,Z6292,Z2613,Z2613⟩,⟨Z3789,(R Z7486 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4211,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z5197,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z5643 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z292,(R Z4367 u127 127),Z292,Z292⟩,⟨(R Z1127 u118 118),Z5305,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2187,(R Z5831 u127 127),Z2187,Z2187⟩,⟨Z3376,(R Z6915 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z473,Z4558,Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5429 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,Z6108,Z2418,Z2418⟩,⟨Z3616,Z7199,Z3616,Z3616⟩⟩,⟨⟨Z700,(R Z4715 u117 117),Z700,Z700⟩,⟨(R u65 Z1695 65),(R Z5545 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6352,Z2659,Z2659⟩,⟨Z3840,(R Z7616 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4259 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z5221 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1984 7),(R Z5734 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),Z6737,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4401 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5333 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2226,(R Z5868 u127 127),Z2226,Z2226⟩,⟨Z3441,(R Z6994 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R u84 Z1431 84),(R Z5460 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6172,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3689,Z7275,Z3689,Z3689⟩⟩,⟨⟨(R u12 Z764 12),Z4946,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u100 Z1741 100),(R (R Z5565 u93 93) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z6412 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3885,(R Z7818 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z88,Z4294,Z88,Z88⟩,⟨(R (R u84 Z1018 84) u116 116),Z5241,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2052 u36 36),(R Z5770 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3205 126),Z6786,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4436,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1223 120),(R Z5369 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2310,(R Z5990 u28 28),Z2310,Z2310⟩,⟨Z3489,Z7056,Z3489,Z3489⟩⟩,⟨⟨Z609,Z4630,Z609,Z609⟩,⟨(R u31 Z1556 31),(R Z5484 u117 117),(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨(R u121 Z2542 121),Z6224,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7409 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z4974 u93 93),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1782,Z5600,Z1782,Z1782⟩,⟨(R u120 Z2913 120),(R Z6476 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4066 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R Z5038 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R Z5628 u117 117),Z1885,Z1885⟩,⟨(R u121 Z2958 121),(R Z6612 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4342,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5281 u117 117),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z5807 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z6890,Z3337,Z3337⟩⟩,⟨⟨Z436,Z4528,Z436,Z436⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5411 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),Z6052,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R (R Z7135 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4679 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1654 u95 95),(R Z5519 u93 93),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2623,Z6300,Z2623,Z2623⟩,⟨Z3800,(R Z7578 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4231,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z5202,Z908,Z908⟩,⟨(R u54 Z1934 54),(R (R Z5649 u117 117) u127 127),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3029 57),(R Z6686 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z296,(R Z4372 u93 93),Z296,Z296⟩,⟨(R u7 Z1135 7),(R Z5312 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,(R Z5839 u117 117),Z2207,Z2207⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨Z485,Z4566,Z485,Z485⟩,⟨(R Z1388 u95 95),Z5434,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2426,Z6116,Z2426,Z2426⟩,⟨Z3632,(R Z7213 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z704,(R (R Z4720 u117 117) u127 127),Z704,Z704⟩,⟨(R u65 Z1704 65),(R Z5551 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),(R Z6364 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3860,(R Z7676 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4264,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z5227 u93 93),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5742 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6745,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4408 u93 93) u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1196,(R Z5338 u93 93),Z1196,Z1196⟩,⟨(R u108 Z2269 108),Z5958,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3447,Z7019,Z3447,Z3447⟩⟩,⟨⟨(R Z543 u76 76),Z4602,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1443 u76 76),Z5465,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2487 108),Z6180,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3694,Z7295,Z3694,Z3694⟩⟩,⟨⟨(R u12 Z771 12),(R Z4952 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u100 Z1750 100),(R Z5570 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6428,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3923,Z7831,Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4307,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5246 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5778 u127 127),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u31 Z3231 31),(R Z6808 u28 28),(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨(R u71 Z366 71),Z4443,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1228 120),Z5380,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6004,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z7069,Z3501,Z3501⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R u31 Z1562 31),(R Z5493 u127 127),(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2560,Z6236,Z2560,Z2560⟩,⟨Z3750,Z7416,Z3750,Z3750⟩⟩,⟨⟨(R u1 Z819 1),Z4985,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6496 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4191,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z5045,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,Z5633,Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z6634 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,Z4347,Z269,Z269⟩,⟨(R u54 Z1095 54),(R Z5291 u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5816 u127 127),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨Z446,Z4546,Z446,Z446⟩,⟨Z1331,(R Z5420 u93 93),Z1331,Z1331⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3591,(R Z7170 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z681,(R Z4689 u127 127),Z681,Z681⟩,⟨Z1658,(R Z5536 u93 93),Z1658,Z1658⟩,⟨Z2634,Z6324,Z2634,Z2634⟩,⟨Z3818,(R Z7591 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4246,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5209,Z932,Z932⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R u57 Z3033 57),Z6708,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4383 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5318,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R Z2214 u44 44),(R (R Z5849 u117 117) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,Z6940,Z3390,Z3390⟩⟩,⟨⟨(R Z489 u76 76),(R Z4575 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1392 u95 95),Z5438,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2449 u79 79),(R Z6130 u28 28),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5555 u93 93) u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6384 u104 104),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3864,(R Z7751 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R (R Z5231 u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1997 7),(R (R Z5749 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u116 116),Z6753,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4418 u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5345,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2274 108),Z5968,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3454,Z7042,Z3454,Z3454⟩⟩,⟨⟨(R u12 Z551 12),Z4614,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1539 126),(R Z5472 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,⟨Z3710,(R Z7302 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u12 Z777 12),Z4960,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u100 Z1754 100),(R Z5575 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2837,(R Z6442 u116 116),Z2837,Z2837⟩,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4314 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5261,Z1044,Z1044⟩,⟨(R u57 Z2091 57),Z5790,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4451,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z5384,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2339,(R Z6012 u104 104),Z2339,Z2339⟩,⟨Z3519,Z7075,Z3519,Z3519⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4650,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u31 Z1571 31),(R Z5499 u117 117),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2576,Z6252,Z2576,Z2576⟩,⟨Z3756,(R Z7442 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1799 100),(R Z5613 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2946 57),Z6524,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z899,(R (R Z5053 u117 117) u127 127),Z899,Z899⟩,⟨(R Z1920 u117 117),Z5638,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6650,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z287,(R Z4355 u117 117),Z287,Z287⟩,⟨Z1114,(R Z5299 u117 117),Z1114,Z1114⟩,⟨(R u108 Z2166 108),(R Z5824 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z455 12),(R Z4551 u127 127),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1339,(R Z5424 u93 93),Z1339,Z1339⟩,⟨Z2407,(R Z6094 u116 116),Z2407,Z2407⟩,⟨Z3596,Z7191,Z3596,Z3596⟩⟩,⟨⟨Z691,Z4702,Z691,Z691⟩,⟨(R u1 Z1672 1),(R (R Z5541 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6340,Z2655,Z2655⟩,⟨Z3825,(R Z7596 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z35,(R Z4252 u127 127),Z35,Z35⟩,⟨(R Z941 u20 20),Z5214,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1975 u118 118),Z5726,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3048 121),Z6733,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5323 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2221 108),(R (R Z5859 u117 117) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3428,Z6964,Z3428,Z3428⟩⟩,⟨⟨Z493,(R Z4586 u127 127),Z493,Z493⟩,⟨Z1424,Z5454,Z1424,Z1424⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6152 u104 104),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3651,(R Z7250 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4931,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1736 u36 36),(R Z5560 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u54 Z2729 54),Z6400,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3880,(R (R Z7757 u28 28) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4284,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),Z5237,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2021 71),Z5756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),Z6761,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4426,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5350,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5978,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3469,Z7050,Z3469,Z3469⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4623,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R u126 Z1545 126),Z5476,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2522 57),Z6206,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3718,(R (R Z7360 u28 28) u116 116),Z3718,Z3718⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4970 u93 93),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1758,(R (R Z5582 u93 93) u117 117),Z1758,Z1758⟩,⟨(R Z2850 u56 56),(R Z6456 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4058⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4319,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1072 u117 117),Z5266,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),Z5796,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,Z6866,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4456 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5391,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2346,Z6026,Z2346,Z2346⟩,⟨Z3547,(R Z7080 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z652,(R Z4658 u117 117),Z652,Z652⟩,⟨(R u31 Z1614 31),(R Z5508 u127 127),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6272,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3762,Z7465,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z849 65),(R Z5017 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5619,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u121 Z2950 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z873,(R Z5025 u117 117),Z873,Z873⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R Z6566 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4331,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z5276 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z5802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R Z4468 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,Z5403,Z1288,Z1288⟩,⟨(R u126 Z2384 126),Z6036,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3566,(R Z7105 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z673 u30 30),(R Z4671 u127 127),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1651,(R Z5515 u93 93),Z1651,Z1651⟩,⟨Z2617,Z6294,Z2617,Z2617⟩,⟨Z3793,(R Z7491 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4212,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z905 84),Z5198,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1925,Z5645,Z1925,Z1925⟩,⟨(R u57 Z3020 57),(R Z6680 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z293,(R Z4368 u127 127),Z293,Z293⟩,⟨(R Z1128 u118 118),(R Z5306 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2189,(R (R Z5834 u117 117) u127 127),Z2189,Z2189⟩,⟨Z3378,Z6920,Z3378,Z3378⟩⟩,⟨⟨Z476,Z4559,Z476,Z476⟩,⟨Z1369,(R (R Z5430 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2420,Z6110,Z2420,Z2420⟩,⟨Z3618,(R Z7200 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z701,(R Z4716 u117 117),Z701,Z701⟩,⟨(R u65 Z1698 65),(R Z5546 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6356,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3854,Z7620,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4260 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5222 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R Z5737 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z6738 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4402 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5334 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2230,(R (R Z5871 u117 117) u127 127),Z2230,Z2230⟩,⟨Z3443,(R Z6995 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z535,Z4595,Z535,Z535⟩,⟨Z1433,Z5462,Z1433,Z1433⟩,⟨(R (R Z2479 u44 44) u64 64),Z6174,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3690,(R Z7276 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u12 Z765 12),(R Z4948 u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1744,(R Z5566 u93 93),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6422,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3911,Z7820,Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4295,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5242,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5773 u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3206 126),(R Z6788 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4438,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R Z5372 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5992 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,Z7061,Z3491,Z3491⟩⟩,⟨⟨Z615,Z4631,Z615,Z615⟩,⟨(R u31 Z1557 31),(R Z5487 u127 127),(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u121 Z2547 121),(R Z6226 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z7411,Z3735,Z3735⟩⟩,⟨⟨Z811,(R (R Z4978 u93 93) u127 127),Z811,Z811⟩,⟨(R Z1787 u36 36),Z5602,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6484,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4118 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),Z5040,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,Z5630,Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z6620,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,Z4343,Z247,Z247⟩,⟨(R u54 Z1086 54),Z5283,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2136,(R Z5810 u127 127),Z2136,Z2136⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5414 u117 117) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z6056,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,Z7155,Z3574,Z3574⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4686,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1655 u95 95),(R (R Z5520 u93 93) u127 127),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2625,Z6304,Z2625,Z2625⟩,⟨Z3805,Z7581,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4235,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5204 u117 117),Z909,Z909⟩,⟨Z1937,(R Z5652 u127 127),Z1937,Z1937⟩,⟨(R u57 Z3030 57),(R Z6688 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z297,(R Z4379 u93 93),Z297,Z297⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5313 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2210 u44 44),(R Z5842 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,Z6934,Z3385,Z3385⟩⟩,⟨⟨Z486,Z4567,Z486,Z486⟩,⟨(R Z1389 u95 95),Z5435,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2427,Z6118,Z2427,Z2427⟩,⟨Z3635,Z7216,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z707 7),(R Z4730 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5552 u93 93),Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z6374,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4272,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R Z5228 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R Z5743 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6746 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4414 u93 93),Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5339 u93 93) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5960,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3449,(R Z7025 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4603,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u31 Z1458 31),Z5466,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u108 Z2493 108),Z6182,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z774,Z4953,Z774,Z774⟩,⟨(R u100 Z1751 100),(R (R Z5571 u93 93) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6430 u104 104),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,⟨Z3935,(R Z7834 u104 104),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z2083,(R Z5782 u127 127),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),Z6811,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4446,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5381 u127 127),Z1235,Z1235⟩,⟨(R Z2321 u61 61),Z6006,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩,⟨⟨Z623,(R Z4646 u127 127),Z623,Z623⟩,⟨(R u31 Z1563 31),Z5494,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨Z2564,Z6240,Z2564,Z2564⟩,⟨Z3752,(R Z7418 u104 104),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),(R Z4987 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1793 100),Z5610,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6508,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z5046 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1899,(R Z5634 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z6636 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,Z4350,Z270,Z270⟩,⟨Z1103,Z5292,Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z5818,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z6896 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z452 12),Z4547,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1336,(R Z5421 u93 93),Z1336,Z1336⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3593,Z7181,Z3593,Z3593⟩⟩,⟨⟨Z683,(R Z4690 u127 127),Z683,Z683⟩,⟨Z1659,(R Z5537 u93 93),Z1659,Z1659⟩,⟨Z2635,Z6328,Z2635,Z2635⟩,⟨Z3821,(R (R Z7592 u28 28) u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5211,Z935,Z935⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5721 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3034 57),(R Z6710 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4386 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5319,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u108 Z2217 108),(R Z5852 u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3422,(R Z6941 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z490 u76 76),(R Z4576 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1393 u95 95),(R Z5439 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6132 u28 28),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3645,(R Z7222 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1730,(R Z5557 u93 93),Z1730,Z1730⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6392,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨Z3866,(R (R Z7752 u28 28) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4278,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5233 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2016 71),(R Z5752 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4419 u93 93) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5346,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5970,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3455,(R Z7043 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u12 Z557 12),(R Z4618 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1541 126),Z5473,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7322 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z782,(R Z4962 u117 117),Z782,Z782⟩,⟨Z1755,(R (R Z5576 u93 93) u127 127),Z1755,Z1755⟩,⟨Z2838,Z6446,Z2838,Z2838⟩,Z4054⟩⟩,⟨⟨⟨Z141,(R Z4315 u93 93),Z141,Z141⟩,⟨Z1046,Z5262,Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z5791,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6845 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4453 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5385,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2342,Z6020,Z2342,Z2342⟩,⟨Z3524,Z7076,Z3524,Z3524⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4651,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u31 Z1572 31),(R Z5502 u127 127),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R u54 Z2579 54),(R Z6256 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3758,(R Z7450 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z843 65),(R Z5008 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,Z5615,Z1805,Z1805⟩,⟨(R u57 Z2947 57),(R Z6542 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4204,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z5193,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1921 u117 117),(R Z5639 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6652,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z288,(R Z4356 u117 117),Z288,Z288⟩,⟨Z1119,Z5301,Z1119,Z1119⟩,⟨(R u108 Z2175 108),Z5826,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3372,Z6902,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),(R Z4552 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1340,(R Z5425 u93 93),Z1340,Z1340⟩,⟨Z2409,Z6100,Z2409,Z2409⟩,⟨Z3611,(R Z7192 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z692,Z4703,Z692,Z692⟩,⟨(R u65 Z1689 65),(R Z5542 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z6342 u116 116),Z2656,Z2656⟩,⟨Z3830,Z7612,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5216,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5728 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3058 121),Z6734,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4394 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R Z5326 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2222 108),(R Z5862 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3433,Z6968,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z497 12),(R Z4587 u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u84 Z1425 84),Z5455,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2454,(R Z6162 u116 116),Z2454,Z2454⟩,⟨Z3661,(R Z7254 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),(R Z4933 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1738 u36 36),(R Z5561 u93 93),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2735,Z6404,Z2735,Z2735⟩,⟨Z3881,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4286,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),Z5238,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),Z5761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z6762 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4430,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),(R Z5351 u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5980,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3472,(R Z7051 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4624,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R u126 Z1546 126),(R Z5477 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),Z6208,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3719,Z7398,Z3719,Z3719⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4971 u93 93),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1763,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1763,Z1763⟩,⟨(R u120 Z2857 120),Z6464,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4320,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5267 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z5797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,(R Z6867 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z5396 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨Z3550,(R Z7093 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z653,(R Z4660 u117 117),Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6276 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3763,(R Z7469 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),Z5620,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2951 121),(R (R Z6552 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5035 u127 127),Z882,Z882⟩,⟨Z1876,Z5626,Z1876,Z1876⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4334,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z5277,Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R Z5803 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,Z6888,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),Z4518,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5404 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),Z6040,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R (R Z7132 u28 28) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4675,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1652,(R Z5516 u93 93),Z1652,Z1652⟩,⟨Z2619,Z6296,Z2619,Z2619⟩,⟨Z3795,(R Z7550 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4226,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),Z5199,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1928,(R Z5646 u127 127),Z1928,Z1928⟩,⟨(R u57 Z3021 57),(R (R Z6682 u104 104) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z294,(R Z4370 u93 93),Z294,Z294⟩,⟨Z1129,(R Z5308 u117 117),Z1129,Z1129⟩,⟨Z2200,(R Z5837 u127 127),Z2200,Z2200⟩,⟨Z3380,(R Z6922 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z483,Z4560,Z483,Z483⟩,⟨Z1375,Z5432,Z1375,Z1375⟩,⟨Z2423,Z6112,Z2423,Z2423⟩,⟨Z3619,Z7202,Z3619,Z3619⟩⟩,⟨⟨Z702,(R (R Z4718 u117 117) u127 127),Z702,Z702⟩,⟨(R u65 Z1701 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z6360,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,(R Z7624 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4262,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R Z5224 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R Z5739 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6741,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4403 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R Z5335 u93 93),Z1182,Z1182⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨Z3445,(R (R Z6996 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4597,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u84 Z1435 84),(R Z5463 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6176,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3691,Z7277,Z3691,Z3691⟩⟩,⟨⟨(R u12 Z769 12),Z4950,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1746,(R Z5567 u93 93),Z1746,Z1746⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6424,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3915,(R (R Z7825 u104 104) u116 116),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4300 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5243 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2054 u56 56),(R Z5775 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3209 126),Z6790,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4439,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5376,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5998,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,Z7062,Z3498,Z3498⟩⟩,⟨⟨Z618,(R Z4635 u117 117),Z618,Z618⟩,⟨(R u31 Z1558 31),Z5488,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u121 Z2548 121),(R Z6228 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7413 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z814 1),Z4982,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),Z5603,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6486 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4119 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),(R Z5041 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1893,(R Z5631 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6628,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,Z4345,Z267,Z267⟩,⟨Z1088,(R Z5288 u117 117),Z1088,Z1088⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5812 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z443 12),Z4535,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1322,(R Z5417 u127 127),Z1322,Z1322⟩,⟨(R u126 Z2393 126),Z6060,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,(R Z7156 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z679,Z4687,Z679,Z679⟩,⟨(R Z1656 u95 95),(R Z5534 u93 93),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2629,(R Z6310 u28 28),Z2629,Z2629⟩,⟨Z3806,(R Z7589 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4236,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,(R Z5207 u127 127),Z910,Z910⟩,⟨(R u54 Z1940 54),(R Z5713 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3031 57),(R Z6702 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z298,(R Z4380 u93 93),Z298,Z298⟩,⟨(R u7 Z1139 7),Z5314,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2212 u44 44),(R Z5846 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R Z6936 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z487 u76 76),Z4570,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1390 u95 95),Z5436,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2429,Z6124,Z2429,Z2429⟩,⟨Z3641,(R Z7217 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z710 7),(R Z4731 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5553 u93 93),Z1712,Z1712⟩,⟨Z2665,Z6376,Z2665,Z2665⟩,⟨Z3862,(R (R Z7743 u28 28) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R Z5229 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1995 7),(R Z5746 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3107 108),Z6749,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4415 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5343,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2271 108),Z5962,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z547 12),(R Z4605 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u31 Z1461 31),Z5467,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u108 Z2499 108),Z6184,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3707,Z7300,Z3707,Z3707⟩⟩,⟨⟨(R u12 Z775 12),Z4956,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u100 Z1752 100),(R Z5572 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2825,(R Z6432 u104 104),Z2825,Z2825⟩,⟨Z3939,(R Z7852 u116 116),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,Z5259,Z1025,Z1025⟩,⟨(R u57 Z2086 57),(R Z5784 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6813 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4447,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1239 57),Z5382,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6008,Z2332,Z2332⟩,⟨Z3506,Z7071,Z3506,Z3506⟩⟩,⟨⟨Z625,(R Z4647 u127 127),Z625,Z625⟩,⟨(R u31 Z1566 31),(R Z5495 u117 117),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u54 Z2572 54),Z6244,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3753,Z7420,Z3753,Z3753⟩⟩,⟨⟨(R u1 Z825 1),Z4989,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1794 100),Z5611,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2940 57),Z6512,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4194,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5050 u127 127),Z895,Z895⟩,⟨Z1902,Z5636,Z1902,Z1902⟩,⟨(R u121 Z2964 121),Z6642,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z271,Z4351,Z271,Z271⟩,⟨Z1105,(R Z5294 u117 117),Z1105,Z1105⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5821,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z453 12),Z4548,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1337,(R Z5422 u93 93),Z1337,Z1337⟩,⟨Z2404,(R Z6084 u104 104),Z2404,Z2404⟩,⟨Z3594,Z7188,Z3594,Z3594⟩⟩,⟨⟨Z689,(R Z4691 u127 127),Z689,Z689⟩,⟨(R u1 Z1663 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,(R Z6330 u104 104),Z2651,Z2651⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5212,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5724 u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4390 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z5320,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2219 108),(R Z5856 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3425,Z6952,Z3425,Z3425⟩⟩,⟨⟨Z491,Z4582,Z491,Z491⟩,⟨Z1421,Z5441,Z1421,Z1421⟩,⟨(R (R Z2451 u79 79) u127 127),Z6144,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3647,Z7224,Z3647,Z3647⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4927,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1734 u36 36),(R (R Z5558 u93 93) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z6394 u116 116),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z3868,(R Z7753 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4279,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R Z5234 u93 93) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2018 71),Z5753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),Z6757,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4420 u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1212 120),Z5347,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5972,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3456,Z7046,Z3456,Z3456⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4619 u127 127),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R u126 Z1542 126),Z5474,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2516 57),(R Z6194 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3715,Z7325,Z3715,Z3715⟩⟩,⟨⟨Z799,(R Z4965 u127 127),Z799,Z799⟩,⟨Z1756,(R Z5579 u93 93),Z1756,Z1756⟩,⟨Z2843,Z6448,Z2843,Z2843⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4316 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1047,Z5263,Z1047,Z1047⟩,⟨(R u57 Z2097 57),Z5794,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3306 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4454 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5389 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R Z6022 u116 116),Z2344,Z2344⟩,⟨Z3545,(R Z7077 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R Z650 u93 93),Z4654,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1574 31),(R Z5504 u117 117),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2584 u58 58),Z6264,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3759,(R (R Z7451 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z845 65),(R Z5011 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1808,(R Z5616 u127 127),Z1808,Z1808⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6546 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4209,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z902 84),(R Z5194 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1922 u117 117),Z5641,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z290,Z4362,Z290,Z290⟩,⟨(R Z1124 u118 118),(R Z5302 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2177 108),(R Z5827 u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3373,Z6903,Z3373,Z3373⟩⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨Z1341,(R Z5426 u93 93),Z1341,Z1341⟩,⟨Z2411,Z6102,Z2411,Z2411⟩,⟨Z3613,Z7195,Z3613,Z3613⟩⟩,⟨⟨Z693,(R Z4706 u127 127),Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z5543 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6348,Z2657,Z2657⟩,⟨Z3833,(R Z7613 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4255,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5217,Z943,Z943⟩,⟨Z1977,(R Z5731 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z6735,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4396 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5327 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2223 108),(R Z5864 u117 117),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z500 12),Z4590,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1427,Z5456,Z1427,Z1427⟩,⟨Z2463,(R Z6164 u116 116),Z2463,Z2463⟩,⟨Z3663,(R (R Z7255 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4937,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u100 Z1739 100),(R (R Z5562 u93 93) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2745 u61 61),Z6408,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3882,(R (R Z7766 u28 28) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4289,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z5239,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2023 71),Z5762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3202 126),Z6780,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4432,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1219 84),Z5365,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5984,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3475,Z7053,Z3475,Z3475⟩⟩,⟨⟨Z599,Z4627,Z599,Z599⟩,⟨(R Z1547 u93 93),(R Z5480 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2535 121),Z6212,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,Z7404,Z3722,Z3722⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4972 u93 93),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1765,(R (R Z5586 u93 93) u127 127),Z1765,Z1765⟩,⟨(R u120 Z2858 120),Z6468,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4328,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5270,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5798 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5397,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2377 126),Z6030,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3551,(R Z7097 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨Z1644,(R Z5512 u93 93),Z1644,Z1644⟩,⟨(R Z2611 u118 118),Z6284,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3764,Z7471,Z3764,Z3764⟩⟩,⟨⟨(R u65 Z856 65),Z5022,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5621 u117 117),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u121 Z2952 121),(R Z6560 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5036,Z884,Z884⟩,⟨Z1879,Z5627,Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4340,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1080 54),Z5280,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2126 121),(R Z5806 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z4524,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5407 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),Z6048,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4677 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1653 u95 95),(R (R Z5517 u93 93) u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2620,Z6298,Z2620,Z2620⟩,⟨Z3799,(R Z7568 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4229,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z5201,Z907,Z907⟩,⟨Z1931,(R Z5648 u117 117),Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R (R Z6684 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z295,(R Z4371 u93 93),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z5838,Z2204,Z2204⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨Z484,Z4562,Z484,Z484⟩,⟨Z1376,Z5433,Z1376,Z1376⟩,⟨Z2425,Z6114,Z2425,Z2425⟩,⟨Z3620,Z7208,Z3620,Z3620⟩⟩,⟨⟨Z703,(R (R Z4719 u117 117) u127 127),Z703,Z703⟩,⟨(R u65 Z1703 65),(R (R Z5550 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),(R Z6362 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3859,(R (R Z7650 u28 28) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4263,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R Z5225 u93 93),Z961,Z961⟩,⟨(R u7 Z1990 7),Z5741,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6743 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4407 u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R (R Z5336 u93 93) u117 117),Z1184,Z1184⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨Z3446,(R (R Z6999 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4598,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1438 84),Z5464,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2486 108),Z6178,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3692,(R (R Z7285 u104 104) u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u12 Z770 12),(R Z4951 u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u100 Z1749 100),(R (R Z5568 u93 93) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6426,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z3919 u93 93),(R Z7830 u116 116),(R Z3919 u93 93),(R Z3919 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4306,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5245,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5777,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6791 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4442,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5378 u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6002,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3500,Z7068,Z3500,Z3500⟩⟩,⟨⟨Z620,Z4643,Z620,Z620⟩,⟨(R u31 Z1560 31),(R Z5490 u117 117),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R Z2556 u117 117),Z6232,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3741,Z7415,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z817 1),Z4983,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u36 36),(R Z5604 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6492,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4120 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R Z5043 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1894,Z5632,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6632,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,Z4346,Z268,Z268⟩,⟨(R u54 Z1089 54),Z5290,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5813 u117 117) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z444 12),(R Z4540 u117 117),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1328,(R Z5418 u93 93),Z1328,Z1328⟩,⟨(R u126 Z2394 126),(R Z6064 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,(R Z7161 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z680,Z4688,Z680,Z680⟩,⟨(R Z1657 u95 95),(R Z5535 u93 93),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2632,(R Z6312 u28 28),Z2632,Z2632⟩,⟨Z3817,(R Z7590 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5208 u93 93),Z915,Z915⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z6704 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4382 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5317,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2213 u44 44),(R Z5848 u117 117),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,Z6939,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),Z4571,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,Z5437,Z1391,Z1391⟩,⟨Z2438,Z6128,Z2438,Z2438⟩,⟨Z3642,Z7219,Z3642,Z3642⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4921,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1717,(R Z5554 u93 93),Z1717,Z1717⟩,⟨Z2668,Z6380,Z2668,Z2668⟩,⟨Z3863,(R (R Z7749 u28 28) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4275,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R Z5230 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R Z5748 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u108 Z3116 108),Z6751,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4416 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),Z5344,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5964,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3452,Z7040,Z3452,Z3452⟩⟩,⟨⟨(R u12 Z548 12),(R Z4607 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5469 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6186,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3708,Z7301,Z3708,Z3708⟩⟩,⟨⟨(R u12 Z776 12),Z4959,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u100 Z1753 100),(R (R Z5573 u93 93) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2836,Z6440,Z2836,Z2836⟩,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5260,Z1032,Z1032⟩,⟨(R u57 Z2089 57),(R (R Z5785 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),Z6815,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,Z4450,Z387,Z387⟩,⟨(R u57 Z1242 57),Z5383,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z6010 u104 104),Z2336,Z2336⟩,⟨Z3517,(R Z7072 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z632,(R Z4648 u127 127),Z632,Z632⟩,⟨(R u31 Z1568 31),(R Z5498 u127 127),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u54 Z2573 54),Z6248,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3754,(R Z7421 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z827 1),(R Z4990 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1797 100),Z5612,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2941 57),(R Z6516 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4195,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R Z5052 u117 117),Z897,Z897⟩,⟨Z1919,(R Z5637 u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6644,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z272,(R Z4353 u117 117),Z272,Z272⟩,⟨Z1108,(R Z5297 u127 127),Z1108,Z1108⟩,⟨(R u108 Z2164 108),(R Z5822 u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3357,(R Z6899 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z454 12),(R Z4550 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1338,(R Z5423 u93 93),Z1338,Z1338⟩,⟨Z2406,Z6092,Z2406,Z2406⟩,⟨Z3595,Z7189,Z3595,Z3595⟩⟩,⟨⟨Z690,(R Z4695 u117 117),Z690,Z690⟩,⟨(R u1 Z1666 1),(R Z5540 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z6332 u104 104),Z2652,Z2652⟩,⟨Z3824,(R (R Z7595 u28 28) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4251 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z5213,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5725,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3047 121),Z6716,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4391 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5321,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u108 Z2220 108),(R Z5858 u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z492 u76 76),Z4583,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1422 84),(R Z5442 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6148,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3649,Z7241,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z720 7),Z4928,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u36 36),(R Z5559 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u54 Z2723 54),Z6398,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3875,(R (R Z7754 u28 28) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4283,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),Z5236,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3198 126),(R Z6759 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4425,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1213 84),(R Z5348 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2280 108),Z5976,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3458,(R Z7048 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4622,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),Z5475,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),(R Z6196 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z7329,Z3716,Z3716⟩⟩,⟨⟨Z800,(R Z4966 u93 93),Z800,Z800⟩,⟨Z1757,(R (R Z5580 u93 93) u127 127),Z1757,Z1757⟩,⟨(R Z2848 u56 56),Z6452,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4056⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4318,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1049,(R Z5264 u117 117),Z1049,Z1049⟩,⟨(R u57 Z2099 57),(R Z5795 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,(R Z6864 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R Z4455 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),Z5390,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2345,(R Z6024 u116 116),Z2345,Z2345⟩,⟨Z3546,Z7079,Z3546,Z3546⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4655,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1606,(R (R Z5505 u117 117) u127 127),Z1606,Z1606⟩,⟨Z2596,Z6268,Z2596,Z2596⟩,⟨Z3760,(R Z7463 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,Z5617,Z1817,Z1817⟩,⟨(R u121 Z2949 121),(R Z6548 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4210,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z5195,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1923 u117 117),(R Z5642 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨Z291,(R Z4366 u127 127),Z291,Z291⟩,⟨(R Z1126 u118 118),(R Z5303 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2180,(R Z5828 u117 117),Z2180,Z2180⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩,⟨⟨Z472,Z4555,Z472,Z472⟩,⟨(R u31 Z1358 31),(R (R Z5427 u93 93) u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2413,Z6104,Z2413,Z2413⟩,⟨Z3615,(R Z7197 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z699,(R Z4707 u127 127),Z699,Z699⟩,⟨(R u65 Z1694 65),(R Z5544 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6350,Z2658,Z2658⟩,⟨Z3835,Z7615,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4258 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z5218 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z6736,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4399 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R Z5332 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2224 108),(R (R Z5865 u117 117) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3439,(R Z6993 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z503 12),Z4591,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u84 Z1429 84),Z5458,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6170,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3670,(R Z7273 u104 104),Z3670,Z3670⟩⟩,⟨⟨Z758,Z4945,Z758,Z758⟩,⟨(R u100 Z1740 100),(R Z5564 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6410 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3883,(R (R Z7768 u28 28) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4291,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z5240,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2024 u104 104),(R Z5767 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3203 126),(R Z6783 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4434,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5367,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2295,Z5988,Z2295,Z2295⟩,⟨Z3488,Z7055,Z3488,Z3488⟩⟩,⟨⟨Z606,Z4628,Z606,Z606⟩,⟨(R u31 Z1554 31),Z5481,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2541 121),(R Z6216 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3724,(R Z7406 u104 104),Z3724,Z3724⟩⟩,⟨⟨(R Z808 u79 79),(R Z4973 u93 93),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1779,Z5599,Z1779,Z1779⟩,⟨(R (R Z2877 u117 117) u127 127),Z6472,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4329,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5271,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z5800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R Z4466 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z5399 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2380 126),Z6032,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3563,Z7100,Z3563,Z3563⟩⟩,⟨⟨Z657,Z4667,Z657,Z657⟩,⟨Z1646,(R Z5513 u93 93),Z1646,Z1646⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6288 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3776,(R Z7474 u104 104),Z3776,Z3776⟩⟩,⟨⟨Z859,Z5023,Z859,Z859⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5623,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u121 Z2953 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4103⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29578 ok29578)
