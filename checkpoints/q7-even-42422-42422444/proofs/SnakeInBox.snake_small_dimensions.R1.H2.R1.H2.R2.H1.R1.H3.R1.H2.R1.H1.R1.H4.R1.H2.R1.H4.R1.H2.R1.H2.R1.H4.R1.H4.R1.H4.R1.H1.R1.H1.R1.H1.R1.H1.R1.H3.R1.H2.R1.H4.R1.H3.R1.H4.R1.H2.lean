import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s37998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 7969930293024530235454) (lf 90117)) (node (lf 4362346527) (lf 954848888547082268) (lf 4362346527) (lf 4362346527)) (node (lf 1613893) (lf 1103486372645683226) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 7453376395475658784780) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3020038157) (lf 3539327) (lf 3020038157) (lf 3020038157)) (node (lf 7046733833) (lf 9371810775139363586092) (lf 7046733833) (lf 7046733833)) (node (lf 1495254454881517580) (lf 134706147819630) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 974899) (lf 8191102048734865047574) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 9328574516) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 1035944469373550646) (lf 12819226791) (lf 12819226791)) (node (lf 7986536471) (lf 6272613635771236352008) (lf 7986536471) (lf 7986536471)) (node (lf 16376365244) (lf 6494001599448057430048) (lf 16376365244) (lf 16376365244))) (node (node (lf 120407194837147) (lf 954868683179196480) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 9372063008604333998182) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585318751787155488) (lf 8191020978444014092300) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3211559) (lf 7674638259462424887334) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3490145) (lf 8560289163674697580624) (lf 1597575)) (node (lf 3422871587) (lf 8043618171436002656284) (lf 3422871587) (lf 3422871587)) (node (lf 15503843527) (lf 1103509462792863776) (lf 15503843527) (lf 15503843527)) (node (lf 16040878283) (lf 6272586620770541846548) (lf 16040878283) (lf 16040878283))) (node (node (lf 647215) (lf 85771235541020) (lf 647215) (lf 647215)) (node (lf 12550774955) (lf 102258474139700) (lf 12550774955) (lf 12550774955)) (node (lf 16040730831) (lf 1103496271471706186) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 8560181045397803286550) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 126450682724363) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 9150449853951027707962) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 7010510420318724866056) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 8560226086891635212320) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1144019866924613643) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 1103503963624030216) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876069) (lf 828747003226963980) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 8560145025396877279270) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 3557072901) (lf 9371927859933582409756) (lf 3557072901) (lf 3557072901)) (node (lf 14564237449) (lf 1103478676869480486) (lf 14564237449) (lf 14564237449)) (node (lf 1648378493358686254) (lf 6494001592850987663380) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7600842271574581133446) (lf 1116978478823964700) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532857727317475340) (lf 1026926274868150324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 680003) (lf 6051162634893771505672) (lf 680003) (lf 680003)) (node (lf 8523800679) (lf 828752501724708890) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805764233) (lf 119852807667723) (lf 10805764233) (lf 10805764233)) (node (lf 11437260579116744491030) (lf 8412670166292385923136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867162) (lf 855785093397463048) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244301) (lf 8560054952304818077732) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 1035947767908483083) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 1103509461450686476) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 855785096081817648) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 837764092583657516) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198019) (lf 1103490772168654896) (lf 13893198019) (lf 13893198019)) (node (lf 140203773452495) (lf 5903651740395191353366) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715081) (lf 981879282806915083) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 1117019159478976564) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 6272568599774962565128) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456441) (lf 855785094605422618) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302433935496) (lf 954865384912748602) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911276699) (lf 9371927890719907987540) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604059) (lf 8781650052977196253192) (lf 8523604059) (lf 8523604059)) (node (lf 3162395) (lf 8560181053094384680996) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1144039659006836836) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 747680009770287126) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 8781415867995595816972) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 999903583229689918) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 8560289153779092930622) (lf 155659)) (node (lf 10625612834976808796176) (lf 1116978477548339228) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295802051) (lf 1103496268250480666) (lf 14295802051) (lf 14295802051)) (node (lf 8121032807) (lf 7969903243938975268876) (lf 8121032807) (lf 8121032807))) (node (node (lf 95117487743109) (lf 102263641554955) (lf 95117487743109) (lf 95117487743109)) (node (lf 1333122667527831560) (lf 9150539918246993887276) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5436465223) (lf 1103500668712976446) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7969786155846221561878) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 105557411659787) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 1035947767908483126) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856315682838) (lf 6125057697579801018376) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 14093884496544902529086) (lf 7674593220167616217120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102815008776339) (lf 981890277923356683) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356211759) (lf 675614719150833672) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806307) (lf 6272568601973985820684) (lf 6778806307) (lf 6778806307)) (node (lf 3457321) (lf 855785095410728998) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3391845) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 7822284264148849655836) (lf 12013838499) (lf 12013838499)) (node (lf 15637995717) (lf 1103478676735262756) (lf 15637995717) (lf 15637995717)) (node (lf 15973761226) (lf 7674539170375017906196) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302673) (lf 954848891969896476) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 125351036895284) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1103509466014089296) (lf 14966972615) (lf 14966972615)) (node (lf 991349) (lf 6051252716781923729434) (lf 991349) (lf 991349))) (node (node (lf 954848892909928580) (lf 139647037456436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 9371900854828492554298) (lf 3959873587) (lf 3959873587)) (node (lf 12765696389844702937114) (lf 8191102041038283653128) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 1279038238836817932) (lf 1026937269984591883) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 1103466580496564236) (lf 140200551866527) (lf 140200551866527)) (node (lf 59930162274341) (lf 7674539165976971395084) (lf 59930162274341) (lf 59930162274341)) (node (lf 3473717) (lf 8191246172719034187814) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 9150620974244193681436) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077577) (lf 1103489671985922086) (lf 15638077577) (lf 15638077577)) (node (lf 1958119) (lf 8560036929110215540756) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 94561490010123) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 981901273039798324) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 7969624018563054534664) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 6272640667264605274138) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860617) (lf 125353654517814) (lf 14563860617) (lf 14563860617)) (node (lf 11437512784544503480342) (lf 8412697187890150195264) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 7674701293364533772296) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8560081973902582349860) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615939732) (lf 1144034161180262490) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389105) (lf 747678910258659348) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 6494001588452941152268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277119) (lf 7969849220534656024624) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122437) (lf 3391869) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 1026915279751790636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436432453) (lf 1103509463866605616) (lf 5436432453) (lf 5436432453)) (node (lf 16040730801) (lf 8191048005539336503318) (lf 16040730801) (lf 16040730801))) (node (node (lf 14027071633) (lf 1026915279751708683) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 981886979388424246) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 7674521149379438624776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933496) (lf 7969849208440028119066) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 972878685320429704) (lf 1026922976333217803) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 855787295844221082) (lf 9150621005030519259220) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610177917086) (lf 5903624713299868942348) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293467) (lf 8560262117887677497380) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 1144040758250029158) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 1103489670912180246) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 855785093665898508) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 999906881764573252) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 8191327255104513048646) (lf 1106053)) (node (lf 10805813393) (lf 954848888547098652) (lf 10805813393) (lf 10805813393)) (node (lf 14295801989) (lf 1103478676466827296) (lf 14295801989) (lf 14295801989)) (node (lf 15638257893) (lf 8191327223218675843084) (lf 15638257893) (lf 15638257893))) (node (node (lf 702640716170477700) (lf 774704906874748956) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90067113590792198824411146) (lf 9150566939844758159404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1103503967650562116) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 972878684648833046) (lf 2023669) (lf 2023669))) (node (node (lf 46732801122323) (lf 116557561364532) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 1117018059967332406) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 7010501413119470108680) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388927) (lf 8560081971703559094304) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6862900449933387776138) (lf 1026926277485690944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705591) (lf 1103473177297993736) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 8191029985643268849676) (lf 1876195) (lf 1876195)) (node (lf 3244331) (lf 936849888703545382) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3539301) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 9150449837458353291292) (lf 15235080355) (lf 15235080355)) (node (lf 14027382921) (lf 1103489671851704356) (lf 14027382921) (lf 14027382921)) (node (lf 130857051963562) (lf 828750302298767380) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 1026906486007955484) (lf 1433739) (lf 1433739)) (node (lf 59926403964965) (lf 864793387331960884) (lf 59926403964965) (lf 59926403964965)) (node (lf 663631) (lf 1103509466550960216) (lf 663631) (lf 663631)) (node (lf 2040053) (lf 7010483408616565243930) (lf 2040053) (lf 2040053))) (node (node (lf 3691241495) (lf 102258474139659) (lf 3691241495) (lf 3691241495)) (node (lf 12550824083) (lf 9371927876426256826426) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350171) (lf 7010528434717234380808) (lf 122610379350171) (lf 122610379350171)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 1117009263874179083) (lf 103914386186389) (lf 103914386186389)) (node (lf 9371810785588751483038) (lf 738667312957390860) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 107598678076771388835266596) (lf 8781343810401557757964) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 8560226090190170095654) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 13221798021) (lf 13221798021)) (node (lf 125355399856260) (lf 837764092583641132) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476048404616) (lf 972868787232243750) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 17114718439) (lf 936849887495585812) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 94567328563244) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 1144030862041055284) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 5903624711100845686792) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 6494019610548032061466) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942549) (lf 136347495350283) (lf 14563942549) (lf 14563942549)) (node (lf 34638576115739) (lf 8486529200181396406336) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 909828290805055524) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1035953265466703883) (lf 1302559) (lf 1302559)) (node (lf 106115557171361) (lf 1103492969312894996) (lf 106115557171361) (lf 106115557171361)) (node (lf 108203214782563847118798886) (lf 8191102043237306908684) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 8191246178216592326704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 3288653861) (lf 8412553061706957799468) (lf 3288653861) (lf 3288653861)) (node (lf 5033730061) (lf 134703731900490) (lf 5033730061) (lf 5033730061)) (node (lf 15973613744) (lf 6125057705276382412822) (lf 15973613744) (lf 15973613744))) (node (node (lf 1543675923) (lf 1035922481624170540) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1144016568389681206) (lf 7449600047) (lf 7449600047)) (node (lf 5973368855) (lf 5903651732698609958920) (lf 5973368855) (lf 5973368855)) (node (lf 1007707) (lf 8560262112390119358490) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 1035930178205564986) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 9150612001129799385178) (lf 12953559227) (lf 12953559227)) (node (lf 1144036915530023070) (lf 6493920523659648335884) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3440925) (lf 7010528451209908797478) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 1144050653250650123) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1103500666028621846) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 972878683977744396) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391821) (lf 936859785516154954) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 8191327257303536304202) (lf 1597573)) (node (lf 864779649745649808) (lf 1116978477548355612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 1103496268653133856) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 5682272796012252938260) (lf 16712016101) (lf 16712016101))) (node (node (lf 253969) (lf 85765396856843) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 9371972904725949218860) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1103500669249847366) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 8191210135125922136086) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 125353386082356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879686289) (lf 1144050653250650166) (lf 11879686289) (lf 11879686289)) (node (lf 1777877) (lf 8560027915313891016712) (lf 1777877) (lf 1777877)) (node (lf 140204243271870) (lf 8191210140623480274976) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1286173) (lf 1116998269764829248) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 1103486371437723656) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363)) (node (lf 3391789) (lf 1071957877524906022) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 9150539909450900865052) (lf 1351717) (lf 1351717)) (node (lf 14564335813) (lf 1103500666968145956) (lf 14564335813) (lf 14564335813)) (node (lf 1957999) (lf 7969714097152671875092) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 1695879) (lf 1695879)) (node (lf 59926403915789) (lf 1116994970222805044) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1103512766159634536) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 7969714100451206758426) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805764245) (lf 116557292929078) (lf 10805764245) (lf 10805764245)) (node (lf 11363716796102272647188) (lf 9150620990736868098106) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066907) (lf 7674638242969750470664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 8781397866791225835556) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638229) (lf 1026940570868416602) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 1103489670241091596) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099005867797004484) (lf 7010483400919983849484) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3359035) (lf 8560289140584953397286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 6912532515) (lf 1026915279751774252) (lf 6912532515) (lf 6912532515)) (node (lf 1663051) (lf 1044926381270302758) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 8560181044298291658772) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 954857688062918700) (lf 9731940489) (lf 9731940489)) (node (lf 846771849111306380) (lf 1144034160575987764) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544308436063486623764) (lf 7674512142180183867400) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583272) (lf 8191120065332397817882) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416458889) (lf 864793392096739386) (lf 12416458889) (lf 12416458889)) (node (lf 11585104751532957843482) (lf 9371981922920320254016) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040479) (lf 8560226073697495678984) (lf 1040479) (lf 1040479)) (node (lf 3162391) (lf 1044936279626416164) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 1117018061242564708) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305118368) (lf 1103509461987557396) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608643271) (lf 7305676342096147333132) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 8560262124484747264048) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 7046832167) (lf 7822284272944942678060) (lf 7046832167) (lf 7046832167)) (node (lf 7315431437) (lf 134705074077790) (lf 7315431437) (lf 7315431437)) (node (lf 958515) (lf 828753600967917590) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 1144008871808172043) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1035933474257109046) (lf 16040468655) (lf 16040468655)) (node (lf 6376022087) (lf 6493947543058389352456) (lf 6376022087) (lf 6376022087)) (node (lf 208915397509228) (lf 828752502127362080) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 85232590957989897477251082) (lf 1144016568994218042) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 9372063002007264231514) (lf 12953559197) (lf 12953559197)) (node (lf 5973352481) (lf 7305577262904345001996) (lf 5973352481) (lf 5973352481)) (node (lf 3178785) (lf 8560054953404329705510) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 8486276978811053899804) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 747682208793542682) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 7453340366678639755276) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375445) (lf 7969885257028256448574) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 8191291221909447508030) (lf 155653)) (node (lf 2214830097) (lf 981870486713958428) (lf 2214830097) (lf 2214830097)) (node (lf 6778560579) (lf 1103489671180615706) (lf 6778560579) (lf 6778560579)) (node (lf 1908841) (lf 8191246158425383026700) (lf 1908841) (lf 1908841))) (node (node (lf 3020005381) (lf 85770966892555) (lf 3020005381) (lf 3020005381)) (node (lf 7046832137) (lf 8043735273822407524396) (lf 7046832137) (lf 7046832137)) (node (lf 1495254455284170764) (lf 1103489673596534846) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 1007715) (lf 8560036930209727168534) (lf 1007715) (lf 1007715))) (node (node (lf 12013723795) (lf 102263641554996) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 1117009263874179126) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781190) (lf 6493974564656153624584) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2089087) (lf 828753601639006240) (lf 2089087) (lf 2089087))) (node (node (lf 102814874558611) (lf 954868679756480523) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 134701181263908) (lf 35738356244527) (lf 35738356244527)) (node (lf 193519952724000) (lf 8559955859918876213260) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227943) (lf 7969786164642314584102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3514795) (lf 8560289168072744091736) (lf 1204363)) (node (lf 6644097059) (lf 8412553052910864777244) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 1103473179177041956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 828747003763834900) (lf 16040878251) (lf 16040878251))) (node (node (lf 81605370723245044590002182) (lf 837755296490422283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550791339) (lf 105557411676212) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 1103509465611436106) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 8191327228716233981974) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 136348502523956) (lf 14295474325) (lf 14295474325)) (node (lf 3959857203) (lf 8043735281518988918842) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 7305658325498614562824) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 8560262115688654241824) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 981901276059746388) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200686117039) (lf 1103509461182251016) (lf 140200686117039) (lf 140200686117039)) (node (lf 59930162520101) (lf 7010456379322219577356) (lf 59930162520101) (lf 59930162520101)) (node (lf 3375413) (lf 7305793449980110340134) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 6778429477) (lf 8486529180390187106332) (lf 6778429477) (lf 6778429477)) (node (lf 15637979273) (lf 101166210785318) (lf 15637979273) (lf 15637979273)) (node (lf 1648386740299874350) (lf 828753600833699860) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187857) (lf 1144000076319801372) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786243596) (lf 1035933474257109044) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 679955) (lf 6124949611188743929864) (lf 679955) (lf 679955)) (node (lf 1040503) (lf 7010501423015074758682) (lf 1040503) (lf 1040503))) (node (node (lf 12416458903) (lf 119856096297014) (lf 12416458903) (lf 12416458903)) (node (lf 11437512784544503578662) (lf 8486457142587358347328) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 891813890416492552) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260685) (lf 828759099465662500) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 1117012563415990362) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421881) (lf 1103466581033435156) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273482311) (lf 828752500785184780) (lf 57731273482311) (lf 57731273482311)) (node (lf 3522875) (lf 972878686393663536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 864785690750533676) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 1103496269726875696) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452463) (lf 6051225692985136201750) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456905) (lf 981879286095626284) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 1144040757645852724) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 6493929528659879837704) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775325369) (lf 972878684917268506) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 972865490509791368) (lf 981886982408585274) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015911211163) (lf 8486529211176512684116) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 8781695088973470040072) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 8191291207615796346916) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1117019160485757030) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1103478675795738646) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 7010555458514021908492) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 1044939579503476798) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3490135) (lf 8560181070686570725444) (lf 286739)) (node (lf 10805829789) (lf 1144000075715215388) (lf 10805829789) (lf 10805829789)) (node (lf 15369543875) (lf 1103500666297057306) (lf 15369543875) (lf 15369543875)) (node (lf 8121032805) (lf 8191264172823892541452) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293082253) (lf 126452897726475) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 9371900847131911159852) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1103509464806129726) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 8191147084731138834454) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 105562444922932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 1117012562409111606) (lf 4362477585) (lf 4362477585)) (node (lf 12618104422855913029654) (lf 6272631650169745866760) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 14093884496544902398014) (lf 7969741125347505913888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 120407194820755) (lf 1026926274868150279) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 1103469878763061256) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 828744804203675660) (lf 6913024067) (lf 6913024067)) (node (lf 3522857) (lf 882806693175001126) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3424613) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 8043645193033766928412) (lf 15235063971) (lf 15235063971)) (node (lf 13356277897) (lf 134702523777060) (lf 13356277897) (lf 13356277897)) (node (lf 15973761194) (lf 7969687075554907602964) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433745) (lf 954848888546885643) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 126450682740788) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1103512764549021776) (lf 16040714439) (lf 16040714439)) (node (lf 958565) (lf 6125039693076896153626) (lf 958565) (lf 958565))) (node (node (lf 1237015) (lf 139646432870411) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 8412697184591615311930) (lf 3691405347) (lf 3691405347)) (node (lf 12765696388194831515674) (lf 8560036922513145774088) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305586188) (lf 1035944471588290644) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144299262110) (lf 1103469879031496716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304280644) (lf 7969687071156861091852) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 8560181054193896308774) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (node (lf 94569074278532) (lf 9371981903129110954012) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638143113) (lf 1103490771497566246) (lf 15638143113) (lf 15638143113)) (node (lf 2089199) (lf 8781397857995132813332) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 94567328546860) (lf 5435957261) (lf 5435957261)) (node (lf 103915460059301) (lf 1026937269984591924) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 8190984947447971807240) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 828753601236353050) (lf 974903) (lf 974903))) (node (node (lf 14564139159) (lf 126452897726518) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 8486484164185122619456) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 7969849198544423469064) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 855785095276511268) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939724) (lf 1144034160575987723) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389089) (lf 134702523645972) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808365639) (lf 828753600296828940) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309887) (lf 8560145030894435418160) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (node (lf 126455045701766) (lf 1116987273641377836) (lf 126455045701766) (lf 126455045701766)) (node (lf 7315529803) (lf 134702926594110) (lf 7315529803) (lf 7315529803)) (node (lf 15638077617) (lf 7305631311597431685142) (lf 15638077617) (lf 15638077617))) (node (node (lf 14027202705) (lf 1026915282369413164) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 1026922976333217846) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 7969669054559328321544) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 8191210137324945391642) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 972878685320413320) (lf 1026922978950807610) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 855787295844155546) (lf 9371981933915436531796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 139652943790238) (lf 6051198665889813790732) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326235) (lf 8560289139485441769508) (lf 3326235) (lf 3326235))) (node (node (lf 12819112095) (lf 1144040757645852683) (lf 12819112095) (lf 12819112095)) (node (lf 6644359235) (lf 1103490770423824406) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526567) (lf 882806691430170636) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 972886383511928902) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 8560262136579375169606) (lf 1138821)) (node (lf 12953329821) (lf 981870486713974812) (lf 12953329821) (lf 12953329821)) (node (lf 15369543813) (lf 134702523744288) (lf 15369543813) (lf 15369543813)) (node (lf 16712016103) (lf 8560262104693537964044) (lf 16712016103) (lf 16712016103))) (node (node (lf 774698310208405636) (lf 774704900767711243) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10994466657705893576714) (lf 9371927868729675431980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 1103509465208782916) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 999900282413105174) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 119855827861556) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 1144039658134208566) (lf 12953460911) (lf 12953460911)) (node (lf 991321) (lf 7674584199774221926408) (lf 991321) (lf 991321)) (node (lf 140204310257855) (lf 891813892027105312) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8043492070650799079562) (lf 1035933476472012864) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705567) (lf 747672313188892680) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369789635) (lf 8559964867118130970636) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 972878685722574886) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3359079) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 9371810766343270563868) (lf 12013887651) (lf 12013887651)) (node (lf 15638143175) (lf 1103490771363348516) (lf 15638143175) (lf 15638143175)) (node (lf 893029) (lf 7010483405318030360596) (lf 893029) (lf 893029))) (node (node (lf 1695883) (lf 1026906483658555403) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 954865381221548084) (lf 26941055082509) (lf 26941055082509)) (node (lf 663569) (lf 1044953869060997208) (lf 663569) (lf 663569)) (node (lf 2007269) (lf 7305631313796454940698) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 102263909990454) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102266595197074) (lf 8486529196882861523002) (lf 102266595197074) (lf 102266595197074)) (node (lf 121510733439179) (lf 828759097586614280) (lf 121510733439179) (lf 121510733439179)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186381) (lf 1117009265149542484) (lf 103914386186381) (lf 103914386186381)) (node (lf 1144019871287591070) (lf 134702523580428) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 107598678076773038304034852) (lf 6125039685380314759180) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424567) (lf 8191327237512327004198) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874094915720) (lf 1103503965637296166) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040911055) (lf 999900282278887444) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 837764092583575563) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580123812) (lf 1026940568519524404) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 46734814781461) (lf 6051198663690790535176) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654621749478) (lf 7305676349792728727578) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 12416360585) (lf 136348770959414) (lf 12416360585) (lf 12416360585)) (node (lf 34638576050203) (lf 9150611986836148224064) (lf 34638576050203) (lf 34638576050203)) (node (lf 778331) (lf 8560181037701221892104) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 936849888569327652) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 1035953267949748324) (lf 2214846491) (lf 2214846491)) (node (lf 106115557105825) (lf 1103496267847827476) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214755541699262988326) (lf 8560036924712169029644) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440961) (lf 8560181059691454447664) (lf 3440961) (lf 3440961)))) (node (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 2617548809) (lf 8486340038001930223660) (lf 2617548809) (lf 2617548809)) (node (lf 7315529797) (lf 134704134553680) (lf 7315529797) (lf 7315529797)) (node (lf 130857454665904) (lf 6272631657866327261206) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1812111379) (lf 1116987273641295883) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 954868679756480566) (lf 11879702699) (lf 11879702699)) (node (lf 6376071239) (lf 6051225685288554807304) (lf 6376071239) (lf 6376071239)) (node (lf 1007675) (lf 6125057710773940551712) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 1116994971229945914) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 9371972930014716657754) (lf 12685107373) (lf 12685107373)) (node (lf 6376071249) (lf 828743704692031500) (lf 6376071249) (lf 6376071249)) (node (lf 3473693) (lf 7453250308979743342630) (lf 3473693) (lf 3473693))) (node (node (lf 14966579355) (lf 1144050654123114616) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1103503964563554326) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 999900281742016524) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457357) (lf 999910180299456586) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 8560262138778398425162) (lf 1138823)) (node (lf 1335331) (lf 1144000075715231772) (lf 1335331) (lf 1335331)) (node (lf 6912794691) (lf 1103500666699710496) (lf 6912794691) (lf 6912794691)) (node (lf 1908965) (lf 8191029990041315360788) (lf 1908965) (lf 1908965))) (node (node (lf 385041) (lf 85771235524636) (lf 385041) (lf 385041)) (node (lf 11745468587) (lf 9150620983040286703660) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 1103503967784779846) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8560145016600784257046) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 125351036878859) (lf 10537312403) (lf 10537312403)) (node (lf 12953460881) (lf 7822284280641524072506) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 6272640657369000624136) (lf 16711885013) (lf 16711885013)) (node (lf 140204243140798) (lf 8560145022098342395936) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888236565) (lf 1116998268757737483) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 1103490769484300296) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (node (lf 3440941) (lf 7305766428382346068006) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 3557072931) (lf 9371900838335818137628) (lf 3557072931) (lf 3557072931)) (node (lf 15638077637) (lf 1103503965503078436) (lf 15638077637) (lf 15638077637)) (node (lf 69826438291535) (lf 8191075026037589147668) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 1035913685531148316) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 1144016568389681204) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 696403) (lf 5460866824533992112136) (lf 696403) (lf 696403)) (node (lf 8121147495) (lf 6125057707475405668378) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659209) (lf 116553870131211) (lf 10134659209) (lf 10134659209)) (node (lf 1387172460461588500) (lf 9371981919621785370682) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 7969786148149640167432) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 6494019616045590200356) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682645) (lf 1026940568519524363) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926223028272) (lf 1103492968776024076) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099005867797004452) (lf 7305631306099873546252) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391803) (lf 8781650069469870669862) (lf 3391803) (lf 3391803)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 3691372583) (lf 1035922479140732972) (lf 3691372583) (lf 3691372583)) (node (lf 6107553867) (lf 134702523826218) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 7674755343157132083220) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580074636) (lf 1035953265466703924) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544308434414017740820) (lf 8191020976244990836744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693419988264583256) (lf 8560054946807259938842) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563942537) (lf 864793387331960843) (lf 14563942537) (lf 14563942537)) (node (lf 11585104749883086422042) (lf 9372062987713613070400) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778271) (lf 8191327221019652587528) (lf 778271) (lf 778271)) (node (lf 3227927) (lf 1071957877390688292) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1144039658134208519) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 1103512760522489876) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108608643239) (lf 7453250294686092181516) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 8560289146082511536176) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 7046750217) (lf 8412580083304722071596) (lf 7046750217) (lf 7046750217)) (node (lf 1495254455284219972) (lf 122058139721822) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1007735) (lf 7010510428015306260502) (lf 1007735) (lf 1007735))) (node (node (lf 10403094675) (lf 1144008872681259052) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 1116998268757737526) (lf 11745452199) (lf 11745452199)) (node (lf 6376022039) (lf 7969687068957837836296) (lf 6376022039) (lf 6376022039)) (node (lf 2007261) (lf 7453223284083444187168) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 1144016568389681163) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 9150621013826612281444) (lf 12684992669) (lf 12684992669)) (node (lf 193520355442768) (lf 7453151215494289850380) (lf 193520355442768) (lf 193520355442768)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 9150359765465805717532) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 1103475377529241626) (lf 14161633475) (lf 14161633475)) (node (lf 8781695141208057757862) (lf 7969849200743446724620) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391829) (lf 8191246185913173721150) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 8191327250706466537534) (lf 286725)) (node (lf 4362346525) (lf 1026906483658752028) (lf 4362346525) (lf 4362346525)) (node (lf 6778691653) (lf 1103492969715548186) (lf 6778691653) (lf 6778691653)) (node (lf 66527500755045) (lf 8560181039900245147660) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3020136461) (lf 9060122635) (lf 3020136461) (lf 3020136461)) (node (lf 1333122667527847972) (lf 8412670155297269645356) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1695823) (lf 1103490773108179006) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 7010555464011580047382) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 102258474123275) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 1144030862041055286) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856315781142) (lf 8191075019440519381000) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 69826438225983) (lf 7010510433512864399392) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407060603027) (lf 954868683447631936) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 1103463281693196296) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8191147093527231856678) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3539297) (lf 8781695136252470034526) (lf 1335435)) (node (lf 11208532131) (lf 9150422815860589019164) (lf 11208532131) (lf 11208532131)) (node (lf 14027382981) (lf 747687706351681572) (lf 14027382981) (lf 14027382981)) (node (lf 16040681643) (lf 7010456383720266088468) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187979) (lf 864776899422322716) (lf 1187979) (lf 1187979)) (node (lf 12550758563) (lf 116553870131252) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 1103500669920936016) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 8560262110191096102934) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295408773) (lf 136347495333899) (lf 14295408773) (lf 14295408773)) (node (lf 3557187619) (lf 8412670162993851039802) (lf 3557187619) (lf 3557187619)) (node (lf 12765696389844703002698) (lf 7674593206973476683784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260675) (lf 8560289137286418513952) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635348) (lf 981901273039798283) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 140200686117023) (lf 1103463281961631756) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531981545509) (lf 7305604284502109274124) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391797) (lf 8191237165519779430438) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 9150611967044938924060) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143185) (lf 134702523793446) (lf 15638143185) (lf 15638143185)) (node (lf 13503584176538181550126) (lf 7305658332095684329492) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 1144000075715018763) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 1116998268757737524) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 6272523563778688778248) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 7674584209669826576410) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563942551) (lf 125353386082358) (lf 14563942551) (lf 14563942551)) (node (lf 11437512784544503578646) (lf 9150539929242110165056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 972878683709308936) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 7010555471708161441828) (lf 3293453) (lf 3293453))) (node (node (lf 6936696433977169445004) (lf 1117012562409111563) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421873) (lf 1103469879568367636) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 7010501415318493364236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 1044936280431722544) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 954857684640120876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 1103500667773452336) (lf 14698504387) (lf 14698504387)) (node (lf 16040927441) (lf 828747003898052630) (lf 16040927441) (lf 16040927441))) (node (node (lf 14026940553) (lf 1026915279751708679) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 1144050653250650164) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 828744803935240200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136904835801273) (lf 999900282681540634) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320429716) (lf 981886979388424203) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 102816351084699) (lf 9150611997831264501844) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612319) (lf 5534689831825006821388) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 8560226089090658467876) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 1117019159478976523) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 134702523662358) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288167) (lf 7969786150348663422988) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227975) (lf 909834889216999492) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 8560262135479863541828) (lf 548883)) (node (lf 106113677910173) (lf 837755296490635292) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 1103509462390210586) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257893) (lf 8560199054298754662412) (lf 15638257893) (lf 15638257893))) (node (node (lf 95118293049477) (lf 136348770959367) (lf 95118293049477) (lf 95118293049477)) (node (lf 32438747504683) (lf 8412697176895033917484) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1103496271069052996) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 855785094336987158) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 116557292929076) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 1144034160575987766) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (node (lf 14093884496544365527102) (lf 8191102054232423186464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073901723) (lf 1026926277217255488) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956063) (lf 720650715424620552) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913024035) (lf 7010438364923710062604) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 891813892429758502) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 8412580074508629049372) (lf 11476983971) (lf 11476983971)) (node (lf 14564335815) (lf 101166076616740) (lf 14564335815) (lf 14564335815)) (node (lf 15973564586) (lf 6125039689778361270292) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695889) (lf 954848892238331932) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 136347495350324) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 999917872384557144) (lf 16040845519) (lf 16040845519)) (node (lf 958549) (lf 6272613645666841002010) (lf 958549) (lf 958549))) (node (node (lf 2080563219) (lf 139647305891892) (lf 2080563219) (lf 2080563219)) (node (lf 3959840787) (lf 8486484160886587736122) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350227) (lf 8781397851398063046664) (lf 122610379350227) (lf 122610379350227)) (node (lf 3449251) (lf 7010510435711887654948) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 1035944469373550603) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287689390) (lf 720652914447876108) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 107598678076773038304280612) (lf 8191048000041778364428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 7969903258232626429990) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642914) (lf 9372062967922403770396) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874766020804) (lf 1103496269055787046) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1958095) (lf 8560081965106489327636) (lf 1958095) (lf 1958095))) (node (node (lf 2214731785) (lf 94567060127788) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 1035944469373550644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8559919828922833928200) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 7969741122048971030554) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805747849) (lf 126450682740747) (lf 10805747849) (lf 10805747849)) (node (lf 16644571321) (lf 9150566950839874437184) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 8191210127429340741640) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 882806693040783396) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 1144034161448697946) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 1103486372243030036) (lf 106115691323553) (lf 106115691323553)) (node (lf 56631493189671) (lf 7453232280287582666764) (lf 56631493189671) (lf 56631493189671)) (node (lf 3350935) (lf 7305793455477668479024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 126455515504774) (lf 1144008871808253996) (lf 126455515504774) (lf 126455515504774)) (node (lf 5436432397) (lf 134703329247300) (lf 5436432397) (lf 5436432397)) (node (lf 15973810384) (lf 7969714098252183502870) (lf 15973810384) (lf 15973810384))) (node (node (lf 7674638256168252833928) (lf 1035922481355735084) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 1035930175722176566) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 8191029983444245594120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1121530463204868280) (lf 8560145018799807512602) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1269787) (lf 1035930177937129530) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 9372062998708729348180) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144036915530023070) (lf 6124985642184786214924) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375389) (lf 6494019617145101828134) (lf 3375389) (lf 3375389))) (node (node (lf 14966595743) (lf 1144050653250650119) (lf 14966595743) (lf 14966595743)) (node (lf 97322144410151951708749891) (lf 1103492969447112726) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 127008828350631) (lf 909828289194442764) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 999907981276201030) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 8560289158177139441734) (lf 1204357)) (node (lf 106113677893777) (lf 1026906483658768412) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 1103486373048336416) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908967) (lf 8781650055176219508748) (lf 1908967) (lf 1908967))) (node (node (lf 774704907479523466) (lf 774704907143184412) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 10994520702001000833034) (lf 8486529189186280128556) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989319) (lf 1103512763743715396) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7305766419586253045782) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122309) (lf 119852807651339) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 1117019159478976566) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901717) (lf 7969732104954111623176) (lf 8120901717) (lf 8120901717)) (node (lf 140203773386943) (lf 7674701306558673305632) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043618171440365453450) (lf 1035933474257109003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96111964126363120197550110) (lf 1103478674856214536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 8781325796003048243212) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 999900283486847014) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3408231) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 1103492970386636836) (lf 14564253833) (lf 14564253833)) (node (lf 7315693613) (lf 7305631310497920057364) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302663) (lf 1026906486276390940) (lf 1302663) (lf 1302663)) (node (lf 59926672416805) (lf 1026922976333217844) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712335) (lf 1103512765085892696) (lf 1712335) (lf 1712335)) (node (lf 2007253) (lf 7453205266386399789082) (lf 2007253) (lf 2007253))) (node (node (lf 10671546515) (lf 105562176487478) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460461703204) (lf 9150611983537613340730) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510733373595) (lf 7010555456314998652936) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178761) (lf 8191102056431446442020) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 1144030862645379156) (lf 121506572230797) (lf 121506572230797)) (node (lf 1144019321196232862) (lf 101164466003980) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 125909316706469) (lf 6272613637970259607564) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473719) (lf 8560262118987189125158) (lf 3473719) (lf 3473719)))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 125355869642884) (lf 954857684640104492) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874766020744) (lf 999890384996515878) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040911023) (lf 8191237155624174780436) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 837764098019508268) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 1035947767908483124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 6124985639985762959368) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929))) (node (node (lf 14563844233) (lf 139647037456438) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957909034) (lf 9371972915721065496640) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604059) (lf 8781541966586139164680) (lf 8523604059) (lf 8523604059)) (node (lf 3195157) (lf 972878685588357156) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1117018060974129252) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1103500665894404116) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563847118569510) (lf 828755799320117260) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473729) (lf 7969903263730184568880) (lf 3473729) (lf 3473729)))) (node (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 7046750245) (lf 9150422824656682041388) (lf 7046750245) (lf 7046750245)) (node (lf 5436383245) (lf 134704671424600) (lf 5436383245) (lf 5436383245)) (node (lf 15570960560) (lf 8191093041535610290198) (lf 15570960560) (lf 15570960560))) (node (node (lf 1812127763) (lf 1116987274916986924) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 981890277923356726) (lf 11879702695) (lf 11879702695)) (node (lf 6376071191) (lf 6125012661583527231496) (lf 6376071191) (lf 6376071191)) (node (lf 1007725) (lf 6272631663363885400096) (lf 1007725) (lf 1007725))) (node (node (lf 85231410240267290920763402) (lf 1116994970222805003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 9150621008329054142554) (lf 12685107357) (lf 12685107357)) (node (lf 6376071201) (lf 7010429357724455305228) (lf 6376071201) (lf 6376071201)) (node (lf 3490077) (lf 7674611237864660615206) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 774704901304713244) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1103509462121775126) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 1044936278015803404) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 999917876880851032) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 8191327260602071187536) (lf 1204359)) (node (lf 2885984291) (lf 7084387479601361141788) (lf 2885984291) (lf 2885984291)) (node (lf 6912860231) (lf 972865488697360416) (lf 6912860231) (lf 6912860231)) (node (lf 16712016101) (lf 8559964871516177481748) (lf 16712016101) (lf 16712016101))) (node (node (lf 647185) (lf 85770967105564) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 9371981911925203976236) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1044943973053694022) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 8560172038198548529174) (lf 2023603) (lf 2023603))) (node (node (lf 14295408787) (lf 125353654517812) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544912) (lf 8412580091001303466042) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2040025) (lf 6494001586253917896712) (lf 2040025) (lf 2040025)) (node (lf 140203706269886) (lf 7969885240535582031904) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888236557) (lf 1116998270033264704) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405487) (lf 1103496267042521096) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 7969849215037097885734) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3260783) (lf 4630683653) (lf 4630683653)) (node (lf 3557138469) (lf 8412697168098940895260) (lf 3557138469) (lf 3557138469)) (node (lf 14027366537) (lf 1103509463061299236) (lf 14027366537) (lf 14027366537)) (node (lf 69826438291503) (lf 6125057704176870785044) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695903) (lf 1116978478555529244) (lf 1695903) (lf 1695903)) (node (lf 11068532859376786292772) (lf 954868679756480564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 5682227753418909384712) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 6272631660065350516762) (lf 991351) (lf 991351))) (node (node (lf 12416376981) (lf 116557561364534) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680279) (lf 9372062984415078187066) (lf 34638307680279) (lf 34638307680279)) (node (lf 120410684874907) (lf 8191147077034557440008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 828755800930730020) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638221) (lf 1026940571136852058) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 1103496267310956556) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099004218327990436) (lf 7674566187574735667212) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 972878685991010346) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 1116987273641361452) (lf 6912598055) (lf 6912598055)) (node (lf 6107521091) (lf 134702523875376) (lf 6107521091) (lf 6107521091)) (node (lf 17114718415) (lf 8191327227616722354196) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 1117018059967332404) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 8559955857719852957704) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693419988130267224) (lf 8781415875692177211418) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14564139169) (lf 954865384644313146) (lf 14564139169) (lf 14564139169)) (node (lf 105016045559979) (lf 8412697198885266473044) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523604047) (lf 8560262102494514708488) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 8560145024297365651492) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 1144039658738401380) (lf 4228112411) (lf 4228112411)) (node (lf 869298094524989600) (lf 1103469879702585366) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805726957799) (lf 7969759128750899150860) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457347) (lf 891817192172601406) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 3288637449) (lf 8486367059599694495788) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061718728716) (lf 134705745166440) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 974947) (lf 7305658333195195957270) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 9060139060) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 981901273039798326) (lf 12819226795) (lf 12819226795)) (node (lf 5570617367) (lf 6051252706886319079432) (lf 5570617367) (lf 5570617367)) (node (lf 2007229) (lf 8191093047033168429088) (lf 2007229) (lf 2007229))) (node (node (lf 87421711769747) (lf 1144016569262653498) (lf 87421711769747) (lf 87421711769747)) (node (lf 864795044787617948) (lf 9371981942711529554020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 193520355442720) (lf 7674512144379207122956) (lf 193520355442720) (lf 193520355442720)) (node (lf 3244321) (lf 7010555472807673069606) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 9371720694350722990108) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 765696607303057434) (lf 15235375299) (lf 15235375299)) (node (lf 9076843046387410583718) (lf 8191210129628363997196) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424597) (lf 8560181067388035842110) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3408215) (lf 8560262132181328658494) (lf 548869)) (node (lf 4362346513) (lf 1035913683047710748) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 909811795379175450) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274597) (lf 8781541968785162420236) (lf 7047274597) (lf 7047274597))) (node (node (lf 80999653353768227677749252) (lf 9060139019) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1333122667527847944) (lf 8486457131592242069548) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436465227) (lf 1103496270666399806) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 7305703369191469744150) (lf 1007667) (lf 1007667))) (node (node (lf 12013756563) (lf 105562176487476) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 1026940568519524406) (lf 1450033) (lf 1450033)) (node (lf 12618104419557378146326) (lf 8560009900915381501960) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 14093884496544902529118) (lf 7305658338692754096160) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120409073885339) (lf 981890280943468608) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 1103464381204840456) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 5682272791614206427148) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3375461) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 9371783744745506291740) (lf 11476967587) (lf 11476967587)) (node (lf 14564253893) (lf 1103475378200330276) (lf 14564253893) (lf 14564253893)) (node (lf 15235375275) (lf 7305604288900155785236) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187975) (lf 864776894657298443) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 119852807667764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 1103503968455868496) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 8560289131788860375062) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 136348770959412) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 9150539925943575281722) (lf 3557187603) (lf 3557187603)) (node (lf 12765696389844703002650) (lf 7969741112153366380552) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3285391) (lf 6272640672762163413028) (lf 3285391) (lf 3285391))) (node (node (lf 1279039888305635340) (lf 1026937272333533268) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 140200551866543) (lf 1103464381473275916) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 7453178237092054122508) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 7969885243834116915238) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 9371972895929856196636) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564335753) (lf 101166210834470) (lf 14564335753) (lf 14564335753)) (node (lf 13503584176538181550126) (lf 8191102047635353419796) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 2214731789) (lf 1144000076588236828) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 1144019866924613684) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916739) (lf 6493884492663606050824) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 8560027925209495666714) (lf 974951) (lf 974951))) (node (node (lf 12416376969) (lf 125351036895243) (lf 12416376969) (lf 12416376969)) (node (lf 11437512780695877238806) (lf 9371900858127027437632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 1044936277747367944) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7969786163542802956324) (lf 3162383) (lf 3162383))) (node (node (lf 8117288054694580748428) (lf 1117012563684425818) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421857) (lf 1103472078591655956) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616103) (lf 6272640659568023879692) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244351) (lf 7305766433879904206896) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1188959098322862084) (lf 3375485) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95668720124038) (lf 981879282806997036) (lf 95668720124038) (lf 95668720124038)) (node (lf 981897982089117834) (lf 1103503966308384816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927409) (lf 7010456384819777716246) (lf 16040927409) (lf 16040927409))) (node (node (lf 11879587985) (lf 1026915282100977708) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 954865381221548086) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 7305586267904576503816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121531563521933528) (lf 7453340374375221149722) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972878684649324680) (lf 981886982677020730) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 855787295844221098) (lf 9371972926716181774420) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 139652943790286) (lf 5682263784414951669772) (lf 139652943790286) (lf 139652943790286)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 1117019160754192486) (lf 10805829787) (lf 10805829787)) (node (lf 6644342851) (lf 1103486372377247766) (lf 6644342851) (lf 6644342851)) (node (lf 128108608413863) (lf 8560081960708442816524) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260743) (lf 936856486981271620) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 8191291226307494019142) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 864776894657511452) (lf 12953329823) (lf 12953329823)) (node (lf 15369674949) (lf 1103472079396962336) (lf 15369674949) (lf 15369674949)) (node (lf 136904835916005) (lf 8781559983183671934988) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6346382602072256233604) (lf 136348502523915) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438613270563) (lf 8486484153190006341676) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 1103500669115629636) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 891813891356016662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190509587) (lf 116553870114827) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783085) (lf 1035953265466703926) (lf 106114751783085) (lf 106114751783085)) (node (lf 729173) (lf 828752500516749320) (lf 729173) (lf 729173)) (node (lf 140204310388959) (lf 8560036935707285307424) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073868947) (lf 1026926274868150283) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148527) (lf 1103472077786349576) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 7453160222693544607756) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 909828290939273254) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 8486367050803601473564) (lf 12013854883) (lf 12013854883)) (node (lf 15638077639) (lf 1103486373316771876) (lf 15638077639) (lf 15638077639)) (node (lf 15168258218) (lf 6272613642368306118676) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302667) (lf 981870486713761803) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 139646432886836) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1103503968992739416) (lf 1712209) (lf 1712209)) (node (lf 958517) (lf 828750302701420570) (lf 958517) (lf 958517))) (node (node (lf 3691175955) (lf 102263641554998) (lf 3691175955) (lf 3691175955)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350219) (lf 6494019600652427411464) (lf 122610379350219) (lf 122610379350219)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 86322065875085) (lf 1117009264881107028) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287689374) (lf 1103472078054785036) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 107598678058756990325784612) (lf 8559982881516640485388) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 8191291208715307974694) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 94561624293420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882010476680) (lf 1103500667102363686) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1958063) (lf 855785094202769428) (lf 1958063) (lf 1958063))) (node (node (lf 3288473609) (lf 94561624227851) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511141) (lf 1117009263874179124) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 5682263782215928414216) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712130791) (lf 8191102050933888303130) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 136348502523958) (lf 12416458901) (lf 12416458901)) (node (lf 1531963) (lf 9371927879724791709760) (lf 1531963) (lf 1531963)) (node (lf 121510666338460) (lf 8560145008904202862600) (lf 121510666338460) (lf 121510666338460)) (node (lf 3293455) (lf 891813892295540772) (lf 3293455) (lf 3293455))) (node (node (lf 8117414157133615890572) (lf 1035953267681312868) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171377) (lf 1103489670777962516) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 7969741114352389636108) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 7969885249331675054128) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 1035923583015338118) (lf 7084387488397454164012) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315480645) (lf 134703463465030) (lf 7315480645) (lf 7315480645)) (node (lf 15973810352) (lf 8191075027137100775446) (lf 15973810352) (lf 15973810352))) (node (node (lf 1204243) (lf 1035922479140667403) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1116994970222805046) (lf 7449468967) (lf 7449468967)) (node (lf 5973368903) (lf 8559964864919107715080) (lf 5973368903) (lf 5973368903)) (node (lf 1040507) (lf 8191327230915257237530) (lf 1040507) (lf 1040507))) (node (node (lf 50031738724379) (lf 1035930175722176523) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 8486529214475047567450) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139652943691934) (lf 6272559594774731063308) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773))) (node (node (lf 10671579287) (lf 1144050653854679160) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1103496267982045206) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 936849886958714892) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342667) (lf 1071965575314260038) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 8781650087062056714310) (lf 1335429)) (node (lf 12953329809) (lf 1035913683047727132) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 1103489671583268896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712016103) (lf 8781695091172493295628) (lf 16712016103) (lf 16712016103))) (node (node (lf 774704907278172292) (lf 85770967089180) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 10994520702000933650442) (lf 9150611975841031946284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731143) (lf 1103496271203270726) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 7969849206241004863510) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931262867980292) (lf 119856096297012) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460909) (lf 1144040757645852726) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 8191093033839028895752) (lf 16711885013) (lf 16711885013)) (node (lf 140204243271902) (lf 7969849211738563002400) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8043618172539877081226) (lf 1116998268757737479) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251527134608856825886) (lf 134702523547656) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892579) (lf 5903651734897633214476) (lf 1892579) (lf 1892579)) (node (lf 3326251) (lf 1044936279760633894) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15637995657) (lf 1103496268921569316) (lf 15637995657) (lf 15637995657)) (node (lf 892973) (lf 7674566191972782178324) (lf 892973) (lf 892973))) (node (node (lf 1433735) (lf 1035913685262712860) (lf 1433735) (lf 1433735)) (node (lf 59926672416781) (lf 1035930175722176564) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712273) (lf 1103509466953613406) (lf 1712273) (lf 1712273)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 105557411676171) (lf 86871553228934) (lf 86871553228934)) (node (lf 1387172460461703188) (lf 9371972912422530613306) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066955) (lf 7305703361494888349704) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1144030862041055243) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 855760903269236748) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 828750301761896460) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 8781623047872106397734) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 3691307043) (lf 981879282806980652) (lf 3691307043) (lf 3691307043)) (node (lf 1044953874766004360) (lf 1103509463195516966) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 17114718415) (lf 8191246162823429537812) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 5436219409) (lf 5436219409)) (node (lf 846773498580123788) (lf 1117012562409111604) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544308436063486623812) (lf 6493920521460625080328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13872496543863466164312) (lf 7969759136447480545306) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14564139157) (lf 139646432886795) (lf 14564139157) (lf 14564139157)) (node (lf 11585104751532957909018) (lf 9150620994035402981440) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 7969903241739952013320) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 999900283352629284) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 1117018059967332363) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 1103503964429336596) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777123) (lf 7010528436916257636364) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 8191327243009885143088) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 3288653833) (lf 9371783753541599313964) (lf 3288653833) (lf 3288653833)) (node (lf 7315529741) (lf 118759604838488) (lf 7315529741) (lf 7315529741)) (node (lf 958547) (lf 8560027923010472411158) (lf 958547) (lf 958547))) (node (node (lf 5570224147) (lf 1144008872412823596) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 1026926274868150326) (lf 12819243183) (lf 12819243183)) (node (lf 5973270551) (lf 6272586614173472079880) (lf 5973270551) (lf 5973270551)) (node (lf 958573) (lf 6493992592248802672672) (lf 958573) (lf 958573))) (node (node (lf 85232590831888008332066826) (lf 1116994971498381370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 9371981937213971415130) (lf 12953559213) (lf 12953559213)) (node (lf 6376005665) (lf 7231790286609372577804) (lf 6376005665) (lf 6376005665)) (node (lf 3522845) (lf 7969759143044550311974) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 8412490002516081475612) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1103472078994309146) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 7305766414088694906892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3539277) (lf 1044953873154637912) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 8560262142076933308496) (lf 1335431)) (node (lf 2886000675) (lf 7822257242551085383708) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1103503965234642976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040041) (lf 6125012668180596998164) (lf 2040041) (lf 2040041))) (node (node (lf 647199) (lf 85765531074571) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 9372062976718496792620) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 1103509465343000646) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 126452897726516) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 8486367067296275890234) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 8191246169420499304480) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 1144019867529101376) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405471) (lf 1103500665089097736) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859747) (lf 6493947545257412608012) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 8191210143922015158310) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 6778363941) (lf 9150566931048665137180) (lf 6778363941) (lf 6778363941)) (node (lf 15638143173) (lf 1103512761596231716) (lf 15638143173) (lf 15638143173)) (node (lf 1648386740300070990) (lf 6493992585651732906004) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 1695919) (lf 1695919)) (node (lf 11068532859376786292748) (lf 981890277923356724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 745555) (lf 5903588682303826657288) (lf 745555) (lf 745555)) (node (lf 8121147447) (lf 6493992588950267789338) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563860629) (lf 119855827861558) (lf 14563860629) (lf 14563860629)) (node (lf 34638307581975) (lf 8043735284817523802176) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867210) (lf 8560081958509419560968) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195149) (lf 7010528450110397169700) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1035947770123173978) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 1103503963892465676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099005867796758692) (lf 7969714092754625363980) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473723) (lf 8560262121186212380714) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 6912663591) (lf 1144008871808237612) (lf 6912663591) (lf 6912663591)) (node (lf 12175256455500754599946) (lf 1103489672657010736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718383) (lf 8560262109091584475156) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 981879285827190828) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 1144039658134208564) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 6051207670890045292552) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 7969786158045244817434) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14564139145) (lf 954865381221548043) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276715) (lf 9150566961834990714964) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523603999) (lf 8560289124092278980616) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 8191246171619522560036) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1144039658134208523) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1103472078725873686) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 8191120057635816423436) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 972881985465417790) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 7046832165) (lf 9150449846254446313516) (lf 7046832165) (lf 7046832165)) (node (lf 1495254455284219916) (lf 127555697860712) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 3624304651) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 1026937269984591926) (lf 16040452267) (lf 16040452267)) (node (lf 6375923735) (lf 6125039683181291503624) (lf 6375923735) (lf 6375923735)) (node (lf 1810621) (lf 8560027928508030550048) (lf 1810621) (lf 1810621))) (node (node (lf 102815008792731) (lf 954868679756480519) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 9372063007504822370404) (lf 1564735) (lf 1564735)) (node (lf 193520355377184) (lf 7969660049559096819724) (lf 193520355377184) (lf 193520355377184)) (node (lf 3277089) (lf 7305703377987562766374) (lf 3277089) (lf 3277089))) (node (node (lf 2214846493) (lf 85765531271196) (lf 2214846493) (lf 2214846493)) (node (lf 8338874188302428700867) (lf 134702523695130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266164902) (lf 8560145011103226118156) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 8560199081786545356862) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p37998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bae35886ea832701e40c9419180f206420cac079032942f636790bc84df0184137518f860a443a8c6c77d0411462e03880f3033605d28c4c59d005d461e3d4879d908a1e720e3c37705a507160e386ff0389461603981dd06a646140ba475b8f22214c3ad913f83ba016419f913e861b0ee4186409180ee036c048442380c6108a3e3d0f70f8d46163b38296a30707b42b7518186e60daa3c9c64b0e391d9e3c987668f9720643e547ef8f9a1fba3b0c8630ec1095612a8264a2ff03c4099517d80f207cc8b6517b8c3619b28bcc243207945de0f480c0a2eb00b420b5173844a09428b8c0a9015a15c23c7c78f052d1d3624f867081471d34051516f81d61274060516d81d645ae24f80c0943b28341c58a1ca2d30ee410451678fc21cd2395c05500ea1cac8ae516587d2117a3f6c8650fd9458e03d82f30181458618c80c0a2bf018417a80c0a2af01548ab474f81461d3c40c88410c894576243805507d2107a8adc055083d456606f82daa2af001c03347518ea2028a1cdc70507351d1e3a380a2a2ab1834126484990d621243475153862e0f6a8a8c055006e019a3e4c83f0f91453e154831ca1cf003c05190e70e411e5640c87948fd71f343f5514d844e092a3a4c749014543a61a980a321d205d28a5c2f90cd945260198055019a066c0338755022d451e89683c0a28b037418e5107a20e08228a1c31705ad450602a80c5010e019c39c8740a27f03d4099429186a60a4289ec4bf0aa6149a86cc06121b144ee0f882f7076144e60398290a26f448c142878910b9448e3549122a26b0c241e05133870e0eea898c8790f7721ac3dd4793907e1e4a3a2c79510321d12897c0dd05a20c7287ec07701ba0b4487e512d90b21f4a133c2f504cd44ae36c91298df2215c4358868a24f1ea43c4c8450f11437e05190df00cd1cbe3978800a1b30bd486c5125a0ee15f2891c6b90db1448643c880f90d6203a859c6390cdd1ee685987b890b3216c42c511f8e9e028a88ec80b104621fa3fdc86b0ff5446e3578323066d42e61dd90b90f711c2e36185590e1544661918334a22f07c41da51158c0a40f2889c32907220d5a43ac87710ea43123aac75510ca1cda888c6a906460d5c3dc887710aa1b62887c4a101814436256856ca20b1abc1919104a2170a4c3c7c0a321ce1e3a3c6c8630f19442610f85cf04c91e0e4298782a20f1df439cc8530e71441619a909f06ad440e43b87b8a2031abc19a90c30db1024e03b80928e7f219439f50418d1e1be48208846a1ff1ccc38550e18b5a1a3c8708826a1fb012404750fb90ca1e3a395c7eb01461cac3a8474b8e96028a3f2c8530fc943e603e849b01811c9e39380a2a1ef214c3ad47278e4e1d323d0c0a30e9e0c34394c7290f411d664318758a1eb028c86fd0df0e6943ce18090f180c2099a877c83f0ecd1d763f087788e4f1c9c3ae8132a1db01dc04850eb83b604ca3b1c8650ec51f8643187e0a1d31d8c873c8650e914396054831c8f0b1d7441f8784a1c721943aa50e190ee211a3c3c7290f0d09563c380a30e521d3a126c24d002e09520cbc0790202065a86fc8630e8d437605480ab0769436e030830121b3089413350d7a0661b5a86ac019005a092a869c7090e6721d4399886790ce1be281ac079032d0ebe35c9034875b0ebc05d83ac8f6f194438c47318e621eda868c2750685427e84f87b8a19f08bc11886a4a19b097c73f50cb8a364326358834b0dd54236358851721191cbe397885ea18f04340b150c58d72428a847d08f0f71430e42b87a590d61e92396c8590e5a1f4c1dd50c1860e0eea85fc0bf0add42a637c857f215221a2855d0ab0af942f6358908ca177417c01750b98e661f3a85bc2270092093a85ac6c50e1542ce39987cf077942c63e787af90ee1eba857c51d211142b62bd90ab8ff642a6435881ca14f08141de50a582460722851c6ef0e151e9e3d383bd0e5a1f4a850c875213f21dc3d1509d866e418637c90610f4d1b6e35486daa1370c8412f83429097212c34750998ee21ff642d87fc901b203443b876ca12f1b3438c50958ff2424e43b880ca1232034847c87710a9423630986e6a117039c18e50898d62187c37350878e5a1ecc1a250858d1e204442d884a900b21dc40250838ee2420642d87a6a0ff0c6c18980c0a0fb0de4380507b85fa0a9a83cc57b20ef216442d881e8b731acc2dc50758d8a0e2c1a150738452089c1b6507189524152837c3a106d1412e1fb904aa0db0dcc1b6506b815202b42b4506983ee15a23e2c8630f89419e1bb8700a0cb20fc3ae45e38bb2178c35250638df220ac830c85b10d9417e114822b0d4941763668566a0b7018c37386cf08454166336867505f2415e25680c09cbb127c82a4e1b9cba386c27b8e56a0ab07b42b450538aaa15fa828c0a7016a0862376c6b10dd9413e35886cd0dd5413605d8218a09701f425184668ad701f41f8904a8acf15ac05e8566a097126c23350498df20eec434886b0fa1411e1bd8700a08b1494821c6f9101a410643b8866a07f08b4153503d8d521b642d68857105321ac414503b8de218dc81cc2bd206f1be43ce884510dd40d636c870920672154818c87710e940be35486bf0db540b626384c9005d40ae379832907020d52137c22d05f609ba814c6f10aa612fc292502784be0a1236bc6a90dad) (ReplayFast.packedGroup 6 0x219c4d69093241119de378807100ea19dc295881510d2468e35789208cef01c403986770d1a219c37c91030eee0d6c90b896f06e2265233cc6f1244e483403880750cf24824294852b135a154433b86b50e361c041bf91a3246519e60388073102e424c3e188670cf21a9c1ad870106ea25ba91ac2a106cd48ce038807306ea48c61ac896ea44f01c403a806f244e22e42a6854b135a2704904864b10261fcc23f8481095e10149185227a44e26540388075242e1dcc3b687770fe6424c91989c10de214ac33b86f8a46701d40378549135a11fc24084af080a192c918c66d0c362742913d20d244e25bc917c3a1245148b618b8670a44f1bcc906807100e6489c1ac922b86fe48a63258718a44f01c403a87c10f86205437c86ad0cee26b42958549138148964b7892124470c8c1ad52218a2e422290fd1290db548769058770a4371c4c1b4521780e201bc90a520d8d9a2794289894d0d2201c403a806f00e648344ca902f10ae1dbc3dd880f205640a44b789c124321c042a59216a43301c40378375242f22e490ac205034d483636689e50a261adc348869d00e248344e09213a27a48469058810a41b2534906896f06e241bc38081870a9222e44d684bb0db6215c3fd84d9241f044c490520d80e201cc194835b0f7a482e42c86daa41312f4295511785fa0d8c88b520780ea124c3a3520380ee036c0604eeb802a092a3eec5d1106e1f723bdc2090ef6021a734c04b21d9399e73381db2405399e7348e6703c63baa734c1e103ba0794734520581d20862901c1df03ba3a62900c4a903ce14e42b4516b83da03a48b551ff8342021a8fec6b304a1459e2cb86289c1f00dc20f916700cd380670785cf1c0147ee0f78101032147e60f0833f026547de0258092a313167c8c451f58a3e15a28f9c49f0add17be2e688488bd300ac07e80ff084617a42f786a4a3e3153438050e980e60ba4874478f80e60ba41a9878ea3df0f4c38051ed897a1492889d1130ec947ae0f5821890b700c442d51e9a0ca479e39d8066a3cb122c3a351e380be07d406051e1879e1c028efc00300cd477685883baa3b7011c04951d98cba1c5a8ebc5910b714756325862ca3a7112c0b2517780be45da8e8c0c5239f00c403351cd85d61d2a8e5c03500cd47260fc83aaa38f011c87651bd81ba01248de51c586a607740ba51c386f60b628e0c39f018146fe17b81f922d946f61688092a37707e482b51b98efe003a8dbc64d018146d607c8136a31f07d402f918e8ef71cfc3bd51b38952108a82bc30520ad46c62c8862ea35f1d840bb51ad86460d528d5c84f0fe612028d4c3350f4a1f441dd51a78bbe108a3c2c78504c94696832800e8383070438041c381be070c87651a3a206219a8d0c6b10e01467e4218116a33b135408c519b87de108a8ccc01f0495465e2e08422a32b1c542b85193809243b28c2c49d084545fe02090eca2df1c542b751658e2a0c141d9515ba0c616c28a4c0db01254506104877d22271ce403351118a06202c4235109876e0d32882c0df21d943fe06f809287eb1be43ec83bc87e70fd41f986a4a16b077c3a341bd837a06fc380505b868621de3d787a290e721a4410857a8123011c0db809090e31bbc87f486f8d7e4442395c48f0e5521b61749184852301cc148486b80ea4592432c05b2211218e079914890b701bc8a043af8dde0eba429c6b120b521460ea917e9097018c8b748458912456a421c6f3220921063799112907f1bbc85a406780aa019a294c6f10a51149637885248b5f1aac2d745b18d5616c20bac07102e90a4e039829282ef01c40bb417b80e205ea20fc05b083d021e037808682f301c40bc426580b20992099c05702650ce63578338866f1abc19b433b8d5e0cea26ec6ad09b9136e35684da89b31ab426c43358d5e0cd214bc073052d117e03a845e8db31aa436c47078dde1c1a1aac6f306a914ae378852a8a4f1bc4293435b8de60d6a1acc6f306b10d5e37983568dbb1aa436e44d78d5a135a384c6ef0e111c36377870c852b01cc14a45b38d5616ca2d5c6ab0b5516b635585ac9073216c425480990b620223d9c85b0f6520ae42d882a904721ac42847f190d61fc23ccc86b0f311dbe435876e8e47214c391475790a61d5a3a3c8630e8d1c7e431871e8fb7218c41c47d98fb61f623e1c7db0f851eb63ed87ac8f3f1f6c3cf478b8fb61e2a3bbc7db0eed20864118820902b208c40a480b9046202a400c82310011fd641187f48eeb208c3ba43ed908a0fb241bc845106d1fce42287f2905b2114416472590ee1c92419c87710651f363e6884290332064420477f907e1dfa390c8650e411be643986f890d321c437c485190d21be2427c86f0df1213643686f88d1f21443474847909e1a3a3eec84d0d1d1c96423868e87db1f741f6400f8e4a003a391c723001d1c86390800e8e3f1c7c007519186a607741748394a1d703d402b90eaa317074c8c5426780c2099a88cc6af223144f6378913c8e171bbc385508d8d9e423283dc07b20f5119e03e8466812f01dc04b45bb8d6616ea135c06104d509a6030826884db018413642a780f60a9a81fc07b207d1b9e35886e689cf1ad4273413780be04da047c077011d025603b80948b7f1acc2df45bd8d6616f2276c6b509d913a635a84e889cb1ad427244eb8d6a13aa374c6b10dd1)) (q (ReplayFast.packedGroup 6 0x389671281a11b454b3e0cd819d1ae936fe0cf8dbe9c9f3b846f4819f1c9d4b3617a92c2a5971abc3d2882305720cea964c233046a1a92963d0290a26154c407881d0af94b1603982df223d4b0e1128268a58343fc1bd90eca57f039c1ea831ca57b0a0c7cb52bb808e4ae606e82c901254ade0f8836303214ad63608708a567039c958c1eb01814abe07392ad83da0302955c2f3058a4aa611382a6a54f07ac17b83cd075521d643a8854a54b4a54060807906d94a8e23692a188d235da94fd129205d44e689085268693119c318434186821a041a44745855a021c3a29138a53b076c07a8174a5370bdc1d5529985ee0c7294bc82110d1467601e919ca52b01ec17e80c08eab13543aa8066a52703c407a8d668eab1d5408c5291837e0862947c10720694a362db8250a5170144017528985be08741558292a4ef125c2e2841ea4e307bc0808136a41f07c41b182fd075543861b1907a93d742043e949e5a0522746234857a9383161c2d649ad8976253628784d8906720cc4134677897619da477c58721c122e6410887e8cef143c38584d90ffa21ea0d1c94d03461dd4038806f11de22e40d4810d102a19dc4f5807513a249544d6926d1381068e3ba806f11de22e403881a90346279428d920f1359253643f928924e2068c4f2867713d61bb438581a313ca19dc4f5834b129949c60d1861f13c927464779271117124862c8861924b523be94488ef138219dc4f5807100ea495440887fd124226b425e927713a2068c4f2861d0dce1a6428785b90802135a93bc8ef138201d4038867713d6495440987f3124226b403789958c6649da490c07500e219dc4f588ef1382495484992890dde153449086af251627444ca8866a517068c4f2840f0c3a139434f85b8932b18d44ca5289834614744f2520d85fa0eca4b7c4c509c923be477854b241923be0d189e500e201bc039837b06ea23bc490896f06460d6c3df879d0c6e0b0411c824525022742943c777035126564778995241b068c8d089e4932b48341bd83770f8222e44ca8775242d4a163589046a5071b9c34c85baa503186491b527f86421eb419a527d900221a292fc5910c3216e24a6d25f129949ee2aa857ca4db152426284e68347068c42b926c8347068c4e886330cee27ac35486ef104549e63fd88290b561a2426b5277880a1202937c4c509d5494e1c38358a48f1acc38041a3a4da215c40781a324a626b4923926ea4eb1644939c61b0b71491e30d9246a4e301c4037920f035149be0d1926d10ae203c92989ad0a2a1fec26b868d0f4a186c2c885bb04720cd449052538cee27ac038807524a649544e08549081e13aa936c67713d61ae4935c5130db549a620784eca4cf1ef4840911aa4cb0a84836524f8a22493c26c52638b2218a2930c6970e01497e1c58994a4a30dfc1b441a3834649444d6525d8a96497292bc77510d149163fd855908f9068e92b867713d6068c26292531382203c2aa851308fb20742bd41a3a4ae0434038807500de068c09188b903521dc43b9876d10b21fcc84992450a1a15d4294847ca4bb061c2a041a3a4ae0434038806f24ba068c09188b8a4bb19dc4f5807500de1dcc3bb87f3104a160c829850d08fb27042a484e5080211f292bc51324ad496e20785b8a4af043433b89eb0d7201c403a925b0dae215c42a876f0f4a203c818925d0a52428c92b89c106fe22e4490911b12de0dd40c38369063e0cda92ed251135a203c92987a50ede043433b89eb00e201bc2a885550aee27040d185490a8222e40c38921223625ba92dc67713d6156430184af0cee27ac35c86db10aa40c438392598c7219b292bc10d00e201bc0d452558aaa14a2929c07100ea12e4262852b13814946086851524a212ec26c52518cee27ac35c924f9002493642f86daa4971ff426c52498d1a0d6a923c401080a475c4e852458cee27ac921c6b90db5490642b86daa463216426c867f0db548962ca8593005d4866262853ea41b01c40398373244945861889160a3470dcc380512d8cb20302868c64b0e2d21be89683bc8fef048c27346a7822606a233cc7f70f3e0b0233bc6770cf21a9c3e08815241a22e4037877500e2069c0fe9217132a1ef43d990810dfe1bd48d1837f074225bc4a69219065223bc18b83dd069624844f2886f066a1afc868520d80e201d42a6854b24811a9e35389d10cee483403880730c6e23bc2c8864b0e3218ac1bf82a1246149064e09209135948fe1bf83bca347483491446a78c6619da33cc6770d4e468c4b78679117201c403986b3243223bc8338921132a0c8c90b835b244f440c3b652198c6e19da8d1d20d2346274435987010b22192c315835d0e31468e33b863511de192c1b982a10e02302e349862a91170a8431546798cee19e4353c63313a119e633b86b30e020dec31b88ee8cef222c038806f00e6489c33b89c10cf226548d1896f24321c0434a86a70d6a1ac434b89ad13ca145491d92171172061c5d4854117f60da45ff8c0b0aca158c17e9203247b055c0e4523b8ee21ddc42c92398df219ec36d521980de01cc90c83730ee623bc490879d047a0b0291bc5910b75468e8d186f300e201cc91b467980e201cc33c896f0de624843579232a46f2484919c8670646440c1ad4679a41a48ba33bd2270cf222e4378807100ea19dc38086a70d6a) (q (ReplayFast.packedGroup 6 0x3b2c37c833f25cd22ee44a837912cd210e97d834b108622ec69892f711a233dc680889506521afc37986a9119623748a188e302de23ac41186f910ae1f0c36c88410c06182447d866f0ca223c2475c07d00f623aa465c8950a22232c70cc1131bff0cdc6e3c7ad10c21b6a680c8d10d7e0de468088dd0a2a1b6c42b87fb042601dc03c81cb038a152c086930311c533de97b807d00f633dc475c633236223aa67bd2f701624afc1e783c9004a43c446883290de6371c44a8cf7021a1aa44269081066e232a6e3c07700f234040e288dd021a48c26dac077002601ec012825105b133de6da8e2506a633da6e0c07700f60b5a6ccc5ad1b0f20b43d44d3191764bdc46a496186420cda45dc34b108622ec4b089329a0301dc03c854d12cf048c0e6496193a61afc354807d00f6338442b88230de2259c8a191b112c225ac28a860b047e4b4a670c513205d274e03e807b0c6a46c44b549499032447a480c45b08ba439a45dc34b10864bec796890111760094154801304962524058802521e20aa403d8f2713a63cec13c861b1e81274e03c807b1d7a02c401290f107924afc98249498162009487882a900fa01dc03d823d1292274c6708d1b1ee6371c140827d1ef23db4335846d1ee93386058807700f609cc9888ce1198a0f2495f8d311a020cfc0ce88a093a705640a98db51135252603d80791d9209d430d8eda917722ec03d807d0c5922ee15480250026093c48092fb0696210c79686a9016202bc03d86391b0e366445d83af076a278411f8f3e91770aa40128013049e02c4878807b00f2252411f8ebd1e7e3c9c1e58dc11142194412f88ba9293252435f832906aa1ef43d9834304be19444e94d9985520094009824f06fe3884058802521e201ec03c8ebd1ce63d0445086671b8205649864d8785520094009824f016243c40578d99076a361c3058de392920e444f04d998ca237126c3c07b1e7e09d47b84901a5f60d2c4218025055201f403b801300f624041e491b10c5a093c33386491b0e0d4c6cc8dc58c12182c4e94d999bfe0abc7ae4d8785520094009824f016243c403b80791b0e2524305823f1d8d361e6c382af1cc23b0a6c3cd871b360cfc6d14d11a50e1be267bc07700f23864712490192021bfc05880af19ee0f6c84383b499ef0aa403b8013004a0f2c67b83531bc6092c6e24cf78552004c0128f4492034bec1a588430026009468883d502b2240467b8ef51b3247f47174cf781620094878807b00f23b24768827719ed24067968900a62309cc1388d2ea61b02c401290f100f63c9c79d82771a15378e15782ab1bc538be1e8870092030f2c1ea80b1004a43c4154807d00ee004c03d824b1c5e24049868353236238846e249018de61aa49718901047a4c3e8309118a61b01dc03d80851b8e362419f8dd69a234bec1a588431e5a3442982ce731b822282974c8570f4a4462688cd1126193d1677a824b1b31344603b807b00f20f3c7a28d11260a3bd603b8079055e0aac6cf4d1187860f3c717816f1a223bd46da4f4587860f3c71782a9002600941258d9902de37046888ef586a63892717c2a90026009412580b121e201dc03d88a1113608f46cc8e7306a637166e282ad1e8934461548013004a092c1e783c3016243c497481532286250c68889169c4308f411f891c9b6b01ec7108db5033a067c7174db59c4201dc03d8d6f033636d26e0c07700f637040ce8ef4a61b01f403d870125b31a4c31752318d521454434884d100248c2796c37900ee01e410981c503960434091854b1222446c3d686f30d524c2a488c6f30d52244448b863725b1344603d823d1b3239cc1a98f2d1a2209dc7a24e739e7e39cc19f8f26a61718dc37c5303897a1362980c4d9097a250a97ec24304be39c28a1c07d00f215249814843a5f625dc4a98843228623040b789c7260215244d9892706524bf2980c97725f6210c8a188c102de271c4a9832900fa01e42a284c51366249c97ec113066e4be63d588011359450e97c930125fa450c47a52f980ee01e497c88f5260215342a589b3138e1ab4985930d021a084c0e2530d897a01f403d84db080a46c44ec530b8c6e1bcc93e530989b20cdc983c7ad10054c166ce82b31da1366603b807b00f2366475e82ad1d7d4c0e2628544a6030de403b807925ff084c0e552f986f2398a421d2ff25f2249c11e8842a5ff4be44a980b1004a01e497e90f11cc208f449352fd8552004c012824aa5f323d497bd14325ed398e03b807b05b1398675d833f1cc5386697c833f1c3239840d08d86a5f702bc01181368baf175c35252f980ee01e47558e1f0342366a97bc37700ee004c03d802520ce4bd68fe82d8a5e7213c41685aa9c4301dc03d80791b3a3ab40d08e20a5e327341c88942a5df0b64976c013004a09428a1c6ff00ee01ec8a152cf8de6208a843c07d00f64752712c07700f236e66dc8e249c671afc9764db9a59e38cc0cf8db89d63421c43d4e259c4a3ac2968c7ad25a14bb61a286db25d71cc443052e98046004c09452e78f860d5a971c07d00f618d497152e586464272774c5550a4d37ee7748f17033a37ea971d1b112914b8610983d8a5bf145449e52dd8342066c6d452db907221ea96cc515097a492e925884ca5af49f426b52d58c9619c2969c6a90dae215c41488230d0616b2968c8610db1) (ReplayFast.packedGroup 6 0x39cc36c5345864241029a1c63320794d0625e84d6a67f1fec40e8582a67b1c1c81986daa6771cb436e53398c9217ea99bc53b03254cd612585bc8ef7031c3bd53298c8a0f249944dab8342066c6d5533380be059a998c1e302654cbe34f862aa65b029c0088092a657134408c524d8d7a140c405924ca33300448cc53298e060eca993c039033e0462992c1ad21d94c8e3d6833aa64300740088128a63f1b648618336a63b0a2c815531b90ea448a98cc6cd0dcd4c5e96889609b8f371c88d53158d020cda110c22304421c92989c6d70e4a215269fcd3f1a553ace45e820513311fb63f687809b77161c2d545ff8f4a0cea2fdc5ff0d3217ea6d2cda51d66067c6dd4da58342066c6d253118d721c1a7b9c6d11ee54c3e1c390c4a61b04a40b04cf190ae33463d28334999f090c88c4cbf997a334465d819d199d32f665e8cbf033e33c265ec1a1033632f2985c31d0ce94c2636686e8a60b07f40b053018ad24bfe1ba92be9bab18d46ea52fb86ee0c5c1ee4f818a3a3e0266fce7704f6337a807c4bb09ad3e0680784af00c601747c051a9864246a2707c3e11c1d4bd6483824313193e0630f84549e63018402e8d251e6209f47c0500fa01e405c85752f184e209cc69d52e79b0e0cd280ec9ab04be24e280bc0b9016a405a807c51d201e01847d9901d25c609ec13b90230cd63f5a807c51d201e017c0308e8125c6187c13d8ea6a01f018c27b900f0a3a4b8c03080631f5209ec13b90150cd63f42971c06300be01746ad8ced09ee35427cfc38b1f3d40967d984f71d01405e366856e9f77405c7dc8fa90b8a3eea80bd025202a171c80b50258b92173c81252e1871620fc96fc3bb25a71f644404d3f84e234fa95fc54b030e072294bccff04f2340a943c06100ba4a1c7888d06a50f018402e923119fe09d467e523184f60a0c78051db858a0c728c2c37107b5450e2b4871a91cf08f412188e69fc3152c3804e4d9c9a335c13d8e409ef33cc413d8d129eeb09dc1398f429ee7018c03086510bfd35661398d589ee3018c030858f0bf93db629a84669ebb1bf497a4f518c4a189c2fb4f4d86e60da27a2c54b039d3d062a684e49e7f165c3184f3d8bce4b0a788cf1104ee3c3a79dc3f108cd3cb617280c90e951d1629c90348e87433c878400586a60ab400281750006002c3a240058ed243bc3ca8743052200140434f278a4605ea1cdc1e505e20e6a3a2c2df0e893bd602b81e3223d3b961fe86a49dc314ec8254edb85ce0992768c04f082e138422a4ec7820a04da3cbc2930f2e1f34320494992921902761c86f0db93b060b683569d7b01841348025018139ce42b88290b5539862938e2f901a069a712c3710e01388632886d10e2d378e229918508ad370e33f8681261133860f592948d131ae436b44d38d12134c2d849d3a3b607224bec58f1c4925de3fa882e92e3164414d862a92d718dc0428933909e1fcc24144138aaa1492205c40b082600ba480c635047e0c2416148d587160ef2463c04b012d2236357930e9087097c7cb42b9a5ee0202146c84d21020cd2040c081051a25dc354893311aa274c670885710461bbc843897c851b020446a89331086004c0128de3116a1ba430989710c3225ac127823f04be3caa041c8050a09020615c88c7108638848a189c711ea223403e807700da004c03d802500f246c44ec892704a609147608dc31ea23cf40b8817301060204146828f1201389630885b88f6f1b443db4e23924e044c4604e2190860ae4463807d00f646c44d988f5004e004c01289d9082e093c202823f1e99375611f85b292a7161c355904091e301f403c854b0a85231e4638379108602cc05788f10d9a1ba44a985690e2e084c33383dc92a70de403b80790a964bfa478c379108602c405783b525c1231e4788843016602c405780791baa15a44a986cd076a38847728fe107224bc40b788c69c43154c2ac89cc9bc702c401290f09bab24f44a94cf78d3e18ba4a9c8430dd524f605980af00fa01e434d86cd0ade151a478c2b9108623c44a94911a52e15f2478c8b50dd7147437548b580fa01ec34c862e908f211c450c80109ad226e1bc88958d6a47c215cc89500ee01e447882b911360de467b489b912a23c435486f311421be43d688bb116a226c456c2452231228603e807b0c6a46c445a42b99142244442188a10d7e1aa4379807700f622b428a889b0db6215c3d2882322320ae41588dd492230ca435486f300ee01e41bc8213039607142a5810d12220cdc3d6930a91431aa4379807700f24b8c45083791bc64b7c49e88691002084c0e581c50a9604349804de386f201dc03c8cf78a9a4bfa478c8950d521bcc4788cf725c624f443391432126250c698c16f227933de67b88949a0315a438e4cf78d7e1aa4379863712cf208c42b926a91e3225435486f300fa01ec28a88bb11e21afc36d885710aa208c8188635210e18b44f08de311f718e438448f18a2a1aa4971882311c7215c46ec6bd0db52346324866e917701f403d91b0912b234444a88dd0d7e1bcc45d48cb9c62388c0ce8d7291771aa428a86db10ae23ac411489591a2210c97d80b100ee009403c914311c643c444a88bb11a24bec05880af00fa01ec03c816f1cca3b2c12f833f11e23b841da86510c5922568a188e306521aa437980790a9a22540b788eb1cca)))) (q (q (ReplayFast.packedGroup 6 0x4ed69da867b0d0e37faa54d03d10ae1a2c66852e78d024b9aa53c047011d52963198868a947048c27654a1821a527e28d926ca93b1abc3b8877721021be43438336a937361c4e05499897e1492a4bc38b0e15525617a866ea927166c35254818d3a52029dac6a927694a7e354929f16255246354921ea91f1a34209548d8d420d9aa45d1250db5521e840882b0672521c2d85489810a48529dad27d109a1a049da54878802043427554858a32139aa41c20511a952062aa881110f64954928d0c502da4942a20c6af288151fe1c59048a8fb0c24824547ba102512a396c72d0db151e61838670a3530e2c8d454778c6a208a450c8a1105d51d68788600a8a31c1ca28857aa8db1eb4a36547390561f4aa38c4bd25ad49061908849248151be2029278a8db1a0419a53e3840a4f8aa35c61f0dd951a63198822a8cf1a4434985f6a8cb13fc6c054638d5e0a32a30c61f0a3a1bb2a2fc5590e0d517631a8245222b161c35d9114a8b70c843648724a8b31aec555545786fe43028a5d14b0ce94ef69de89aca7cf4f9c4b052d78d5a4b5aa0dd41b205d33c61908cf10db551563668716a8a712044bb85b0a8a312bc92c46058d761812a27c4af060e19caa26c24528970c8419a4ee587f63b92991d3230df15126122833a87fb00b400c83fca88f0214240544581d60c72a21c375030e150434a8700a88349fc37c543f860e12bc33a5335a06e0b028d5c08523550ff61fe83f1266950f630d85baa877044c9f4542f864250baa1cc20507e950de1c583f4a86720bc41887ad100250cc19c5435860e0b4a9f4cdc327d14f8e1c593e2877f1ddc3ec820506e641b41b3816d06fe48541df807f060e0b5aa19c68d09b550c630a85faa85f08e419a542d8b1e18342dd53cb89364f2aa15c4cd031e1502a14c2431381509e34e906e8c0b181436c54258f561eb440086f90d0a136a9ddc113277539ce3198e72a4fb1abc90f50ab8ab242ac4d644dda4fa1372488c55912214dfe9bf871aa8472bf41c58b60a84341b41b381f10325507e3b787d0a83b0d340b05063a0c616b2a0dc32119e1426684c89aca833446c19b832115d517fe2ff86daa82f1b0ca0ac56110e1504e45c857aa82302f41d950778afa41dc36b520b8d72482aa07c6a90d562b72a06c3812771502e1c593b8a8131aa4357892292cf1af44b3540785fa50160f883b088fb203c23e5403821a0cda8a3d1470db550063468334a7ff1b141c58708a7fb1afc36c53fb841603029fcc16d03994fde07481caa13f427c8d652e58de61abc97253f589b64fce400882ea187446c8619122a087410c90453f18da218029f7c3fd07e216e29f6c235044e16ea908c6b90a2a48449ec53b7a76e21ea9f5d0a10e114fa636d939b90ae1e943fd939aa7cf4c1c26c53e5847210042de53e38f4e25829d6c6ef27594c56411884d10ae420498a86d8a7c308140d553dfa4fa136a9eec20521514f6e3d183348bff17fc42b53d9897a104a9e8c11327a14f5e93c8856a7ab155498d53d380a209429e8c20512c227ac1e051798c1645e2927c4bb249d4f3e00c8250a79b1a4438053cb894e19c29e4d36502d14f1e18a82daa78b488c84f9118a78721d436d53c1870e2cd29dfc11313594cfe2878113040a4cfc4d6524f82261af492753bd90064eee3d68960a77321bc81753b790b2448a9dad081066d4ece35486ad159d4ec60f380c0a75f42044b053ad9046215c89153ab8b92435a729c6ef1046215c3444e5190ae1b5a718ce511c6215dc72953a982ca11040b053a789ba4c1c19d53a5840a06929d1c445085a17ea9d0c6cd0e354e7e0f38218a72b308465b85771951307e9ca85730af2307a9cec37f07b54e6e26c868d066d48ce37992329a231ab40898d10a7331bbc35c921ea25344a436e53978d721afc5575395983615dc657523b869a31d2002c2e3000948c6354923aa1d30774874478f83ba1e3a739c6051ce53c469188f109e5b01bc79648438c12210a2f4c4ab0bd11cae068872aa6d7039c9b5505780ee415a993c0f3264d3c9e0ef8f26a52307b494852b385ee4aca8ffc03923fd0a461748290a727124c22f5391891e21aa432c2eb10c90ebe35483aea71f08bc135535d80a24d729a9c1f326a54e360f99336a7170e2c41f516583f24592960c0df258148160f6920490a3015c428506f86e241ba3a2c1f30e894d2e2ed934a91d718dc47541c3808e070a81fc2fb207d4e262a086a306d94e1e038807324454e1625682ff01814e0e377884ea7031bbc37889caa6ff1a741b3537d848a0b029bdc10d06754de611290f0a6ef1b0c3835375897e14aa9b9c69b0dcd4dc6303823f0c6a27029b7c2f504d94db6014801504a14dae1ea8218a6d30894135536783fa16029b2d1b502d5465606f80949db712b40fc91949d73087c76d4dbf809a04a2541c637150536ae6d58dbf1d714d8e36386bd0d862e029b0c1130ced1d160848744a0af017406c9056a2ff03648bf535f8dfe0a7c16c535d858a16dc127c227049d4d6e2628540a6b3166c01750d78d72435c3835357876a0ecc1b8836ca6ab042429e9034a6a7129429d856c93eb4d4c4fa824313ed4d4e11e823f14094d460fa83b2a69f0a84169534d84260de41ec534b8d321a4c34f90cf05ea09a29a4c07101ea076c87353478c6616aa739c6bb0b0e) (ReplayFast.packedGroup 6 0x17c435255e183f20ec2aefc595048e16eaacbd59716b557760f581c4abb700bc0c18f189abb3da46ae82731f6957662ac8872a41b07ac90653eb870e4fac88c55d78c9e56f433855c586465712120c2412231564e11e9592abab25f4a16858f082a4534ae9c6490c55574615591acab9f18dc42655cd851646b2acfc28b2b3d572e03c807b06d957261c3901eab5f01f4ad755c783f20da2530c38b070e2982ae2c38706ad570e05280b1063957061c08aaeaaab0614aaa55bf8ade150aad8c0bf2b6156f617982f90c5556ee2c8942d0c9256e6955862aab6f0bcc15355858b2216ecac295b580a216e2468c60d11a156ce05d90e4ab6302b418e54fb8d4208a4a7d4fd583e240d2775c0291dd53eb66ad8fb304ee3f5a6abcfad1aae09dc7ea55af87e200ba729c6a91ca556b618b82daab570de492343fb87f6119aad4c3752b4d3f2e2c88fcaab4f153492347a78f4e0cd2ad2cd451f8609dc7c955a3836a1c02ad0c0492b39567e31c862aab3b16442de45218f7621242908356a7671abc9d9559b860209a2accc1ad035e05aaacbcb3d07022c62acac387077942868509118ab27407c4f59118ab231644931862f044e561aac7c4bf09762d7aab5c1810a812beeab58afaab1b00cc0334f758c6e0b0a699cd331a1e3dd47954285847a0a12ac5c23d223156265a28387164d561e317864f054d56162c8862f229a16eaac0c04b21fd556e0fb81689a6756046994fcbaab618aa6a7cfcb1a9e09dc7d04f85ab0a3e141418d28ab0b09e413d8d3cab070c0c13450338d7240ca99ec6b926792bee590839115f50d661c390a322620d62ac0c27d04e2347aabfc553139155f6287895caaf7143c4da55799a8e3f1413b8f96aaef05f408d820b038955d60e781cd041640d2ab9c20b03f548ce3579232aae30e1c1aa556f8dc21b7c09b81669a673dec7ba8d32aadb2c6c1c88af2aad70e2c1c38aeeaad31ecc43d556781fa03fc35253fb8a3a1b9a108c21127f55546aa88f7b04f634caab2c54b0a7d427e88c8387213d3fa62a98fe8aab70dec2c886b30c5e129caad85b907e23f8423355638c12264aab0d2e922455446a8893feaabf46842a58466aabb097c83a555b86f6556c33382d2aab716dc93a5559843e1e3aaabc08b039555562668540aaa71af436c555184f20a0c68f554f95460e44558554d84be2a829c4c37b0b220a84315954d2a9e061c2a5938922ca0daaaa7c591054218ac31784a708ce0fc493955278716549a9dbd3b726215536359954d05421644317862b094e01f4233802105420decaa591c106d605fc32780c0a3830e748e0554d8a96419aaa5c37b01160c5416b554989521152aa3c4bd29e155160c38544aa871a6c2725541815602a41d9553f95360914570553d85ee0ecaa9dc38b077554e63d69400a9e353c443355378d8644743835535a5a61c22a99c3a70cb21c624b3c6a912cd54c69ac84e6851b1aac1465359821a4272973d2e70b5916662cc9358a23b4474282552d8c6a54b2a92c6ab2a49494642b8855101e40c49288526a4271af4909906eaa5f1feca28521382da484a9e1c6b92785482e385920b10f5020e0418854aa5b1aac122884d2a2b20ac840833b066a0434345951509d553d628994f4aa5710047f95529860e0af2a93c5551dd2448441f5525848a1a02a91c6511c4219bc8df866ca9b3424ca6c52418d7e4902374c6cf0c261ba2a90d30709b544e636184bf0ac244e4851551fa74254142b4547b848a51ea41cc3210d9620e2a8ec61f2989546e1218a5eaa33091418482bcaa2f19fc2935515880216c2a89d38b2a234284a25550f8246146c273550d8d8221c2a85c79f106154264f58336aa0f097c2e85505a12e12b49d05503894a15a2146c245051953bea7794d8aa03154491f93a0a9ff1b3485754fd880a4d049f985b28e870c0c3a154fb8b7253e6028824aa9ef147430e9318a0671b6c8198708a9eb1af490954f38fa244d29ccc6a92731514640e887928a111f623e8524a9e3424c29350ada15a4d02a77c8110ffa4d02a28c6c30ab25142a62c51d298953b68a494eb80960732a74c40b0b7148361b6920d06d148f60ae923ca9cf0c2497054e5815a15baa71c82310f21c1aa70c85d106e1742a5bc16d296d537e32b84b50cd95376190909ca9b7154438d5079a0f21b6aa6cc4bd0a4d45260e491490399487e32b85688d0348e43d683350d0e1a0490f4ee9897a3ba2a6bc23d0519535619086bf0685407e18483ba803701e400d8f189e47407c79185772045534e9388168a9a312942539454a25312942b750038ab2154c56c50018d5244a278cc36906d601eca674f159e2a400c2bc8f189e2b15d42b98f149e2f3c5c80085772009533e1978331005d533603c807703994276357909ca84f509ca6354cb87420f62a64c37f0e3548e64309238a98f0e8438d54c586961bb2a51c54d2945530e2a9847d20513fce2a681230a3213b27f4cff31fd211c46f954c1842a0f6aa01c4b90d1a500aa5fc31f0669137e34d84df0dcd4b7e96f8708a97b08f419a53778ac24ddaa5dc10d1bfd500ea0184eaa20308e48804cd186421c246688878a97312fc20954a38a36528aa5bc1fd039152d611e944aa9671afc93e54718de251c2a58c823295f1f441e054ad840a52740d550ab8a1e42aaa55c2b30675)) (q (ReplayFast.packedGroup 6 0x175630485d48e27337c5e485130d6e018c0308e550e263e9c46e851910aa24344028b938976140a389cbc919be395447e86d1123e144c35486b700c2017436d88550f5e201462a850517f22e4c694870f0e2634b469085cb067a1c9262ac68d09fa0d1a5fcc6b71792144c66f86d1123e23f436d885f1042215440288570ff6106c72a88850d3201840298505025e3ebc4868fa5135a15f43788c5510c6244c3878bf90a7618a27d7cbc90a26337c368891f1caa02e405a80610a323ecc2b4896f0802103cb0b4fa58a261aa442b885510be1fec410900f0afa00dc06680670e6a1c7c195858d0e49395647e86d104be247a66fcbc90a2602e405a856f1252156466f806100c63ea402f8e9f27860cfc47e4cdf9252156405c80b50ade2f2428986d500c2017c66f8fb31d0239547dc90d7092e018402e8d29088a10fc7d78fa50da603442e08e0e9cab13f428986d50c0624a42ac85192bfe243266fc6b711fa020c25d84fd19be2432725c6392679337e02f85191d45336e2e793aa81074f0c19f808311b9314602f833f1d252f265e489231f021b342ac8928979302e405a8cdf2ade555466d96271caa15442b4870f0e26588c36889e3129e0c844d784bb0d5e1adc031806100be01747258bc918a23edc2e588390e4a211c40f87f9080226b4227810d095e4d9c0b14bc98d5e1adc348806102ae2f2408988bd269b0de47f04bc989762f244d64e4b935e12ec3578061003a0044783934d135a04a45e4c7f91c962f242e58724ac4f337cab78cdb129e1b444f19555135e0edc031806100be097c7d38e7d026239147c64f0780be0174086811302c2084c45e4e4580c601740308d2302ae05747228f072c2b044c08a9141819a450272accdf2ade395466d894f0da2278c4d795550d6e1a64030805f09fe5854b1196270b86161c74189d5087e49cab13c06100be2f8419084bb0d5e21243d88346ac471b44b1189e2ac2b278c030805f2199395666f956f2aaa336c4a789af09761adc36889e31caa201c2828131103a0c842bd857d01aa585440187ad066e0edc030805d02260454104877d0e72097c0338d28ac2b035425d83b700c2017426b89ad022608243be873904be46e68a88d289cab0c8425d888f0d5e0edc031806100be017402987fb135a044c08a8111117a084c12f8fa91a523a0462a8f0d083604c442480cd041216348dc4cdb99be55bc4d784bb2aaa223c1db86b7017202d4030805d00a60074008856f13de587c72a89c32c4e57fc222843f2c52428c38382f119b6207440f87fb101e20244d68ee908261414281811503b6123cb0a8d291f5e034486f5629897621e443f87fb101e208426b89d10825589e25d806300c2017c02e8fb31d46585443c887f0ff6208426b857b2c1f1004257844e9cab337cab789ef2c3e02e405a856f135e555434d806100be39547d98ea32c1e585635b90a3067e253a72accdf2ade27bcb0f80b9016a15bc4d784bb2aaa223c1db86b70d360174029801d002257fc21f960f21461c1c66d881d0ff626b408988bd24ba25cc1c8894e99b70bc42bd857d091a03540eb80a30e8e1dfc39a82090332044c0948cdb22a23952b07c87910fe1eec3fd8821135a15f4086811303fa22f41bc854b24ba07244a7897302da2102affc06300ba583c43c887f0ff6208426b95ff0af5583e35b806300c21c1c31c85fb0da555be28e956eaaff1564abf556f816a017400e8011298a0d2c9e496152add337e031806100be337c7c086cd0d9e586428b855925fa27a412f960f1cfd58962a4961dac3a150297ec06300c2156427f84f513d2097c7d34e718a323e4a66fc011003e337c73886150c36278c4ea825104864bf4b11c25f129d4bf603180611e5e13dc28c8f329ce3337c738851900c6018402e8011003e114c20789d504a2090c79784f71e6539c605c80b500c6018402e8011003e146422a8453129e103c12f89d504a2278c12186d10bf615bcb0f86691f0a3daa66fc94f0a324bf4031806100be0174008801f08a6103c4ea82510486337c73852fd80c2017c008801f0c2a186c4f189d504a24bf2b10c40f24e5587e2ac89eeac3b02d400e8e252c371c041bc8190ac3315644aa56179ce62462a45c515291558561098128ac274ffcab49074ac23018c0308f8d09fe3e52b07c4f31cf9583619483810685582e11c828b05a5582618b866eac0f215cb02c7fb201d48d61b99234ac0714bc314560191160a84a4655ff880212bc22855fd881e25f2aaac5130a1e26baaa2c5f32b05543e2a59544a95f1534a87505783f2415a9a7c373269d4a4606d9290a3ff031c8ff54ab8a9655524b7c54912dd503e357940ea68b1abc9a2472780ae1c9a965d4ab056f1bd415b92cb295d52ae411884d0fa24204a5583c0a8ef1aaca3b48b98af622e485144dd8d5a1372187c315061e0302afdc6cd0e2e0c149d055f98da2198c38c55f79c4219443db860d237e19baafad5230f6d57ce089911aabe303a48875083a106446a437c86f0db144b632b912cabdf0be495755ed874a0e8c06054cb86e2532a43ac2050af91a2643a8688abd7155441f53c781164f1a81fc62b207e1802af4c07900fa151232ac6550ce5579e34d869d0215006e1ba80af01620ecc00d459381b2024a206c593081a16e2002c0c9000957961c38870abc7) (q (ReplayFast.packedGroup 6 0x2f84486496d8daa017c02e88e71359236635b86110d360d1436d885f104221d448f8945021a1b5402f805d11b1251636d88570ff626b46ff83211271247e02f805d0a321fdc828889d02c60c84a5d4611868a1adc34d805f00ba241c49a83210c22260428c87f720a2431c6ff46118daa1b6c42b87fb00be01744d6948b021a1842473c10d11b315f4308c1fd283917560c385d186ea0da21cbc4590c510d164738611017202d41a2856f072e17445e486d5076e1adc48f86d311b2170436d822327860e441db86b70d3a1d744d1895d097e0dc492842238db6217c4108855100a215c40787fb0d52014c4da89c9135a12eca4586f1205244f42bd81152482141428180d503aa0fa4247816d0baa088c12d934891b3255446c8938923f02e405a856f0d36029c031806100be01740298021003a004428c8fb31d46356c80887f708ce43b40c990191c223bbc03a83e9091e00c406281db00ce1cd43f087590e8e107c13190ea91cf144c5e447f78a9a1fda308cbc90a261842466c06100be3ecc19f8ea28c2323342a486911c4a02d42a486110d220074b0d48cd868a0e5c2e88bc9119a1b54369806300c24cf431c943091b31b5436985c1076e1adc36d875d8976215c42a885f0ff640c44028821135a403c86293110a0615ec2be811307c2075c24b875c919b1b541db86b7136a12ec36989550b821b6ca45885710aa217c3fd8805104226b480785050a0615ec08983e1026212243aec0d504121d7420f4611817202d41a2856f072e17445e486d50d6e1a7434d806300c215042a386ff0a92152c289861106d20db41bf86250da617ec30186d70d12215c4da88c30ff64efa308cbc9072e0d1436a86d30c92144c35b8699016e018c030801f0c560a9c2fd86030dae217c41084fb8af612bc9164345872e17445e48513068a1c3c35b86d10db6217c4108857105215ec25784fb283648b4336861b11cd13ee257894b0cda48b430d88cd26e225121a2cbc90ba2144c1cb86910d3613ec1a286110a965872308c3450d3602d4053801d002206442a086ff0a9243b435b86db10ae1fec3088bf9113a386449c46118642506c6ff8239047a56b446c811311210d1635b86d10db6217c41088550f5e215c3c9837f0e2215ec2be80d50c220d1440787bb0d3224bc81491ad08b20a2c31843458de220143d7880f0f761e94354805306420d0c1a2825f12da12fc814913d223644648d6850304420fa4247803b05ce4d22389c06300ba35442e78d608c2324fc84d89be8bab018402e8d291d9e019c0cd910689f70e5c5e486b70d221a7405a801d284e0e8438e84fb03261754712854d0a26484c4d145d587420dc4031805d0a2a1b6c42b885f0ff620842bd857d095e07f480783db0802199c22844fba84e0e5c2e88bc90d6e1a6c5c4925d0a9214d428986db10ae217c3d287fb104215ec27d8011014e43b4807847508d2382a27dc57d0022029c876806100ba22a449c89610342506c6e8827319950e5e2e88bc9072e184435b86d10a261b6c42b87fb0f4a13ec2a985510d521a642ea894b137e247c4b687130de644644d592410472403c2d284010b7a273a48fc6d112961a6c5c4925d0a9222dc4d58889822625822eac6b70da2144c36d885d106e215c3d284fb09fe154c0f185510d521a6403180611112175448f87131272257419086f32232212411c8587134e40742de85bb087e3e9a48fc7a50d6e1a6c48f89a30de60c8c88d8519109204342c384e9081e26e22eac69b016a0074a1385d50326268c5f0c54d024652122eac3a10e3a18e436886b71712152480e85d497131a4471248898ff6144c4d6811317122f82441c883270e49744444be18d2224fc9a6889c97130edc03180611712097c7228fa69713097cb08491f8aa6258a476c32306ad18461cb84fb0ab22f24289957f0ba21aa435b86990d36237442b87a50ff623b44bc86f30646446488d88490472043430888c30a96247c4da900f080216944eec5bd13b9247e275840f13ba18cc4b348ed9792144c46e88570ff61564abf85510ba21a4434d925d118618444d689b50a923892308c10d0226141c4da43978ba22f2436a86b7072e144c2ac88dd10aa1ebc369961906420d1c678805f00ba09cc121827513ba184467745c38a32017c02e89b5135a043408981610426230a283c51924d90e5e36887030aa217445e486a90d6e144c2ad85530aae170c4a589bf06422374719885710aa1e943d78347072e12ec38989aa872f0edc48f82ed100a017c02e85070e4a0fac20f87e70f920e5c88c958b04e609c4476831719c5247e02f805d1711170e2a98bc90a2615442e886b7123e1b6c42a87af0b860c8412f83468b871adc28986db10aa201428388570ff61e94354893f17f2170c35b8cde8b87018402f8be10e4a170c2c38e830c36251266fc05f00ba17343928b89971209cc19a4bf98d221a6c191892f06e2497444e87010a924efc49c491f8aa61b442a8806300c2017c25d84f91cfa247c389901c923f018c02f80611cfa097c49f47138d221a6cb1245d18e26337c5e485510a261adc36d885d10aa20dc3d78bf91caa23f4368891f0d6e0d1c1a0868b06fe1c7431c86090ba12fe635b86d1123e23f42a884ff04be144c36d88550f5e217441b8bf906fe0e844818c5586520d0a5fcc71d0c72) (ReplayFast.packedGroup 6 0x1c2c89c887910fe03cc414880f104240a482984af01a2115422780670c061004207873513aa11749a385890e3d17be2ab8201017202d42b786ef00c6018402f805d00a615643618f8125c640447d98ea31c3632b4447803309fa03c40b181fd0b5226bc93689c30afa207440d880f20620884814913d0e160fa48d2913e8b5313f436185590dde15f440e881b0ff640c4110900f0e160f848d291f88aaf080401f805f00ba058c0fe85ef00c6017428988dd10ae217c3fd88210afa55fc936891f1369080601f8201125216a42ab45efa11227ba2d4c5a9021a42244f786bd1bfe0c844aa45a980c6017c28989ef1f02053c27a84f30aea39aa2abc557040200fc02f805d0b52144c4f790cb0b9b048c82881688b5302e405a856f114a16a22abc2011252043401f801d002255ec4da8129135a200c40087ad10be02e405a856f016e446c4bc837511ba27bc7c090c92afe0ecc92e81870d460da2100c0b9016a15bc030801d0022007c1008129033215649718f812aaa3ecc13b82731fae3d9c12582a905a2216c708434598a23e52100c2012afe3e04a0480b9016a15bc1a28557138612fc3618f810dde04344a7832112c21e8c81890930e4a1c1c8148585072f18e41cb45a980c6017c7498ff509ee3fb22abc34525c61b0c08680610a263ecc13985fe868b1b0c7c080611246244c28984bf068a3eca100c0b9016a15bc031806100be15647c086c30402248c28990111f663a8c27e8345810623f2100c96f04023e04377810d081e2754319909d0642253a100c6c3098a15242a0816d021a02d4031806100be007428990111f663a8c27e8083068a06641008191069e37fc9e1832705da07848fc87c707290d1626287f71139098e35a8e24840348749d2403f8d36080413194af04021b347c0957f0d36405c131854b0a8205b492e9619007e15d41a286d50c2255ecabe88410f761f44aca4263868a00fc286805f00ba41440b1834520a208043668f812afe00fc2ba90170a1a1a4434d80b7016a029c02f805d003a004400f812902d225bc2a486e10a820644207825123460c749434201868a00fc286805f00ba0804828834d02d1080601f869b040109869699594840314343fb9554807f0d1435b86990d3602d40538557112e3e04a04892311ee1b444f1894f0642239c2f789af007e07f410c857d1372207441187a50ff6512c2d4900e807f3e0434d86b70c221b444f1894f064217bc4d784bb08361074447869900c2017402989071d660804103896d0f62201c4dc82610a0a04bc01f42619f02253c44786b70d3a02e405a806100ba014cb06834312e60dfc1c48375130e1d1c1b489c30ad21cd40b68d2922a253ba01fc32104c609842e690e70d1e211c01f927e930f1a7434d898693731a7434d86f10de6270c4b98987830e49741ba921a92db0c8402f805d0f4a1feca258337201e04340b081630b52208c37886f3138625cc4acc54b030e0dd491e45a9880208e42d485bd13a9241e25d857d103a207c41287a510121f64a25850507820ef419f827d19fd17be7c0806100be14643fb8eb320a239b42be8f0b183a13f42f7881c91cf155c44b8f81068a1a6c4838557112e3e04491894f06420d1435b805f00ba26bc25d8503100e20243d2881f11ce0cda47bc8971f02155c1a28611017202d42b788f7128b27bc05b80b500c2253c1d98f9e91ef02e405a856f112e3e042ab89ef068a184405b805d129e0ecc1c592e104ee353244bc8970aae587c1a286d113c61a6c1a688f6920f018c28c87f71d66414478e48f7929e154c4e18551016e02d4031806100be23dc7478f8d067e25b41d5925d1d66414478948f780c2017c27f825f1cf12296031805f1fd613fc74848978ab21b3436789550a3a15644f4806100be4bf4866461193323e043668559133d155e1a28557120e18442a886b70d321a6c44b8935283608e436d88570ff60c84a0d8dff021a22942838980914b044c80788a5080249744ac86f312ce16a42de898c912f154c4c345578c22154c2ab88970d6e1b6c43087d910ae1e9436a8345127e0c84a258dff047204341a688f6923f403cb07858291ef018402f805d02c207f41e08883860e34ca2abc3450aae15242a590510daa007400881291105155e30888970d6e0d1434d85510a8205b447b81d9040e08142ab83211bfe04340fe86d51107017c02e941c8aaf1a6c2a886b70db6215c3b787bb11061e9435480530aae156444e89b924ba247c4978939128a1bcc19188ed22320e0c91184bb022204543a5821d1092162c39148f78c22225c1a288f693732554368894a91ef1adc36d88610fb20f0442f88210b06035c02983bd05c60794245869b0aa2215c3b787bb11061d1c39a854102da017447b9051137248549d2803908ee019c5c6927c91ef1adc36d88610fb20ef41bf85510f261adc36d88570f4a15442ac88f693730dfc2a887930ab2230a441d2171105225e30885510d3623f4817885710c21eec3ec85591252154c489889706fe1e4a481c69d0d36150437f8368912f225c92e854b120615041948ec0912f429c44b496d80c6017c74684ff1fb923de348869b24ba152c4bc958b208e23da2c0c8610fb2217c41082070b02035c1e048d981e2130c28246118d6e1b6c42f88210c2221d442b87fb068a1a6c46c889712da))))) (q (q (q (ReplayFast.packedGroup 6 0xe0481583bb051650d2786c08b05b53c2e37990489e0f11648b34eef8d6a0dec8f84ecf848a26fa728d2791ca13b0630090cf21e50a7614e906c9d67090c4df4eb18ca21834afb866c9d5f12b4af74ea387221afc3048c5525d6448a74fc4ad094a459a749c1f32b8d3a3e368865b0bf1315612f8c549a7f1acc0de4d199d1e34fc68c4e8f9d1e09dc1398f489d1f3cdc13e8f8699cf015402b805b19cd3a0e35a85490e013a062aa93109ceb12ec361870b0ab2143c88e45938082164a737ca7104862942736c04f09c939ae1c8832906a938ee150836b06ce1a84083938d0c5d38462cb95d29b4338ec7088da09caf011c87f4e558a9a13aa725c64922cd391e03d82ff2be1391637e86fb039138ee0d08da09b3706840cd8d9a9c732d6458f839115f138d6364825f2c1938ce8158381217138b67158f591f8a09c47cb4e2b9c5609fc13a8f7a9c573d0c13c8f2a9c4f155481890932a2e1c1a70fd5ed0e35235696988d49c3338646bc4db79b6e35b270dcd7f1c56067471c4e199c6a06747134db79c3e06747164da19b6e066c6d04e11833e3aba6ffc23d047e2b726b0cd61155208f45344d61848608fc5274d5184ee374a6a6c031010d33c62c88cf09a0b03d40bb4cf1ab7a45b2677c379039533b696482a699c7129479d4cdf83aa4502665c51f032532b6964907a878b0f143804c7b8bb61a92628c3e9091e107a60ec32906ad2fe603980711b3925e62da897897933e3419f8fdc971b010c2dc825097133c5478b460f8b1e183c2dd49ef845a0bec87849e996c614545bd49e389460fdc21149dd8932191a4e7c4c10e452726181826c937f26fc33e92e6937f52a436c49b98aa615f2397d00f0e5e23724dac6af248126ae028917504a525e6028825292db1b349fd49558a26482a4a5d2db2145251640187fb0fb220741e0943f0b0524a62528466923f165c2fc4907a7961934314487d906e21f247bc4650a7d239e1bb9152919b0ca490a83810eda440c1ab48c380a256ba452c5112c0e490a44bc5231d95220e3628eb1107d21460f381908fef433c1354785806603cc0cd80cd0ebb444c0bb4755884600b4135471380f60bec060468f81e6074c0bb4235854e08d4314467782024e322ffc0330ea917be1e387008b87037c24d90ed0032119a2d4c5910c551606325866e8aaf192c315445d8a924d6a12ac1fd079a088ea6d857c8443152c8d04201a5f2446a097c6bd1b8d020e05c80b50ade080409782211252143446e885520621c2c2ac933d05e2221442f8821100a215c3fd86bd00c201740298519121a12ec4d6900f291615ec282850311b2075406a84890e961c9c39c8083237108861118201025e088422e89550a1a237436a8559267a18e4884825488bb088c100812f0442143405c80b50ade055c0ae89550ab2392c030805f00ba156499e845d1d023c3469483451c8d1176031805f0b9e1c4c78f8e9f1cae0d160668851006647a2111c201025e143446e885520621af435480b9016a15bc031805f0642088c37785590e16525c99e863904aa0d1419f85cf1d3d0d16031806100be3ea474085cb09fa1c9212ac5590d7a14343ae806300c21464a1889aa8447080409782210a1a1b540ab851902ba0d3446e88570ff626d44d6811311861af41db837904aa25e495f80b9016a15bcabf822284ab237442b87fb201e100425d87a50d521bcc88c92410472090c2c289dc8443143446e88552062215c3fd80b9016a15bc1108255068a170a12ac50d0442237442b87fb017202d42b785c300c601842ac933d1fda3e5431c8cdb2862252a110c8dd10aa1af435480b9016a15bc031806100be014c22e9619110e255449a8c7b267a4f0c7498fed1f2a16041788497071a13f466d822104a9117646e88552062215c3d286bd00c2017c02e8321068a267ca258dff047204340b081fd1106451a1a2c0610ab20d1438543eb8b2e222a097c201017202d42b7812f07d63e04a048923129e055c086850d0bde27bc2ab86770bfe0cfcb0843eb84021474b0f412f840202e405a856f08ba14740ae850d00c6018402f805d00a650244f7961f111e248c28c89af0b5204bc4cc83eb129e544c13892e087d725144cc412f8bfe223c031806100ba014c1db894f026204bc19f8d292c2a391a097c12f064212ec9b08677022a0faa2ffc4bb0d86018c030805f00ba1414a9b8ced1d023a7c40384970b9e03343fd8e0f201d0fae09891411aa234a409886c30dde0cfc12d82570e1622e443c80d5091221241f590e68b53341471d8f0d1e3e39bc01981110b511176100850d017202d42b7805f00ba05840fe845d2812587c49185570bdf14644d7455793de1b0c4478053097615f440e881f0ff6202480789ad0a0a140c01e8f0711b226642d4894488bb1474100c201017202d42b7806300c2017c2ab86ef08ba1aa435c85ef2486215481885590e1640447d98ea31c36233417684fd19b603c40f0813304421e122f7c51308bb155c3778201017202d42b7806300be01742f785590a1e3e049718e1b135e50240b1926d03fa270c22e837f0bfe15fc40e880f227a05b43478ff309d213b445e86a30dfe05bc1b489728d1f103c4ea8633215117fe491850f135e018c02f805d0022007c257844f081e275412882431ebe13dc73a445d8066223c031805d00a6) (ReplayFast.packedGroup 6 0x1ad418c846d08ea30d461883f1082e013c5e3819f273e2fda3aec75d177e3b6c16882c9184e01cc5d58319062245d40cc81ad036e2fdc5e392970cce302a94bc03301e6018c257807700aa19b42558eaf00ce480c8bb92b318761cd40e88bdf185e122c3ac87610e8e05d41c78132a2eb1d740318bbf1db60b441648c2700e601dc5d5805525fa1ad4188912f178e00cc8ba8017181612ac7579545240630ec611806703a2122c17390f4a2eb0c64876475d977e12bc76d8bab00ca0c6494b86670eba1142897c04702511d7616880770d661ad40258f59186a105c7348021033206b40db8eaf17ee2f1c61d80f30066148c0ef875c9eb3012c35986b522e92efe16882c90d262efa76dc2d105921a4c0688bbf986e19a43154bab86220c5c5df80cd018a303c8978baa977f2efc7ac86b30d6a0c4418b8edb186e323489782c500a2372420b4edb977e4bf435a82a91db650d4a588c171772216c0cc81a11b7e2f3aa58c2c51b9252a635986b5287f014420b54358d6a303c6188baf10b606640d08bc72863013c0944edb977e1acc35a82d11862012c76d917587e2105a76dcbbf05a230c402582c9184e01cc607805525fa1bec35986b50d2a0c4461a8487286a019c0018033178e04a40d7819917ee15148749175082e074c61783ef28621dac3a8817705d6148c61f8edb187550c661987eb22ba15e42e08c3904d210fca1854358e6a1f842bc8c39084e45d4619843f22ba30f42e085c904d2308a5dfcf5906220c5c01b9435177e0b4461b80670e7a50fc2348c34a87f0b4461b82c925fa0c443f5857718761294a1f8693295218ac3338c3ca87f147c29d943f17ed52a6233904b005a0f7c6198e1104d2122420f94938b92308aa1fc1d30d6a019c3c28735178e1d840238129033215e40bb8c3901ea04fc5ef4bbf862e0c447ac943525fa1bec37e86b5287e2ef45d782c51b9215dc5df8c0b095a11a45dd84670a3e14ec5d481cb03a61e146df8ba4a87f4bf4154943e994311c4650543fa87e11d461b543f8d6a216c0cc81a11b7e11d45e95435981e3064897847517553d6633586690d261a44a1a85f90d263d6486c86fd13de0b62a1ac6690d2650d4137862aa86b19a4349866b28620b1431553d38cd619a435986930d220c4421285f722ea09a49e99431987a09ec61151758d661ad400b9174a5df1acc37e831922c2458c03b92eea5fb1ac418b834d25f9507608d8218a5fb4bf418880290d664db4a0e5427a1e24d6aa0ed0f118564d6e1398c44a4771ac491d52fd862e4bf49ad866b086e112c9e593670282304c639857918e94f2e358834ca7571ac435a93ab2787143c2898acea7571acc35886b50a1e144c7fa536798ea2f949b0c4f718dd4d6e18b86b326da1ac46f39349069a30ac13a8c44a69300a41334beb97d6326c64c53118956108a97ec31725cf1ac41a68b96a5c704d408552db84de4b3416c52978d263d66164862a9bcf1ac41a68c7c9b9300b400c8f5c923f192448f4d479a1e3d647cb82731a8d343e6e4827b04ea343a6e4cf2b0502347a6a8d36f13de3842666d06d03e20d9a663cccd1aa2331c13c8cc29aa309ec1418dc8999b379c6a88ccca4375544abc4f119e224a5c6834e4da9f60932724cef304f633f268ec28104ea33fa68cc6a506be18ba686c56d243a030266ece4d1a1a337413b8e489a1b486c13c8cd49a13346468e8f291a12346468e8f291a194afe5828b2907022d1a68ecd1904fe0a0413a8d1c9a1309e468452878c6e0b0293fd5bd0c9e19ba93ec4bb2a5e135a928c52f19c5490621285b8a47b22ec97648b5917622d2909c4bb0a221362847c07d00f601e41b5836f0dfe1a8c2a248b580f6384445a4e1ba05e423c8154dab9b56386a8e1d2130d4246926e2c07700f6470a45acdc51169235646a938a99ef01f403d807919ee151a90ec0b3015e01f403c95bea43709ec1418e40a4270dc4ae54f3f80fa01ec79f520b8d3a1a842fb4483810a120a794c27b05060a047944e19897e149a6d9c205296122d645d88b49aab17246aa4da5833e36ca662cda51c313306662920b19820aac663520b855a0abc68651f1816202bc90548b5916a47c2905c081075522d645a90aea3e3276403d86071c22279a8dcc39110e1469603e807b0c5d460605980af0add454e15c914780f601e46854d2f80f601e48c04d0b86e20daa662ccc51a160acc697513f8a9a56aa88ec6d129253ace3058eb2a227164401582a10662222c8d8906d094e063c233510985420dcc9a7910785b2435e06e90eca19f0e1ca9a95949f8b1acc7e250cd8c6a0b0ca8585b0a1970c1431550c9880a2b3a863c6970dfa01ec03b95cb05ae0202862c2252a8942e60678066a0a314ec82a501984a2405e14f82d698c703440678c62a02330dc3358c289feb090c5b24fed894a12b43144feb8d7e4b44a254fd795ba08fc52e49bf848626fa4bbc633090625dc2d949bf8c6626fa7e2c2d104991a2e34583349f6f08fc52a4fafa2ea0942767c6351d9d3e962868c1f183215d42bc8ca69f3f161c9794f8781a24542711c10d0df61bf435886b5299a388c4d94f819d5e19b27b3c4b70ce93d7e37d8695016657a42b44c9b89ee13d464d4f498b2e18aa7a1c2432ac13c7e36495069e3b272478bd36f0cdd0a1689382849e2b165c32d862a9e27)) (q (ReplayFast.packedGroup 6 0x472a60cc0710e4d08be1178cba8b3719a46b8422f845e0a041128d6a845f02ec878422d896a457a096c22d1ade01cc1128d6b1aca4adc18084ff1b0207e410d85c1174a01946418c19045e35ec0968d7d01d609f46b8422f815a08b4117830103f2166c0168c87223a45c429d9356990f14dc1a44c199ad6359427b8d7f09fe360410d8025003e030424f84a51afa35ec0968c19197504b61f4805b006a457439587e3025a1c82641c2251ad6009400f916f0be6321c6418d78a2df08b46b782251ad600b4012801f262235e427f8d81095a46ec38a81f922de460c65180eca56f08b46b782251ad600b4012801f05d6361494b91bb1b0213fc6bc85f326214a5e1758d8505be35c4643916ea51707d409b523ba47635c486c82811ad548ee16f91ff93de35ba8f5c4f7026635fc0ea815d1ad1473e3338d7085f7170417d8d6f05ea35c41818d8500ae0b7496288190c8a02fc05d87030e0a47162b78d80a2eb0bec6b7807305ea35c41818d8500ae0b7406b848d1291321e2f08d83015a02a405580a522ea32ec65c8c86a2eb17841408d82a2df03ac6be917501c632ec1398d6d015645bc6bc91c504d145be0738d6901c632ec0ea807300aa030c05680a909fe472c6c087350e721d1c65482eb1aea45bc6c251c5805a02b42115175890e122476dcd7b13c635e272dc3c922c938e62468d7c9bcf07e48b74dc9a1b635aa6d0c66b1b0533362188d7c9973017407180c09957075c1718746995301cc174874a994712848b743f387e64a2a650c443254532563338d849923038413e8cba991b12346c24c8b9ad6321e13f8d70990746eca324c8184f60a046b68c71a6f235aa3cbc2eb0f2d316e6b7920f1acd31360ac8d72986b09e413b8d83197630d42248d7c986b09dc65d8c279ae6057c0ac8d7f0af235a260cc15f1ae5305e3328d82981b3594604cbf71ae5300e13e8d6a97ef050c6b481d324e2359a2eec1471ae5175e2ee85d697b7407c4f594bc8e9b0304896874d23b12f5e2bc85731df92f4e28a8b40919736844654bd1a7822d4a540ce3916760e0458b4a6f96262d541c08b3694db29b457b8391163929b61c5838715d5298e71c838b070e2bb2530ca6114c629bc1c88a8094c32984536838114ed2bee57d9596979f40bc5894bc586e633325e1cb451462044c5624bc18a9655aa3aec75d1cb611c46be475d88ea11a46bd4741805a08c4a1e841682931d740a48bc117162f0c0ae8143173e2e1c27b84f517362e84031874097871d745cb8bc182921ac418b834d18262f040ad923a97830c5c358834d0292304c0a08be500ba13dc27a8c6f18f21d060f684a925dd0b4661c8bdf09ee30ca0a4c75d0d620c5c1a692e7029204ec0aa923b05a215e463942d1a4761ac41a68be508624d820a4c3170eba4b9c358834d05522f2c0a48bb323fe1d043f282d10cd619a421e8de7190231b42188c6f17570f8493b42d1862e1ac41a6814917661d749738c730d620d342bc923b08822eaa0a4c3170d620d345e5875d25ce017418c82c905a2316c6158073043a4eac01d923b0292111c21a844117ca2f046398c6f18da015c0ea80f118d6035424483e105d2439a5e0c15f089619b45e08c730aee31e25e0d1bb03f23d7a5dfc6490cd92eee2558bba977b1acc8b94bbbaa8a17cc0168422975f052c5cb4bab88ea31b23b3c0f10e4d1d763588317069a1ad497e8bab175e2ee4164875d0d2e0c4418b82a918b608745e58bbb033206b4105906d17fe03cc1d58c6b05221d9c8e24bbb97561d7418c8311284e005c8764bb9836e44ba5d7cc13019a1d745d582c918b608741408c7d0cce32045d7873523952ebe17582a90f1a0a4a5d5c31717564f2c5d94bab97561d7425786fd04720b6403292fd0552216c23a846d175e0c5c9e54baf83321acc35a8c6d18e20fc420b82a10c4a013c3368bcb087e067c0b5885117fd2eae37e875d04720b6497e86b506320c4418b82a917562ebc5dc81290022013c5dd80c510b6473c39a8bbd256e2efc3358bc1033a0a046104bc1850230325dfcc19033a30225dec0c500de01545de8c8718322fdc0eb819d181218949c68cab194e0bc424c8746977b031403780550cd619a45de84710502328c6108cb91916126c0ce82f103ae458c606874703e6126465b4bbd80de320c64a8c1703ae0bc40ce8747180612648be8c9097772ef4335828117812ee6358819910b60d345d94baf829e27bc9ad4bab8dfa1d7411c82d900aa4bf418c831705522eac5e98ba50cd201bc062885b239e2f6c0cc8735175e2f149028bd709324e7c5e181df0e8e0bc48f58bcc975f0664037819d17864adc5e681d705e21d1c903849917a24e345eb4bab8d620c6418b82a9069a2ecc42d81990342067c609939f17fd1d765df875d175e0b146e48bab0d661ad4a1f84af00ca2ee42348bbb1816199c25384511c22108a5d5cbbf0eba2ebc1628dc917564bf435a8319062e0aa4a54847510b606646df8bcf033e4e7c6014bf7994232325dfcbaf058a1a4c708862b259a199c3348c4d04f632a25d7c75d1756015437e831906220c5c15482d9175e01ec03780c50062019c42d873503322efc61b866927a6481461f8c31187611c424c8c35093645dc5ef81e30e8e0bc41778c2f184607ac0309294977f1d745d783170552216c0cc8bab0d66) (q (ReplayFast.packedGroup 6 0x55046b481d322ae53bc39a8d810e8e1c5464645d780460074117845f0182030c2fa8d750bd635b402c81011ace01c405085d71b0a173c61a84971ae24acc6b481d31ae6447c1e488190c8a55022ebc0230bd635b422f8edb1b06175c6b786670cca18946b88d7d1af609dc6508cba8baf00ac0808103020a117c011801d045e03045d285eb1ada3b6c6c185d7107a030c2fa8d7500b2359c03880a105161c443528c090e2a36040ef87510fde21ac3108d7a981308bc9ab47118e224d5a22fc45f0bd635b495b8d7d186a35c49e089dd84f6368222fcc09090a17ac6b680590202359c03880a1223e1d4440c87ef13ba361422f84a31e4d117e0808d6700e2028424285eb1ada01643a887ef13ba35ec6c2848500e2028402c87510fde447c40c845f0a4636042548f279af2173c320445f890a117c1f483e31af235dc2158429286a32ea4eec485095612b42538d791b0221ac6bd45f58bd635b402c81011ace01c405081dd0bea1dac4ee8485095612b425387511af236046bd87ef10d7148c43549dd8bea17ac6b681050206008c5d289dd0bae3b6c6c14297a1f60a5a76dc22f04f209ec6b88cb9197527762fa876b0202359c2f58d6d005620f44ee8f271af5277601585f513ba4c446bc876b0202359c03880a103ba17ac6b680590206041441e87510fde0fa402c822f174a117c28f907b0d4a188c76d507b8e1e15c24eec5f50ed604046b38071014207742f58d6d00b200ac41e87510fde360483d8d7b0a46117c1f489dca0f7359c793c0590c4a3b6eaac8d6e907b20f46c0849513bb4c446bc483d845e192c2b7476b803a008c11780c3256e03042508d7c8beb04046b381dd0bd635b405080ef003a008c1178d850bea030c95b80c11afa127424f8d791b02173c38284f31afe1dac41e89dc8ed74adc6be849f1b02126c6bd852321de05dc10181451ad117d66c285f50202359c03880a103ba17ac6b680590c8e447c40c876b1b023b6c2e785c71af2360c4f1842f1af610a49508d7c9db71c1405089dc8ed7191c01591b31af235cc2f58d6d0b9e01640808d6700e202840ee874b0e721f940a394271975191e24b84931db517d66c285eb1ada0164080822f0bea1b44323848509324712323c5c11b0a359c0ee80710142447c40c86470e0a360474f822f0add17d60828103174a165c35245ed8bda17d435240a185ba00a487880a08bd700a487843158bd6578a050cd6d05da35d4a8582ef1b0a02846f38d80814335b41738d6f05de36143128d7b05da35d418a83631ace0d3c1708d71045e008c16e950b197232ec00e92b31ad2028407785231e4e1d943b587390fde117c0039156862b35b41708d71045e008c16e950b05da35d400e80c105ce35bc014907b062a0eaaa85cd6d05da35d416e822f2a160ed41778d85094e35ec2558d7907d212b46c082e71ade0bb46ba80a101de0d3c1b18d670a463c9c3b587ef08bd542e177865d1b09541e38b94fb8d3218a2a77c05509164adc3a5873922a1536e2bb8d68a7a70ecc322c7030c894a4e2468497092635f46bc8d7b00fa212a8f4d2b700cd473e24682f10e95443e6ba81e11aca075c85cc1431ad11d762e089e30eb9320617c910e8e7b1cf46b6911d0fd730d46b8473d806e0f8424b85c1083e1fac39e8c81217235c2640c2f50cd632046c15157819a019a88ec4190c7219ac2fd42eb85d6078c0ec8d651ad205142b98d7e85d7125c175807322ae44742e7936f1ad9447603982eb092e016c95b87510fd61d1c39a911ca2af016c95b87510fd61d1c39a85c1223b455c4224c1985d60a4a12ec22f05ba0b9465c8d70845f44746be822f252635e42438d7b07ee12346c28649262108be88e8d7d183235a41178d7503f24f2a117d11d1afa4adc12e91cf197630646b4822f27a63592117c22f1ada016488e8d7d256e47a40e882ed0e961e0c19f826500161c9a8f4d2931af201c46b381ef03e635946c084f5086a35fa8e7d11d1afa4adc1178d6d239e01c400080091ace07bc0f88d651aea47a48fc51cf845e35b4a1a94db1b0a08bc6b68277239d536e88e8d7d256e4a4c6bc822f1ada01640e882ef0e961ce4a5dd151295310a46bb4c19a23a35f495b822f1ada07440f481e703d630646b252b781a2035495b425d8b824a4c6bc825d197610ac6bb92931af2278c88e875c84bb0974a5454b1a54635ea12ec22f04ba35b2a54d2931af208bc6b694a91aee10a4a1a54a9845e35b402c81d122a21cd412f87590e8e01c40048d67026607bc6b2543584f6360aa13c067000e107a949d11d1afa4a4c6b281e91ad24f4e0fb93cb8aee3602949d11d1afa12241178d6d03a24f2c6b480d509fe36040fc81f3183335d46b3929305da0cfc60c53cb83da51929e0c5dd1975447688e8cbb088e10c46bf8d7909e613dc6c081f71ac94d8613b8d6ca23b08bc6b693611b0609dc88e5361845e09ec6b652fd8c4a35ea977c0d3019e4ade6b48c4d197508be95b8d650bba08ba95bc22f189a35a495b843508624b166bf85791af94ade6bc822f22df35cc0af84f71afd44763358d70990f125c6c2422f817609b41178d83017643c41128d6b1ae6321c309834c990f32ec6b9827d1ae20f541e48d69045e360c65d80cd1aea074405d805526f227bc1368d6b1ade179c2f08d791b0a125c641cca90e72) (ReplayFast.packedGroup 6 0x4adc97785d91afa35c405f85e305f20bcc2b48d851ade173c75c87ed0cbd008e0008d79052e35940848d6d0692360404e8d6701de007401180a103aa07840988d691aea31343238cbb0c8a36146bd85cf07d205ec8b58d7d108a1f9c83291eb1ae505ee05580bf230641541d18185273d02860848d6d05f635d405082f70fd50286050817b05ea3612050c2971aca04246b682671ae60bec6ba80011af213dc6bf83491b02015c050822f0ea21f3412f845f1ae2396c1e493d31b09117e13b845e84cf0a5c6b280a101de099a17dc2971aca04246b680a101de0cfc133c2671b0a05ec393426784ce0a5c6b280a101de1c9c17ac0011af204246b685cf0c720d246c0809d1ace0074011822f00e601d40d18d6f1af6129429d80c122e2189c9f84267821235b41a48d81013a359c0008d79045e02fc133807300ea35bc6bd82ff0a7636142b886270b9e4fc40d14267852e099c6b241098bd6042417a8d7125de0a5c6b283011aea078417d465f813a359c0008d790a3e14ec9c88d7a8c8f12b438a91828c8b129482845e5894a176e29d84668bb30074011822f01864adc060849f1af905ee039807525fa35ba04ec09d02f5117e0af8cba813b17646c2809d1ada0a5c6b281db00e200046bc80a101de0074011822f05f21dac22f80c101d635f42448d7309fe1c9c6c0833f1cb635d222fc5d91b0a0a5c6b2800108be35e20bdc5d91b0a0a5c6b280011af205ec22fc4ad28c90d260008d79052e13fc6b2417b800235e414b8d650bb236140bd809d1ada0cfc6ba8de728c905ee6b8817b25de02746b68349000235e400e8023045e121424480c11afa03943af417ba5de17646c2809d1ada0a5c6b281db000235e4077822f017e0c1417f8d751ade0cfc1a9845f069205ec24a851f1b02197c2b845d9813a35b43f585d9017e00046bc809d1ada0a5c6b281db01de08bc17982f71ade35d41a9833f09fe21946c087810ec647d40bd45d98bb602746b687eb052e359404e8d6d0bb235cc19f8d75000235e424b81db014201c402b911f1032173c11793288bb300042ec8d788bb700046bc82971aca0074011822f01864adc0608d7d093e519204ec09d021300a4135409d805243cc6ba809d1b06176c2f081088bb3125c1a4c2971aca01c40ed826781de02843934109800235e46c28497052e35940ed807100ae0284077802b00524d246b892ef21e227bc3a480bf1ade1d8c1a9817b0a3e0d2204ec297000205b4301809d060617aa04ed5e7241617dc34f810a8003191465d8001052e359400e802304ce35b419f8d75013a078c0ea8d811ad212a49598646813b0a5c6b2800104ce35b46b9833f1aea191465d85e5013a170402b80a10056005400e8023045e2e9438887691ae2212c1e48d7d07660eac95b87030da2533c13d8d830bb2177c3528d850212359c038874e8ed319143afc27719751c4617b864784ee35c2133c6451976027401485e704ce360c1418d708c8b02742e08001052e35940148c4d1ad2075432386451ae9191e04e801d004608bc210843700d6360c06082f7060235c42f6c2791ad917962f285ed1ae917962f28cbb013e02742e08001052e35940148645867e35b48789175199917b62f28cbb090a0074011822f00d603041828d85086238e22f2c485013a008c014822f0bca02ac2f68d83050609ec6b8915f1ad917b62f385df1ada361413b848d1ae227746be45e5845e43c46b6827b04ee360c6b885df252636122f1c2971aca0074011822f0bc50276015809d0845178e8df80eb1aea457c19f8d6c813b12746be92b7052e359402b8485095236040f180a1094635ec03a87470e6a13d46bf8427086a35dc8a88cba800300042548d81052e359424281e3093a35f495b80ef0142128c6bd80750e4d00062f190650e7617d465d809d1ada00046b892ef22a20a0c3224001805208bc00082f50bc902762fa8cbb0bc6419439d82770bda35c404e80008beb31342188435258a35a22f6c27b2976360a2f1c2971aca178c6ba85f5013e07540008d691ae2313465d9361060217b22fac2971aca03bc09945e3852e359407781e10265000614b8d6500ae0284077802b00020be417a82f705e636146b68d751ade078403985e30e964adc6be842f1b06171c75c87870ebe47e2000c2971aca0284077801d004608bc0608cb90186039c65d8d6903aa04cc39390650002479a2f6c2971aca00a45d281e303aa076c6c08d691ace480408385ed04d117969498d850be609a22f1c783232e3ae222fc7690f961e5410f833f05220c248c8429788be0a5c6c282f91ae20c0c6b6827727810a5e2fa845f0202359c0388105020602845d285e51ae20bd46b682970c8e177465d827b1b061c442f18d788e2335b402c84970e924adc88e8d7c8c8f0a5c22f85e51ae20bd46b680590202359c2fa80710142191c3a485dd1ae632ec06690b8852f04046b3845f0bca35c417b8d7505e635bc1a982f51ada087c05082968bcb30d46b685dd197600a40818105174a0a0c6c1826b0bca31ea322d4a91b0517d622f80bf0202359c00e802303a607746b48d75189a4acc1808cbb26c235c22ebc5c113c5117e011801d045e117c06080c30bea35d42f58d6d00b204046b3807101423b6c6c185d71af210a421784371aee35f465d803704ee35cc6b883c92566)))) (q (q (ReplayFast.packedGroup 6 0x1c001809d1ae203b41728d852476305a004c0091ae5008e1a686e502c5002600182ed1aea0b846b883c905de361404e80ab045e192c1d94007813a039c6b8800305c635d41708d6d19223722001c0091ae208b465d82771ada00246b88003045a32ec0038c028013000c0048d79013a02b405580a5045e03ac9498d7d1b0a121c0118d7b1ada0fdc76d91a71b05008e0048d79091612346c08d850be60a5a004c22d0912125c24a8d7d1b0a008c6c04007844a0274055822d197609a40038d710506360c79e85e1190e35e2003c09d015608bc07592931afa361424485f31af1000e00480031ada000404e80ab045a32ec878826d21b635ac1408d830bce04b46bc4003801200046b2809d018602b405580a5045a32ec02a82771db635c46c18d7301d6039c1e48d7d1ad207540f187470e961cd43f2915102f635dc00380030e4e097c42284291af1078e039807118b505ee04e80c3045a019c65d40098002359404e80c3045a32ec02a8d7503c205ec6b881e31ada0cfc13d82731b0600246b541e382f635c46ba822d197643646b58035013a00046b280eb1afa0784061805513de35bc654873923d105ee1168cbb04fa09dc0bd8d6b044a35b20bdc09d015608b465d827721e235b2084c22507e5002600487470e4e1cd48ef4009813a00046b280c3045a32ec03980091ade04cc9ae90651aee1cec8a84001800208bc09b409d821205ec084809d060651e404e83031b0a04241168cbb04fa35ac1418d83085e10ec6bc8d770e7a099a04ec109045a027465d41099ae20bd46c1810903c635b42f3936e83c70b1c6be8d710212018c11781e305ce12342438d851af60be403e80c085cf35c417a8d83192a35c41fc82eb1ade0b9c1638d7d256e08b465d805508be0bac6b7821f1ae635c41fc82f51b06027c88782f70792199c18e8d8505521e5a0f1c2eb1ade0b9c1168cbb1ae60b1c6be92b71ae204241fc8055090a12a42558d811b0a117c5fb81e31ac9117e039894885d708b465d8d7304e635ac1638d7d1ae20424031822f22c615c425483d529b63602163c45f1ae1042617a8d830cd60b1c17a8d83045a32ec1178d7d05d635ec0848d6f00f6457c6b692a326ba09cc6b541099af20fe41168cbb1afa0bac6bd85d9021235b4173859b181a1caa084c28b05d60b1c17a8d83045e04222ecc28b05d635ec6bc8d7d058e0bd46c1822f0bb235b4084d34b021218c22ecc3f9045a32ec8ae87e321f60bd46c1821f05ce1cac3338d731b0a443c60c82f7229d166e244822d19764adc02a8d73079235d4887833f19521e0c75c42eb858e08bc03e915f1ada35e41168cbb04e635ac1758317233241fa175c22d19760bd46c186671b0a35f41398d6b174a15c41758701059e16a412642eb845a32ec1398d6b0ae235bc1758d8109124adc1fc92511c1e35da2b8c2f323b50b1e6bc83f905ea360c16386ff0ae2199c6c2859b1ada185496d459b855212141168cbb04e635ac1628d6f043e1e5a2b8c2f507f2360c3338d85045a32ec3358d7d256e56c424280550b3635b42b88d6b1ae60f541e48d691aea075c4f78c831add166e1168cbb05de35cc1ea83c91ad235d40eb872b1af612949e54571a2aa4b32163cba5058e15c4ad842c785520bd41fc84851b062e943338d850e020b1c1678d6f1ad608743cb4571a3c235ca22fc2f51b410fe617a8d830cce361417d8d6d0b9e35e417a8d83085e10a43ae8d7685f717049b742f5845a32ec13d82811ada43646b5422d845e017422f8d83116a08b46c282f507f20bec6b882f90ca6030217dc3f9045a361422f8d83116a017411782fb1afa128406083030bd90bee1fc822d1b0a117c6c188b500ba08bc2b8830305f603021fcc45f1b0602ac0718d7107f235b413f8c7087f3117c6c180ad015622d476d42f588be360c45a83f91ada0bd405580ad1db50bd622f8d8307f208b46c288b5189a35a402e822f0ae235c405082f91afa0bd406045719ada117c13c8d8284bb010c8a6422d88be360c11685c50bea35e2116cc271afa09746bc849708be360c21e8d7707c2107c3f48787045a35b42b880e5116a01741178c351ae217746b2833f1aea0bdc25a80c08ae3039422f8d8300ba08bc75c82791ade35c425a9162845b08b41fcc45f1b064dbc9b48c8a845b09746bc849708be309c6be843d1aee0f8420f87e500b618e46268d69000208bc2fd822d026e359486c89ef21b607546b88d6f1aea4bbc654422d8c72117c12e822d0bf50996172874a845b117c6c18c271afa039445a822f045a322a12ec63904ba127422f866c84bb117c6c188b500ba000412e8d7104f209fc6b68d6b0086089401783ef07f22e3212ec45f1b0622d412e8c4d1ad2017411780e322c632e48af8d6f05ee35b4039821f0bba35d402c8d6503ae10c419f8d7d04ca4adc3c191ce88bf117c21b8d7888bf17748b78d648693129c17c8cb885f731346b482f5895a4f2a14bc4a908460fbc1fb94b084cf4da40bdcc351ad9042618185e11d7902860758c80804732ec01180a10b35008e084822f00460be48b6410980fa22d46bd8d83091e10bc6bc40a180c24d82011ccbb1ae209dc6b68cbb004602769bc8c0280470c0c9b04001805600046bc809d1ace008c2428495091e36042ed8d7a804704246b683491b0200046bc822f0046) (q (ReplayFast.packedGroup 6 0x289419186f30d5e0ddc5188a4d2402219c36183872062440c384863906e60dec5128377146228248ff8a4d1e920e1cae65201949a1b0c82051ff86f60dcc51283771462161432d862b263a28626becd7d06f657f45228a0906e6289419183771462090c19a87a32062440c4258a4d0f6e0dfc8ba91ac88fb116423e4d7d86f629246be837b14120dcc51283230de642743198a4523eb1644b104d7d86f60dcc5128a090dfe04346be91eb821a141a6bec6c706461bcc51f84bf1afa29148f4c63312a542e62c885a90aae18e485c51e78d8215548514c0d981a0ef264ac16f192a57cc2ba94d90f4547969839302a3bb0e048ee8e34a3bf192ca2a51db8f76203c1ab868d0a4d1ee61c087b9225147163198a14a3731aa498a4e518c2a39428dbc71b104246ae2a88874a33314549814fc38d76182436c4f559eaa3f0c1388f92a32f0b7c0698c7aa3230d340b2518d894e119a8b8d1710b7144ae145912aa30f00ac00c8128a24b004400e805d224945d61458e10992b05bc0898c94a2e3489412485bea2df577ca74516d885e4902506caa1141a044c573515f9576289c0898b28943b283c50e51258252059a002c19f0009283e8928a330722283a8aec38b070e2a828aad5c11575453e379838107e944ae18382d4a2530e0460e5125870e0e0450d511d840a5652887d0312569442e35686af1579441616a826f1a1143ce10290cea10728141028ac0992b420c64a50efa75e1dc2174c2ed05d23dba85dc26f04d20c0c2d450b9949a292485bc6c127d542c60cd959494df4c1c19c4a6d94da29ba83ec66f089219c283dc1ab08ee15fa828c103251540f61c8870aa06f0e4441f50198d861b2c58c4fb18ab22de2092c11d024a00ba7c0c63328dd32ee0748cba8f0b074c3c24ca383f2328a7bcc6c328bd38ee1b98e3a9ecf0de4a604f438c163d0a7b2c379278d394672887b6800b07740024f5f84ee4af279ec5191a2d1f8e02e87e29e6b0b3485b434980fa0d22747c5971d1d25e61158978838f0c5c0e34f27815e3d7a347c19b0d1d1c4e0308712804f1c0c9b1401b804e006a787c54924312fe60378bf8832f07bc0cb4f0181be39a2290c6f30a413bfe3779436908f1ab44234ef786ea576a340c6af0d013bce35492389db71ab4a124ebd8c66514a75cc63329f920e635788389cb718d49be4e519ee6548a00dc013003539261bb95ac9c73152ca214dc986e23c626d0c0db1cd1361635486af15ad360e06d93248bc714ec2f14d81809a42ea6a6c2ad1a991d3e0f8929483cb0794382874e86030c0413647e99c421fa43db4d7f880a1454728452590d251c440a875b0a4920f641e82da9afb14649344d7ba7ae1b7245cc559117135e628d9373295d35de3d983429aeb156468e45398d461a6ca63853920dd35ce3648c548bf710942fd4d71863635be30d8f669adb15648dc4d6ba24a23726b4c317107a56b26b3c4bb0d7a145436d948b10ae215442f87fb100a2084909900f0a0a23642bd803d03aa045c06a875723193596035808b01d9356622b919b08a934a62628be09a3b081446a4d17824a10442744d078d860e1c89992d32145340e20484e499ff05bca784cfd8d524eb2666c5871e3d32ee25081e29943186c33a45db86ee176a64ac11303491a260ec81d70d11197606085630cba541a648c56323b1323604290370585322e1ba8220990f040c1994c838c6e208a640cf810ce931ee039910a98e33bac6df4c5b84be181c7d04c4d9ede0d4c7c44c358b0e17d2613c4bf08d611cc2929095201d305e356924a981b42c41a14c098d7e300e354912a97ef090c4ee4ba58de60ca442449dd8d5e213c37c882d0f5a1a2c2d64949a5d2490a439c881214521ae28988dc90cb143c163484b870e1c2a422d07f013920f680c824c8fdb462431747eb8bc227220cac191032a07cc29f47e9860247223f3c61b246d0976162825c8fc7038467047cb8936119a3adc46908de21ca2ffc0f30bfd0a460e580470391073602680490399087e10f875b052116ae42686830b551e561b982a122264e24a10478786ee3a0a3c1c04722091e0631b863315191dae31b8a908ed318bc3afc4a71e751d760c392ff257633ba2f5c2430bd60cea39ec6132be91cae395873d1a0609cc780473d84fa09c467f472b9dee33f413b8ef285b30a841b982d88e231abc82442758e2209d4724872b0aee3de2395cf3504f6345a13acd1d050209d469485771a491c463888eff1ed615dc7b247118e221cac1398f0f0aee3ee2395cd070aee357a388cd591f611b965698a5726e22b5232fc64907d5194e18b86748c8f193c8db45f5880a4d1a2f9c683207917b61bd81c88bd7361c2d745e780fa129495645e383e6540a2eed5830c55176e18b83d68bb30de41b8819082130184084459b8c6e46aa2b8c637010a4cd215dc2bb230e0cd222fc40f09d21a7c93943f98d32496a1f9c4650c510bd683094b4852f0dd414b42ef854a102c8eb42eb93de412c2fd42e78c2a5822170c21311cd0b1e25d840509ad0a5e92e950f1d2644a2133c1f90add0996150862e845f0dd444a422d8de21ab4aa341e3860a4ac20bdd07d063904b60698264813b0de41ed400983e25772003c0d523c9000e02595ae800300246b680011aca000c04e800721b235ac94b91fe800f00246b6822d1976) (ReplayFast.packedGroup 6 0x47f497acb9f189e09cc61c52ef8b9a0de4030805d0022007c38091fd1c8330ac9ad8b969c7f248c4d7820112e5096e194825b071e0d0a66bc06100ba38fc7208cd504e2335a720c27304fa3902975c5cd06ee004400f91fd0e014b161258d329c7f018402e8e3d19a609dc71f526f9c82335c1398e3e926b1734030805f00ba569474883cd12693e7e2e6864b24593dce3038dba9eb755548074f4f8a9249ba74ccf110342331a74ac51f08cd39963198eb29a4f018402e827d04e2349a6f8c37b05a5362e11c92369aff1bc4426458f8b1e3a626a2c5131ad517ae2c385ea9a8711143384ce589761bbc96b4c778252058a5dcc6331afd17362e6834d007e42ba4cfc5110e5d18463198f9e8b9b267c30885cd177221ac42b87a500be017463b8161021a24344b0893898ef07f4486886b10c21f64289806100ba0f04183893918ee506a5dcc0b5014e017c02e8519257605a409182188b9b267c452805f00ba26bc28c85cd2575267e452899f1246145402f805d11ba12ec42b87fb09b2043498284bb0a2a237442b87fb09b2403c01e810d10be20844cf80b5014e017c02e8bc90b062ee47c3873721c6058410c819908ea045c07880f31b1606b4732499f914a184402f805d133e043401f816702c214340fe808319ca15446a186bd0db621843ec94c90779350e30888a5133e017402f810d02c2059c28681fd19ca2ee42a88083007e253c36583210e360dfc60682730f4d3396030805d0afa207441287a50fb20f041838bc9129e512c63bc2391a652f2635e948a9773018c02f805d19ca13fc6a1499f8c2222944cf86ad09a2017c02e801d02d2059c89281fd17720664aaa8d4518ee37c4965885a933f14349f489ad10061eb44b0894e933315443c94935926a018c0308bc9067e264e27b8f92926b017c49a8e8d131b13dc7ef49819eb63d3a49ac06300c2017c49a48a58c3e229249acbc91d29229698480829087018402e8d328c23210c4c98615126a3dcc4cf86110022007c12895fd12fa260420088a4926b2664030805d1a8d210e4cc806300c224d44c688431e9e3cac7adc5cf1eb5210e421861b25e92636008801f1ff2210a49ac611126a18e435d85c1258a210c30d898d04be3f0c2c394e09087266403089351086184296dc4bb26254b16ab186109333266401f908906992666962899f1ee6264c4cc86109ee718547b94999a5b6186c4c68587131a1af44cc92eaa5b721ac42b87fb0a1a4bbc4c692db23ad4bbe35e89990b42161c975d2f52685266697586119332184485752eba58a267c3018f732ac54b6e200840f25b53eb6030805d1f594ba62cb865b27e14b6e8078980a5a709f46934e978b1e3a5a962c70301054af610a9556a4c30a941b6520b809e53aa676d26124c90d96352836519d91d0e350869d0d4617f43a1920aa577017499952b78c5218bc17f8cec9db73b6c19b86870d1a4f7a813c607204d4a0e30c851b2505117e28c845e90ef21dc1a352b58b2a08942dd4c55870231549758fc29c6f0c8c3d29119109208e42c285ba9b7b36f40cf819d1c6d36f6000819b1b794ac603c93b0a2e71bf41ee50218aaa2dc2792cf250af240826d3c06f00ea369a802c537094a0fea7fdc37306cd3fe630d82509fa31aac3568b649f8f40b42754ca19f9213dc7e3497189ee13d47e8458f8b1e13fc27a8ff88b1f3fec27b9004808732848b982250b1e089413495830086092c4b88250a2e7186c8b952ad824a13a2951c4bf167d101e26a803d080d4a863528b8d899a132c017458f808609442c78b8ca52f0ee43d04ca1844a010c128843d21b232828b9c04322e503fe07f8dbea5270994253888aa4d30124128525d8dde1bcc59e525b8c6648ca92bc59f053e18aa925c37305420b5a920c18f23e3133408550b580f64e1250ec0712169283e50e8a0f144d3c8697486d69b830dc41b34d198c0e182c52447e38dde510232ec65d1e4215cc791465d8aea3c8a296c23f2a3501160228416878f05b43f183c705fa0c1432e852c98171444568465d8b3a1194318452d82da1f8c1e380e103d608640a682fd060a02c40a0805d181618ac31685330d42167c92d43c781c207ac02e8219079a0f1c296865d018237048f8465d80ba02cc231865d076914b602e852d1a321a7c4834d1988c6151c24f8cf7895a19c2296c0c124824a9403e8cf7218e14b434e86a11a3149061ce80c1254a1a8caf44c0b860a0bf460585ee8fc7038402e816d0a961f8c920924b00fa078c92b932f0a81495e0b687e300ba0384925807d08ca14dc92b86a10d26167c2a5805d02da1c040a081b924b7042c034802ea4af05b402e80e10fc6492c2a5924100fa078c315524b8a9649042a185450d3e18c40f187152439490605984630a8615148dd869f0c611f8e2a580e100ba01ec3f184630a8615148dd923b8d3e18a291cc7191d5e1c6a90cc1c5039e152c7ea512780e60b7c3a54dd980e601bc6ec4289a24e0a228b8c61b22e2577c2055201a4ae4e928ffc4f309ea3a528f4c69d0d4217e285cc6330c6e2a5a667c243199e35f6303949a91830dec1b98a2514120ddc5188d7d148a23043f38239059642e26bec37b118229243638d7d147212ec5048373144a0c8c37991e891830dec4608e5123fe2914a1682cf11a147fe319837b1afa28e425d8a0906e6))) (q (ReplayFast.packedGroup 6 0x18cc6bf401f8472252200ec4af20f1004605b85cd00be017400e8011007e095404180530a92152caaa812900c21af436d885f1042007c0b181fd0796088a00fc0b700a61524041955504aa152c03086bd0db621543d788570ff600fc010801102ba007c200843f082e3dc47ad890d1272407491594d480c3253c49189af078622f200fc6bd0db6217c410801f00c2243449c941b0472090cace89a680c31b6c42b87fb097626b405384d6803f1734031806100ba004400f857d0b061544257871b08a20f247fc872a814f00f436d88550f5e215c3d28011014e43b42e683b700c2017405a943b113a0c84a5a8405116225f445b825f29aa0d1c0eb8cdf0ef6330a05ac40524ea2462029c08304aa173401f80b7076e02d40298923121a23f44898515205e215c42f87fb10424664a7a85531372066c6b340b5817202d4031805d0a32043c2b484e30e2e114c332844e80a7173402f805d066626bc4e180530f461eac8498801104204c40868113117a084c0b1850d2682154c4f24131935e12f44a640538b9a0ccc041803f017202d4029911b07a625ca029c33304aa17344a789af111222f4267881d100e1ec41098321297a270c25e888f010600fc1db80b9016a017c02e8053021a04540b1850d0ad21b2c2a989b90e36531c28285030af603541e489730262337c244825b0f4234f2267c3330b9a084c4e186f1135e502402f805d0ff6203c267810d02c614349a090290aa61d6a267c7fb13590cce05b86fb28120ccc2ec43d38ad2531a199c083007e1734010801d003e1544289871b298e133c35e837f06661b6c35288570b0a1c9c37883d306461482393c93f1346258c25d8ba48bb3020c2ec893f13461afc28a86db20f2215c25787a5296a3e7c46f45d98b9a02dc2a782130106095401f86fb0dfe02e405a806100ba008400e801f0de215a426795550d7a1c6ca6386db06fe0f2419988571f5a3e1435287bb02ae161490c932d07a60c8c1aa960b1e410f4e4ae892f097626d21e7c46b20f1095605b85cd017202d405380210022020c12a894f12460f4c10983cf0a1a555495d84e30a9243b42b484671fd2270a1e9c5cd016a017c02e93c902c2532c28c810d1c7d0f3e2e68213126a22f428c89af078712ec08993e684ab1734041803f00c2017435e85130db6217c41082550a320f3c0fe83c30afa486c2a883cd0e350f3e2e680830d7a1b6c42b87fb00be01740b094cb021a484c4868dc712b90f0e2e68011003e07f42be85510e360f347fc884284ab1734030805f00ba05a412a95a4816f018402f805d0022007c05b83c3079e09444218d470a320f4c0b443cf816e103c30d92eb0b7d0f0e05b86b50b9a00fc041922907330f0c380410f8b9a02e405a805f00ba058c93683cb228502de05a806113aa555405b8399021e0a0c13d83cf26d605747c143cf80c20174aa88c4519d1043e1cc85cd079e0f2c08743cfa5d60e642e68843079a043e1cc83cf13aa02dcaaa803f01061c6c2a8810e87a717341e6866723de1a4438c8082879f1734030805d0022007c1bb83d107a64b121ccc0b72aaa27542e680b5014e018402e801d0022344c1cc8157007e020c97587270f8e0ddc2ec83cf011e335c3958f291b3e207a3e3d2eb016e01843e3827b0502308c38047c793aa02dc689839902ae00fc04192eb0e4e5554087c7c7103e043c4d7894f1246221608993bc821f043c49c890d2836090c92389a6821f1b7442a88050f5e217441b88570ff61af483b81ff01a2014c25d943b133e26b4281888511fa00dc1f08f87021e122439a87391c1e1c7c12f858d06560d0c8e78f1e903f17341db88bd11521af436e84bb1792215c42a87fb100a26b4282803319bd1f1e3e388bd0d7a41e23e3c57b103a207c3fd88590dba26bc9df89228e4f17341db80b500c2017400e8551298e1c6c0c883c919ae1cac68480330aee076422291411e62066c1398ec48733275463b40b7a5d633643e389d51a4a055c693839901aa018402e872719ae02dc3808b8f172a221e1388b90816f173405b80b5014e017400e8011003e0ddc2ec837111211c9e2e6806300c2017c02e91e107922e645c28b91170e2e6c0f082ed067e03c424488870e4d224604782a7197a33044484d278b9a018402e8b8b23c21caa692ccd91a27275402f805d003a00449864cd98f8e057466c4ce9a3de173266cc5cd00c201745cb92eb23de34ca3e3d55513aa02d402f805d18ee4bac8928d1526d6349a1ccc9d5017202d48fe856f03fa00740088c77025217340fe806100be01740b0803f25d60e645c88d25088a478468443998b9a1c0c030805d0732111468483c90cd21c621ccc5cd076e017c02e8cd919d2344c0ea80f104e234e41e48d4905da0cfc8fc87c7073147f60fe89d50b9a018402f805d18ee47f40b0803f01061c6c97583c91a1211146928d1304e234e28fec9d5264131de02f805d003a004463b4d9f8342066c6cd82771b3d27562e682130b9a0de497e892323fa25cc379924713aa4bbe1218633111947f697e89af0b9a020c977803f298e4c0428791fca60302e405a815726014bf604192eb25de144c8fe8157260a4bf4030805d1a1211147cf53058b9a0de499681cea5fb0c5c2e651fd8b9a0de48fe8700a5d7004400f92eb0495349e6938d3aa3fb018402e8011003e) (q (ReplayFast.packedGroup 6 0x273a8fec6af25951da63b4862a8b571aac2d5494b8dde252a3aec54b0eb9379e2568de685df01ec17745f38dea17ca655c0d31955001e0ec80068e83005c3a051f98d5e516a446c6f31119476e31a9518934722ec4d1491383ce23da20ac3a9074e244a008c8b50c06103c2a6840d082a004401751d9824615342f651d5913a2f824e9c0a913a533fe25f856119fd47060b681a6a37f04347a751bb82d603e40b45199916e1c5a8c4c20f11cd340e28c84e70a32340c092517d90b6352a0bec17d026a55ca8b8c51515953fc635f86bb161d3aae88c944b15d536de3518e929b4b0ddc7f881c6950323f41628bc494c7298c54047438d2e1d0a6cdcdb71b363694755516f8d7e51627a5c60b1e9545ae28a8acca2c714545805161866249024f4c60b0daa27a2105c1230a322f84264820aa2b34e6494f4845815602a40568215076a21120f2c49903c9451e28c896ea28718dca59488f862e223a896cff105a5449606d82d6a203219c818938b071615d41fa418983124b8a87cc23d2835434e3d187af20e917ee2fd866ca16b0ed41ed50b381d232f283fce1b16a93e7e7cf8a68a0db1e94a5a45998b3217e282cc3d707b2083c4544733809201340e745bf8422073a275c7331ef1105600a84150b7e180c20686b3116a16e434f869909d5413631b8a788bbb09bc2ee5045881e3fca81fc2692b0652522cac40f0a321652816c60323ad409e3798b28a03b12d47f44ff9a4fe03024fcc63713f13fc68c982d699030dfc1e490b320651656301840d116a16e434f859519013fa6323866c8b7f22d430185bf0b7610544e14fe7a5f622d43018fe5ac12194c5c285da9f8f16540924fad815a02f410c4f9fa48621843ec88570f760e1c4a495d122653dc61c394169ecf2e342a34f5b8c122dba4f4c60913d13d2e3048b509e8b09bc96182d29e63128433484b7197a0f6a78cc60b1e313ca64d68b629e3318245be49d3841a0de42a5818113a533be11a862c93a7274c6774ef786f23d12768c0a929c93b166a082811e9535a61bb8d689d8312d425b80c09d63581443c4d658422030447e8d649d5f3b442284e9f8c162a62736c8b70cd9395e2b781f30a89391e169926905ad39160a495b29c7f39b42734e2f8d72155483c44eb98ee13aa70fc1f9018137be3799476991b18dc6464663a23227ac89946618cc619840604011823e00426f6c6ef21a529be25d811314de13626f5c5590a264cf26e4c3732c01371e19091009b3f043472a4d87872257ac2aa816f23b621e26c0c4bd2a42446a6b5c6330df1359e2a8816d08b935262aa88d49a7b4b3c42b4d3985ae417c9344d278d564bca290c64b0a4248a202ec64b24521e4c34e869900ba0da2692c8e70c961e4c72e922c9a2708fc88a47b78a261eda686c64b0cd93406717852a8a43148402f4cf181564132676c17f061d33a62a6926d09ce1324aba4c17879a305a670cce119d211b42348dea99d33f9423a8dec99c337bc7f884711fcd336600b82a699af154c854420b82d6059c1058136911f0e848a3809d1ece223c106898712e61c62447c3a1228e02747b3820d12e6223c6808cc38d32241a447c3a1111e531a3c5c23f26e20c24418878b204d00460088fc69983004485a4cbd80224ac265dc01125412e360088b8c990300449564c778022360260bc011247104960088124979300448b84bbd802237225dcc01122dd2e160088cba8e9f00443a749e5802232023f6c0110fd90bbe00882ee8bcf00442f345998022166239ec0110e79211600888448c8f004432349d5802243e2001c0110005230e00888c28143004405041e38022078a3a6c0110e99270e0089224936b004468649af8022387a4d3c0111d61268e0088cf093330044723430f80220c3a4bec0112bd925ce008912c92c70044757495d80223bda108c0110421253e00895ae929b00448e0493f8022533a49cc0111e31102e008840a926b0044670492f8022458a491c011255d2466008929492270044952490d80224aca47ec01122c123de008920291bf00448b548bd802246ea45bc011237d22c6008917c9153004483f48a580224162060c011018100be008802e913b0044816481f8c960a8440f48918c96222c15086a10d32475483685e30e2d223e90f8718908711a483c481f80be1c5a3e3c08311151ede2a98d6a8ef7143c96b475b82260802395c2fd24511c9e00883790a96192c84387010d221a4c64892290e2e18a4af6853b0636085472292bd19de395c338471b8c961e4c38b869b0d32150490785568ca310145dc867d0cfe22849a345d98486161c190945b27b517366c393708a430bf411a83c31959133e06e81ca80bf475402f855688f7004471087b703f2194436885971c96384474f904b0786119c94a93f1207e3b0400c8319177a1bf48ac867087f7165c7258e9f2096119c016947487d712bc23d43d38022192c3368581210e541c31491bf0d3248a21e1c69b07f640148ec433386e633b212dc2a1291a099204bc097118e011c2754255812e231cad042238dea429c3ec8ef282630dd47f0410f80222e3447b802e8173020c35240b7a14e21d405ac37f1331029e2c88556810700448c440638cb60faa030c5f527e60b1a02fc59d125101762f1862880a71bc482240118b9a00441a588a5002100fe25d8c168043) (ReplayFast.packedGroup 6 0x1ae4377875d0c6e300a3aed37d224621641b886b50e02165c72586491c22152422c904b13de2a34a4086008ca31f9c3ae8ecf1f0219446ae4f818ca22a2a3aec7e704c64a7c9e58f81042629a430a8cfd04ae192470882eb26f21d743374f81a246215c3d293cb07b93b3e56f8e5396264e4454c4d5d9d9e2b42542c6d91d9e4e5a475d17505810f765428a5913ee222453442638fce098c78c86ef0fce1aa43058609152a18dc426908111d5098e35e87e704c64bac1ee852d222a2b8c7678a9c87bb2b7c58993c11531098e94f82630fce4df2131c3dd0fce098c89188570dde1af4354854d0a9251a467e87810c6e33f4891885f1042215c40789f714d2296498b89d38a2638bc93d846b033649524acca691d4629c21eec7e707ba3c644f4924310ae1e94475c60b0c122a5456d94b5161d0f7628983dc8dcb084c04e43dd8fce394c4758f810dca3bdc1ee46e58d7a1b5c42b882920021bc434186e522f22dca1eec9d306f2084c1ee809d060235742a587010d263fdc4ac84452bae0ed27fbcc4f18ca09c461c4d5d842634240af8d5c9f0323ac67e4ef78a9648749b54d5d9fee357498e85931ded23ae3f38e5325d623ac1098f8091d723ac9758e5326d645643c084731c5d4dae18d89d3269a22a4323869327ad3e061bc809d07ba0dfc64090330c7219c4222844906023452729ce531e3227a49f393989ca7144c35e86d710ae4f9c729882926d63e045238dc315bd4afe03c807d0a8549e628a92bca2b31af436b885710521e943fd93e922b236ec93c8b01159a51345435159a57e45629f4c6d710ae1fec95e93410f014f9e31992bd0c6e296492789f68ebf1644317875f0b514f7e9d7959c87870f0c31449c38d3e270c72a53db8a9a0054093957499ef15bc8f98cf6a7af118c31452a186f64a829e9c54b2b554f2e31b8cfc86b70ca41ad539b8236058a6e1c1131b864e6c36b50b586ee0c5c9d78e49038e0a6c7348f011b4202a496a90b4a78f1b6442b87a5297a1a1c60153c1a5a252d29dfc3a106e201729d8c37f23594afe34284d7257d1da61508768a75f442402582d8a75b07cc0605391847a3faa9c2c16b02ce07a409b49fd8c6e27f29bec6b90dde300c9bc82570f2f18dc53442578722448c42a87af10ae1eec1d7931b09321ae475183291cd60d0c12b86370f2d4de631b8a70a56300ac01492b10c561f2caeb82a6a6d72dac9b58b6685d7192470882eb1c954dce32485970cde49fca228bbea6d74dc45454f8384f63e0a9b1c08b27ed4d8614f8768a6bb192c7608670a6134e7c0b1481f85424c2440f4193978a064a9adc50f164d07360e69148a6af208c3d88e34a697309c2bd5163a2c640029a4c3a32bf1458e8b18c029ee720a47b94b2d84be2cb29a3c32918194d0e145845923614cd6055831105fa44b2999c23f20c54cbe32592290f261a64b01532d8a1e2c0a994c50f16c94c961458e1a8c23101430847b9840a1ee2692cd250c964c861d183a525fb3b0491652b5a38a4bf457547eb84d61fac95a531d82a6357298aca45040a2d4a118c26b13de08c42ab49e5a40a27928d5d26d08ba14348d553138a1e28e2395c72b1b9d4c36aa48d589e670c14799515b8d56456a5e8cbd116fd17d634185f49b9f192c6e79228a5e326b45b252ad8a1e2da22fac6f10de61a1495685f5164514861e9852125e24c2634c8556a39318ac316859d08cd37962b28bc0808f442402382d89b9f472438b4cc99bca332413b8dce92531c3c4948628a60f191c31552eb8c664baa799d4052bc215021f9cf3300f6020c1f9802e94ef192c53b85210ce21a64adb855694ef14843e58a76a60b19f48315301951a34c44fb52fd9a622c1a8b1c6bb0d7e458a978c64b0b0219b4adb802d0f95148632585210e2d4bae31b8a98a5c71bbc3788b78a19f565486787d10c721eec98e85a88beb10149fa85f487670d9c1d9836703e20db296bc18b02154b4eaad93c8a597061c2a584cb08ca15126bbc0bf282113762e385c51f350ffe34d869907fd134e42784dd25ae20b426947098d8a1c246bb887aa58b1bbca7152bf8dde1bc45b052bd8c664af2883d10705a54af631b8a84a5774afc5dbd56d070e0e2c5734a778d324ac2513c6ef0de62edc513808514ed4ace2ac8b80a0c71aac83152b1ab0e18a2957c6f10de62cba956c6f10de62caa952c55316e526ce289850f13653fbe3798b369f63154c7d84fbf81520ed27bac02d2b6d3a660428f74800b3f647788fbf200e397c0028e1299ab3a6466e4cd399a609c466a4fe5a4320f6a7a3cfe525f51fae4f787eb0b5135566aa85c70b923fba6aacf8d0b8a3e62696cd551a4617146964f338c5618b403e80829a2b3ccc9788d1504ee3d1a799cf8325a63cca7f2d2f71fc935562e38d54855f3cac6e582af1edd0006019803100014a8e5b8856116fd4a862a59246a1635714858911aa53f18cc67e5295a2322ba2934c513200116ae36c885710b220a42d552418de63022786c6f3180535967608d649b8b371447e8f0d018148e625d92a2a44b15248d1521f8486512a907d36f139219c24e1c127023e270a901c25f15854066121823f14a5062619881888ca314543284c558d7631527e8c6bd203135360628d4c8be719ec2f94741844a1d0212dc37304b5369e0388da6939f1aa47e840f781ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x374c2e78e049a2b3ff42e78fa099fb3c544f78e8e98ff1aac31a8245207124a62c391f891bb0a841d944139d020e5c20942e78c920b9a32ec6bf1b8e02d21f5c60b07d5194697b8e5087d718cc05a82390be5088e692824c825f185417540b58ca21f9c68a83eb025e1bbc3788a3d16e608142898223016a3512097c12f12cd0fae63f87e70ca2345409789670dde19749278cfd1252359c2898603276a237408688571e9e1fc420083ea9acf1bbc32887e7025e34f402382050a262a646a292311ace5222494c7e70ca204bc68a8c7f12ce1bbc32e924f19fa47ac4944cfd8a2633f45b38ef3205e1f6442f8821016d19763f38651025e345463f89670a26285432e941b0de6288c44889f498ff1f9c04886511a2a04bc4b38c7f21061bbc3788d4515be38ec5694d43975a05745da4d1581221f9c328812f145a2b044b38513249e1bc49da8b4123d62d221e1c69f0785294622c828b0c5d1cb6289940c825f04bc04886370ca21f9c6a1872d008e294452c8d15040a1edc6a287811c7715442a4871a8e5b02443f386510d7a1cb47378e3b24d539be5028513142a288c435941b070221843ec827f07751cb604887e70ca21af436c88550f5e1cb435e86d91c7721843ec885f1042369453690a69b4b144c05b472d8d7a281450a8a231fd60e04b0682710e5935b620884ec9a8702443f38651025e1af431b8d430a2631fc36d885710aa217c430903110421f646b6943b19fa525c05b8b669adb144c35e86f50d52285451b9497064212ec52388490c9622442c28a23264a18aa6a1c6510fce294495e924f14b104be04887e70ca218dc5168a7b1a86011c58e8ac10a2621ac0978857021a203c69885071691350e04887e70ca228b45a08bd328762b0269ec6ef1fdd19763548a15148e19749cc4d15a5d629a410293e31a3a502c08685550a1a49b43c04cfda49e2bfa63fcacb1552420c8b886bf29164ee4a05855106fe1e4c56f4c09a46a515c9a74901810a2402550c51f20951946319860b0b5610142f9823f19fa3acc04886d5069a2a846048c7f1a2a1bcc30a8231188e097c3288d3d14b53456319860b1a2a14b40238ad095431f9c6b08aa5008e3bdc55043eb8c960f4c336845907d516ae35485ab0cfa19ec9794d3d808e2ada68ac6a915764e5c69e86d8999b02ec17e930694ef1bcc8314a518c6e27da494d1b90cf61a1c98f48b98c0e333232ec6ef22010fee32483fa8beb1b0c6b640f780ae03da2dfd4cd0b7d079617881e48bb30c5c6d245118d5e1762087d2bf021d118636188b884af154432e42358d365592048c0910a42095c11a831725ee3d9437283a512e64c8211ac0910c961f9c048852104ae421c1898727113624a41bf83a507460e8423d935d07924a9c33588a9046a118408685f514ee1af45288243047e144253bcef91ea615dc7ab4a518d7a144c36b885710aa1fec3d78a50846b017c252823488c30e9484388a907421c9c1bc95070e2e1184348869914ee155c958801725724862528d2131e522bfc6b98b2492531c9c1bc86e50e321e4c02e869912523dd402f45218c060c4e1e985810c960c5c189831b0cda27541d287190f261a7434888b10aca41bc2904263854238ec9bf42578122098c724917f04ae192c0e389ef062e350c2898d1484c7098c7328a5099030a2c72d4a5181221f9c13193bf0c66294452ac23f0be5294652786bf190114465278a5114b6295419485870a21320660185f30de608fc737426381224efc3f38e9f04c61afc5348d6115d618dc44642638fce3a7c1318c03278e3202131ce9f26f2098c36c832310ae4c7c3d2880f021a52f428393009d3f29645548ab50c6e4902288c6a90a224b6a640c6f314e10f768438e5084c74de436c832310ae1e94a5e83dc81231f9c13180911af63a7c3018fe7062e582444d86e50c9227a46404e9f84c602443018257862e071c72489ef22fe3422048c0911cca095a048c09104ae098c3f38317038e39249a7828b00fe2cdc74f8a4711362d9c28a86dd0dca215c1bf87bb23593a7e9278b670f0e2dcc0b792230f7a1f0442c8775102a1b7436c81a70cfe15d42934193973e319413e8c3881230244131821311ce0dfc2ac931a808f0a8488493af008e005400c8f4f13a61a840c9926493a709949498466812333f43198ecf2246217c4108857101e1eec3d28cfd0fce095c1318e49038e0a2c14d8091283242d474f8f4f256a39ac51189d316553a7e74f924f144639ac8e24e9f964a39ac57f4d7b8c063c643249608812302448e38fbf11cd302e56884050c66302c6bd425784ae1f9c56f82630c1618cc77b8e9f15753bde37992689d9f098c74fc317269d342e8e3816299073a4c2b7425784ae182c6414ced8542096c6858dc9094e33b2641d29f04ad1d7631c8dc884af098c3f382570c061824b04864915b5095e13187e7155233f43f38257062e4d3c55a45f38be64c146014651880a2b32131c7e704c619443ae92eb0c16320a6aec7ad10c221aa641ce9f0c062b7c589823d296a1ea43248e110f3a0a2ca94866e950b192470882eb228e27bc2fd475d8d721bbc30186491c222efc17589ef0cde17ec9d18ef712de4f9c28994908ca31f9c13186510eba1aa46ae92eb0a5a17cc7678a851906215a767c5f313ba297a6aec7e704c6194494f875d9d9e) (ReplayFast.packedGroup 6 0x4aac8de89a300fa05841548bb911fa04d411c81fb02ba05642158441043e3a344c68fdc843f4aec287821e82bb07ec1658a0f233611540ae8d4110b637a2165c1fb0596466c22a815d02a2393a165c1fb0802466c165421f9dc63e4c7de821f1d210b2e0fe84550a1a14740a892d725760c7c537899f201e25145624161800a092c9f78bbf259a3a0c35987010a663f8408282f90c7246f42dc805112724aac5fc830713460c7484595b30186038c7758051047201f4359802f20be04dca1884011cce05840b186e30a1a109c67382cb1b7236f465f8d9b198a0004176848921bd0b2e9d982cb092a240c52689fd0d02282a481c3870c031a1450f449594521a1451942cb944e0b2c518895514650b2e1dd90490f9e27e488789fc849700143364105a00a14bc91b800513461acc33692470c420b3c3128e11020a393435294c50da504162979237000a452c92382cf21ca04120c5c93f06dd041625289a30add001603e849b0b2248dc8eb8f3b07e2014400282cb0872422425b9621087a109412586b3020a46d407c813d017600bc5dc8c7728620894299817b2435041693891d7246e01442c886b3020a2ef45c68cbb044e0edc93891d7246e240c2c88e110b524c1c327866903a207a49618f11031615d469a418b97f2062c6d58cdd198e348c69a80c70072016c24a820922821de46558d3a820b041449f8b8c820b1acc35281050c012e361148c868597475c21c8005211248dc125849b1e7612dc48185912c4210f4028807d0d66335467588c3171a32ec8b082cb0a82352c91b86ff0b5219a416b8e4c9a97189469bd2ab0cdd33ae8eb923719aa164403e86b320be089c29e930703f6059c107834c99ab01441f8859100fa1accab3802f18ee50c4113853d2ae64c1a481c05123ee464c123810e8317352c80382831f91001625b85912c42475c21c843d084a48dc028849b1e76092c4d1807d0d3634dc0c58029044e091c2d493070126193c3348bc1286200140f381ef02c5001634d8bc100fa150448186ff19aa348c69a84f309fe001467582831d1133568bb83db19a9062e21293390872126c79d807d1186062c93f8ec1026a357a66accd51a51357e0fd95e70da6053c376418b8316353e93f8ec09a6f436411288d1217534d67c28d5f1f7209dc7ed4d239a6a34dc6a982791a4534de14182771f5534d67e98d3704f63dfa4b8c9711f9d33267d384f51cf90b2e352905f020e230a125c24b134647ca125c49b23ae3cec29d923700a208e492884010b2240144d186b3017607b40fb843d08725884125866f0c721924312924725824b0c16590890d3a0dbc6648d29298a143c95d4d299a9e34a4141827b1ef934a669a82791a41332666481c506f204346948dfba5761a149d39155158d3326664951d02c60df408682a9221237ec95d8f11274e1a141028ac6a213283c8be42cb8da6417c461956702c5092e8eb923700a2164435986690e0218ac16593ed0495268e3c9864b094a186c8eb866d0cde3cec2b289a28e87239c1bb8ff6862b0c0c13683150bc21d0a880c05b00ea123c3a55019a0322b0411e8a7a9a533f247ce82771a9533b630a8d2905d51c6e12682270c3653e48eb42538c96421c1e985811a1a03ac24d82530e36155c34c919924511c6e179892f0aca1c6c3c9854b07524aa405a425387a6343424d858101d6192c3e591c9005a00641fe82f3125e0a9c12983a9016a0dd402e426386e60e846768262a16b49943508264a14f220442550958d5e4c8a81cc5970c563c26162824c8827215c42a880f2062104a745c361251d3a1e01b80671f0e03347844e858ab24a924b8c9711d1613cc7434ca199423a122c7d1ff0b1d40be4f7936f05a940069068f4c9dcb3b942334cd599aa283a75bc309191938a680093a90b71270e20789c30b7136f66de8eb71b7a4b74714502791ee0b6a73aca391cea2932800d1d302c13fde892912c99af1bc466b4fc7a30e378a22fc23d14dd103630d962108be10347e345378a6e15a27f9d2a9260d371e0898dc7212a4c0a7f7c40123ad3f9e37786f116e53efe11285dc9f6f291c56f811316cd3e0635686af159516cea1985b29eeb181c5c04f658d5651a27b1c2a1246a0efc1bf8f5391021c2a794cb690226292278aca89022627ea77cc2431f6d3bde1bd82209de7081452544d38d56134a774c6ef12213b3e01390a29cab1534093920b1ca9184635586109d631bbc81348a18dde5762342ceb11ef1134e26986830d0a22842d84e9f880a2db25ebcbd71ec523be35588ee9d1f07cc8f94e6f853e043a6bdcff31a522f84208869f26c22272674c08d27b527a632392fc830b00540c2811b2291211628c812319d11cae34d869f0e5518061a69384821f152ca55810e8bf3180421985f8875f0ebc45a860307d6168473785211dde582442286390c92191c10688e706fe27a48198d7a9d0312a4255871c99db33b49254cc3805a4f3a1d7c3eb0b420ebc605c0911c764bb418b86e507460e949ae474d874a0e8c4be8cc30e990ebe1f585a1075e3bbc71d43af8b420fac1bc8e6f1b6a0c5c04886e506fe21147408639075e39946054e81a6da0de46da8317245a495c25a82511c8e2534046804d126a3f92422c8450542552a737c5a11c770934048472b8e56155a6e9c6352665371e0b78ee89acf)) (q (ReplayFast.packedGroup 6 0x1ee65ec870088fb51cc9b84333830e0cca1cec37b05b60b4c0468e6e856357cc3d19093220648249a1922280bb017452487b916d211f41ce8b5705622ce45708f29162a22249e887ab060e1dd4925807f27c11ee63dc8b81073a2d5c02e8a49040a32fc4f38b7b0c663bfc58a49e793ce10323dcc7b908fa0ac440f8b388f731ad423e82b1244a2ce223eca9b00ba29241ce8b5708fa16b6102913488fb2a6c570823d073a2d5c184805d14921f443cc8e9880bb2b8402e8b810dde0e745ab85ad153611f4145871b0fce2dec1848c7e88fb16b454d805d170211f45ba85550d5e1bbc4768b7b0c6a09143dc88670df218e484987ad0c5a0cd422c948e91db186c3af91d68f731abc3778635048a1be4a3692c48b5b01745c0847d16ea15541588b39073a2d5c9c48b7b0486544c58a447d85622ce42a5818708fa0ccc54d447d85622ce40c3854b0d5e01745c086ef06ea0aa431b86f90f5a11f45bd87e704724dec0e6447d8d5e01745c086ef0c6e1be43d6944d162901761588b3900ba2dec9c483a7814e1644465405d95c21abc1588b39162a01740988b75103e18cc6bf947b1535017657082b116720dd402e8b1506420e9c32589e70d221a4c37d87170aae222c31484a50e360d8c54d953f04222e0c0e4863526b10d7e350805d06be155a158c7b911da152c5ba854d16d212f41ce8b5705622e0457085ad162a0e04643863316f6192c95692630aa6309c23e48ed873a2d5c57085ad0f722c541c0837b190e491c47647b9873a2d5c58a838115c2292410287b9077a05b40b787d10fae2dd43d28821223604348d58f28990f1abc37986f90f86223411c8711235a0c1c1458df08cc71f4486045ad85622e04570866316f654fc88c87a90f3a20b454d8635069e0e745ab91db0516192c2ab85850d3216b491487170c0607e494d85808cc72a6c1588b8115c20c8c1ce8b57297a1e8c0539103051640ac58a42b195c20ac488c87ad19890ac61ce8b57070e0ac48d687c319890ac611c82b1060e0a2c1558a9b1be2321a158c39d16ae0e1c1dd87d90d5e0e745ab83870de60eec33187d10f7646b414586f905622a6c3198b7b1f96321a662c39d214e2d5a643c39d16ae0e1c5708a490212220438192b31d9d23b63198b7a874b1ab476d439f851608e484f439d874a2ce4476839d13ce0e7c66292fd198a0e9459c88ed0c722b8458a83a117021b141bf831706ee0a84169823919a123b666288e7062e083c10b88ed0ce2279c32348ed998a239c109820f11da0e9459c86651b91266614c82d691db331418b83770ca658244cc8ff6874b0e946628a4906ee2b846438b691d062dd40b788ed0f82205469848ed862e488c66e88ec990f0e94570875b14910e966628ce7190e2e0410989e711ce0e8c1d2861b1d82194a643ccc519ce0ddc64395a716d1270e30d89c2990f339c3598c87162a0e4467395eb10f21eec4078e6b26864f62673cae116f62f063198bc099bb0dfc145874299ab1b141c89414998b2b8466286ef0de62e049df8b38998b1abc54d863720c22a6ca5a8b14997f1abc5704cbb8c6e1abc42643978aaa4f641cb92c4990f4d345ba4bc1848622325dfc71b1c212ef6377947e971b1abc9674a338d921b0458c43038bc20c0c9614a279432044c58145b3822616ca2c7c58f1d2d287e2ac94131ef1284674a817693fb127c70f49f98d563e024c6c0732399251628f856692733c5452e4903842e32f2465c71b287921de1268c3d0dd71bac41fcdff152d1fb61f586eb84863f5a371d2270d4d1a060fc89188c03330c233453da7124f7a24ac6c5068655a441f437d8642097c43b94b4850b52d4184828484c3098442540ff81fe176a18ec64b212d0b2e1c88d72845708e43f341c786e20a8418b81c72496391c9b68cc3009208ac83987ed25263db20bdccc313a5057627984ff1d4904263ec87ad0f8642c2082c61b000903fe1a6821711cd001603e800527de03fc23380ad017a3fa207fc0050cea268c07f93530a6a0414add8e1128560bba082c10501fe14d400286b302120574329934d1c4a47848f78c710cda47ec3108e2882bb041407f853d13464d4c9f7800500fa1acc0ae94ab178205ec72695b10b2256f43528cb90da614746ac417b8492091c017415d820a03fc29a86b302ba0b3c380415d820a03fc0ae95b31dd606420aec109020a03fc29a853d13464d4c03e86b3285606346df8e4d08c61644ade8cb90d4a422c93881630a3a1b4a095c0f12661000600080668213001433686212c41041600285bb0c4219b207fc5910b7616442dc93ef000a268c03e86b302ba014437f866d020a129c312845d0a82062c2668bbf13c619b431c914b059e1bfc8de82390802042407f80c1197222a4073845506fa14340e2810d1bf503fe34d91bd0472100405495b302f647848f780ff0dd6232c1258e310256457c50589fd1119092e2899312825718041c8868514210426351869b021246f48a5824b015256cc0bd91e123de03fc37581fb1b7204ac73a8513043e11047ef424b997222a49fd834d043d05769f78005134601f435985b900a224e412584a70e0204142998bbf02ba22a4a8e820f0da607ec5c686a4843f35047c4827b1fc5058651d808515150576002824b27de129c5df92cd1d061acc38085331fc204142dc80511272) (q (ReplayFast.packedGroup 6 0x2d5a280cd1f0e722da20d7cf971a3e01542f181f31f1e140439c91d11b96486c6a381af21f9140645a84890006440416e80c1095a3e644c682e508da3dbc7bd92b91b950cae09f8e7902a23c0c7c881551a3e122420c80d50006310c6238f8b08a200dc7c383e11c1e180c39a87370e721d6423a8dcb06563b2c0d791c6865713f428081d500aa035403880f521d61c84195858d10921f743d891cf068517be00185ee96d347446e5921b16af46f46a34b39836e2d5a47bc1511e05138619090d312c110862348f8f094a460caad856e86cb1384210896f1f260d947c88b3911ee3e3259cc42109c23e4c1b28f9108322ce42274421884213847c983651f2210a47c684f71cf204e41a9442189c23e4c1b28f910842115459cc14d06a5108609184e106ca108422b896f22fe412c670442182463e5c27083651f22000c734842b1b9610844f18b74884322d47c980030842258c570c5731f29258e96981ed230603049a4821891ef15e42b98f0320e23e52270c4e11f160d947c88003024617be8e38b5686cb17bc7c583651f1e000c09191c70c8711c46e543659ce2126c2f7850d12de412c7c684f706ca39e22f7c4e10b6f10947c98f8d09ee13cc73c8f9503ee46d21b2c1391e0615d48348f94846719a47bd42298552041e15682b31ede1c6c79541039a3e034462285ef23de3e248748f6f243634cc2db8f3481fb243433940e1828a39e206dc48d09163e644b18f948007000c5ec40c3a4e239e2018c5771f21000e06d80311f220384781810300063e2c1198d1f1d0e00dc39a8761020e3b2c061847522820d946e540c3a0d608a46e580e11e06041c765819b1c86036c07e80030186451c897410780063e2c01880c301b63e44083938d153508a60018f8b006203847818f91015208a454d40c380063e2c0188f9116d2030c765819900063e2c06d80e11e06040c0188f911a3e3a1c01b84750e6a45046e5876106cb03747bd83b920d63e2428f905102ee03d473c40c380063e2c06d80e11e06040c350869d0d4600c47c880c3015631141198d1f00aa3a1c23a87391b960374570808b1ef60d947708f6f1f1e121c8934233800633747c540038006347c11984411f2508ce0188f9101c20d4a081c1d703aa3e248288e78800703840328103000605a2114c1a1167108263c28eca8007038478181031cf20754032805501b600c47c880c3084e3e34244820901ba012c7bd82290e72449c7b782330c8601d40388f8f1d96041c001464380ca038478184271f1a082406e8f7b00aa040c73c81d500623e44244804b04521ce447b8f89025a379c7cc422980ca036c699864304524a3247bc06501c23c0c2138f8d041203747bd80311f22122402a8cab0e6a10fc321410381b602a4081813681c32e047c580a5015a02ac4918f7b015223dc6e580e11a3e036c34e86a300623e4462291d10e6a1e342368f8f07e217947658b8310b6067c72180fd009e00bc63b82331e564a247b74b8381b602ac05282a905660ab47958f6f0452014449f82a6970302b405580a911ee31fa321cd1f23a233146e543538af23c0a06dcb811f260d4c6e580db19d63c0a1a9c0a5015a2f640558d231e06248c7bd8d351a3e01bc02a855100623e440618c4308da11dc23a8f8f1f160fc42f28ecb06a63e6424682e523a21cd43ed87470c8619040ee950c86a72f640188f9108da3e3c23a8f8b07e217947658ce3200a494405280ad0156348c78189231ef634d468f8c450c4a18847b786a505be0ab4387835317060a521a9cc45069e0d4c7c485ef1e652ce659c8e429a6b03847818d2397023e4c675c03119cf15e47c84cdd81b231fe63f8dca970300c47c88cd11b962e0465fc4751f152e062208bd919a200c405280ad015632fc7c682091e06248c96a91828413372c68f803103fa2e0407687650efa0c1c8e8873500de00c47c8848900b6030c621906b0a3e11b423b8f8f0a763b2c0ce81d3041205e43a383831e1533465ec8cbf01b22b847c580dd087e486a570c0d91a3e3e34061803700ce1ce40188f9101b63c0c06e8f7b0912016c06184691f1e178c765807103a604b48938ae0997f10cc65f8dcb01b2331606e921a997f109c7c58c7f806211d47c84bd9815202ac05680311f223e542bb8f0311ee372c0708d1f01ce3dec2b98f9308ea3e2c21f8f5e97071e445c0c73923a12dee28f8f3a95c32b847cc4b7588da3e3a5b4c0d916af11d46e54a9b88d23e3a018c0eb01ca3dec68f803115363e6259cc199033a3b2c07d9336962b18947cc4ae18c4a3dba54dc6651ebd29260ec81d71f2a328c7c4403181ca347c0758f7b00623e4c14184451f2d279e2388f8e806303ac7bd82e501ca347c02a80df1b9600c403780e91e06030c8ab873513ce3e5424c81d90e8d279e06180eb01ca037c6e580e91e06279c7c58d1f0062455c69987370e7e1ce402a8f7b14923b2c0ce81d308e2353404385ff1e5a3e3c7b782a91c86125c0268f8d0c4e45b41274a498e6e1cfc39a89e71f1603ac7bd82e501ca347c02a80df1b9601bc0748f030186292465587471f12075473c84711f1e14ec33b8197033235341b18f6e9493125c2498f8d1dc23e3a4f3c0eb1ef60b940728d1f00aa037c6e5803100de03a478180c3084a3e3424b843922ae1cd43a381d51cf2039407480a926c9) (ReplayFast.packedGroup 6 0x6840008f93045207dc0968757009d04b63be812c82433e4c03e80071c86093c68f80c523a20824765819f0bfe0484000832b1f150826127845904123e5429d8e5d0001093e1278f8b087a0002127cf93028239e423a81fd1886311c27a84792151089e2ba8f928413347c06280ca83bb10bc2188f971a3e05d60678f7b237a343a065cf931f1e032c2b98f908257001c72181e903de082478140cb9f26001c7218d1f0066019c39a87db09ea032c73c411789e63e32065c49b1f26001c2798f8d02d601f4001917705ba193c7cc84990bae1902022c66b1f2d003600081510002001c721803923a2216c31b87350e6e0aa43e287e10eb21d8487180451ef60034765932709a225e44d58669000e390c07980030b524aac179834f0c5227540e88174801b3dec45a80071c86032c3348f990b5210947c6927707be0034995943e81973dec15480510472001c721828b049e4aac11390e105e616d41a78f8911623e540ee8117057a1e6c840944b02560e6c73c80cb1f3107760038e4301de03c44a78e790c52032e0f780a0808b0aa402882ad229a3dba000cf91197e07747c98f910196001c03f846d1f1e01f41f885791e060a3c92885e5200a338c76584e70a3e011468f8121000101161f883c7020a0112147cf9115c23e4a0eecf91197e11047c880071c86347c23a8f8b23a21cd423687611f1e01f42138f8d03ba3e542f18ce31d96147c34781211e0507762bb84ff01c23c0a090c0071c86067c07987350e6e1d8439f812102ed05a60038e431d96067c68f80c50066015407980711f1611d42ff8f911f2610b47c6844507c2216c8e88f970e6a1cdc3f087610e3e1cfc93b821b02423e640ba8621069e0a3c93f82a71edd04860038e43033e000c0ef81dd1f2a3e242528935121a0482061c0c3088e347a061c32d1f1a001c72183650e6a1cec3f0877f02d206640d08dcb0b8614ec7ca84ff018505a600184391f1611147cb8bab1f3219a4524833d1ef627540dd816886cb0334003958d1c850cb62238d1f000e390c765850d095e1164a618784809f001c721819b01e63e4c196919d009e347a096c00313aa126c0038e430eca462c0968f7b125e0bdc626412d800e390c07981d30eca05dc28f800313aa0cf47cc812d06a7412c7c6412d83a601c402d849702590cf617c83051ef606ec7c4432d800e390c2bc8f91019a17fc7c5856b0a3e1e12195c51f0ad508a60fe80070a1a05920e0c4311f1906ee069916883732a6c7c8417988d23e4201bc03722ad05a60f88f8882ab10f47c84151887a347a09dc4391f2504867b78d4d1ef503e60ed87590ec21d1c875929d05ba0e3c1a783ab1f11013e21e8f8a800f013c0cc800702a2372c07c84490cd6347c7bd822910b503e602780f91e0606ec0dc8107988a1c0207ccf97000e03e40a88dcb009e06640908f8b06ca04340bc8f8d07c204ec7c981551a3e474442d873505521f8493b8f990cd2041c7bd413b82423e2c0868365000e03e4027815102f21434229813b02d239e20bccdcb0332311c216843120963e4c3768d1f0a3e47442ba87351f2a1d847708ecb08f2074c0bc8177065a42749e14151809e0704003404f8006471c0a88d1f000e05542188f8d1f2604ec02741519b9601bc003806500aa4744062873902a211142178f931f1a19ac3328f7b1f320b9424b874b03a213dc73c8139279105466e591d10e6a3e5c3f08065000e03e40908f8b2436351c93a86691f3240e45d589e31f1903e61958dcb06ca054407c80070656372c0e0c1c3188a070207cc0f9225d0cae09089e71f1505460038e7902a211142178f9302d313dc7c641519cf23e3c0a881691f250546003842d1f1a123c0aa8d1f1f2e015c03a81211f1613fc7ca8151033223dc0dbc49f006e3e3445a8057000603340ea8cdf22a2383c39a8d550ec21d1c65182dd1f1203041c181f3253a3b2a0a8c007085a3e3424781551f2e01d40a687350fc231446aa8ca31f1205447818cab046505a67cb88b51cf2048400383650a1a13d427b8f951f1a127c21881b702d2237c902918326923f1a0dbc50d1f1e04847c584711b9606dc0b4414d9a3e474490d8d4721fa372a090c007087216da027c4f71cf1001e19581391cf205347ca832b03da04847c5804f000e3e4c00184f71f1a0fbc21484a923663e5c8c186d1116a03043309349283a1662195c0071f260d4c7c8414d829a3e420d7c5751e0504867c881211f2a0536003813f8ae63e4a090c1211e0605340018365000e10040908f031f263e442278b390952108482789b3230e258c8d941219f22001c2bc8f92800f3e44286815102aa04fc7818d1f1cf206bc7c6842708663e2c7cb85771f2a04847658007243504862f18a9a800f3e1c39b87350eb222d401b8f8d03aa015406a8003188a310c623807101ea43ac365832b000e1d1c7ca848d090e3e647c788bd0bd20fdc7c4833d07121c8410d802f024217ba1c4c3e507ce4442195cf870e6a1d64875803700060b741958f890aee3e542548e1e8657000c1c482e919be06640ce8dcb0592529a0d7c1511e0604fc73c81d502aa347c02a8f9101aa310c24484ff09fa3e54195804f087e3e5c45a81af1d9601c428087650e962d5c7bd87dd1b96067423b8d0508da014a5abc003025a0b8c7cc88bd1f111f760aa832b087e)))) (q (q (ReplayFast.packedGroup 6 0x3e2a020c0371f3200347c480db1f2a07f40038003011e024c02082e9198207dc0b24093809e3e3c02d8f8d01c2024c7c840e180b60702047c0d501a60382020cf95006e3e64256800d1f12075c06d8f93009e3e3c03a80071c86000c88f87470e521de40008dcb00ee010407e81990336023c76582a903e6030417c830d1ef503f60eb804f1f1e01d43a38779037615e4070cf7b0cd23e42000c1d7000e390c0d08001037608ca022c055008900de0068f8905e2075c0278f8f00ea001c72180371a3e015401980cd008b43d48ab4037806e3e2c06d8f930af2055201bc00d1f120bc40eb804f1f1e01d401b8d1f008a016c7c68469018f10c47c84045809e3e3c03a80db1f2600347c481d705e200dc68f804501aa031c0698f911b963dec2248f9701c21f7c3f08bab038103860278f8f07c6001c72184070b4e46f47954045809e3e3c03a81d705e200dc68f80071c861d2c3a492070eae43ec3bc84711b9601048bf859303320aa40dd919d1ef6002c95c8c191edd00de02a80cd21ea00da006c0db03fa001c0b5800d1f163e540278f8f008a3e6482b8642810f03cc76540459f2a07e400180e1093e246402786390c5900360708151019a001c72180331f2a07e400180e1093e24647b791570e6e1cfc07e8dcb0342021c6a682af1ef6003402240fd8e6e438c39a878d0e7203340038e43006601540fc8003093e24647b7837f00ee560478088bd13fa22dc15481991f320b747bd8c19131a0a54944800b03a6467a070c0db19ce3e4a049c4690125036e7ca80db009e3e3c0618f8d07d2123c02d8075000e390c0018439088210fc7c88d1f1f2e03540198067116a140439a87650fc21d6420f8d55117a3e240eb8cab19523dbc66081f303ee3b2c73c80f30336462c66f8e330265036e0278f8f01863e34247805b00ea001c72180031f16032c24f8447088a347c7cb80cd1c1e454445a8d550e6a29243a382dd018207cc0fb8ecb1cf2066c0db40cb9f16013c0dc40c3809e3e3c2138f8b085a05e204cce570acd013e02780cb1b96000421680cb1b96026478180010186013a065c0991e06036c7c880cb094a0382065c0fd01323c0c02780071c86032c7c6904b1dc2147c21a8ecb0f0a347a065c0cb1a3e164c154917f0332010406d8f910912016c07e80991e0603540038e430bc63b2c2f6807101e6074c2a5856903f23e248748f6f0c4a4ae47cc8f7b05e24a5a065c0db1f2212240658f8b07c2016c07e855101323c0c06a80071c8600f422c8c43188e3e1c70787350ec21b1c2f18ecb00e203cc0e9819b10c605dc8c5871f293212fc191858d210903f604c8f0301b63e44070c5771f29036e04c8f03009e10b4061409981963e2c02780030202372c06d842d1f1a111c222805b1a3e3e5c07080bb05ba041c7cc93a31aaa2eac24b81a31c1e026407e410780fa191a07ecd1f0fca05d43a540e1809e036c24d842d1f1a01f400185e722ee3e5427f8e7881b7032c7c5807d00063e440838d1f00aa03447c3873501c23e3425180db0182179c65e81eb1f2a3b2c7c4848b143a0bc458a82e881b701f40278f91020e03847c684a313c610cc0a28e7901963e2c68f8f870e7202ec7c88d1f01a2015400180fd1f12078432a80db125e32a47b740fd860a03f2070c04f01c212240658f8b020e347c7c3873901a2015400184ff1f2a178c2f38ecb05ba01c40ed874a820f056c0274101800e013c0658e4302023b2c0cf815b1a3e01f442d82a902d1040602781451cf219147ca8001020213fc7c64101885a013a065c0cb1b96000421c804e8197012c00190ed01963cec2a581008197013c21f84391f22032c2138f8d0a0220ec2448f97094a129c7ca8f991aaa156431f4101800647dc025810721d9032e220804f81960484027809388563e2a027c04f033204841fb84a302023b2c0498f9503be001c72180f31f2646743a987611421013e0278dcb0196010400190ec8243024c7ca8117822e3e4a065c0931f2a013c6e58f9308b2032c0d78f9103ba045a049c4a5000e390c0808ecb01e6013c6e58f93000604847c5812d012a024c2c981990032347c8ce85ff08ce1d4c04c851f235d04b60038e4302423e2c01e84a502023b2c0798071009e372c00182a9025a0064020804908ce347c795851f00aa1e1478185e705ba0a6c7b7821d05261e4439c87231f0e019c1f08f9103ba3e32096c1211f16013c6e5800321da06640968f03037e041a096c0071c863e4c0808ecb01e646743ab85791f2204b40fb8228820f0dec0834121809e372c0018c4523ee49448238e6882033e4c09f8f950a76040473c84f706a5040609f8f95009e372c33b9599009e372c020813f1f2a14ec0cb810103e601f4001859302421f1a09fc191027e3e420d7cd1f01a2032a0c8c04f1b9611640018c4504123e541278535032206648bf8d1f0196033c0668f7b1e0647bc9cf41918006013c6e582091f2a3e4c0c881e7035d06461278535000e49b4001804f1b963e4c721822721da46547809193002a3e2c05a819109aa28e4147c3732341089e001804f1b9608247ca82271f25093e001804f1b9608247ca8f930b86089e0d681ae841301f429d81f30bca00ac00c859d206a024c445812192e64432027c1211e06089c7ca804f0bc63b2a027c1211e06089c7ca80071c86) (q (ReplayFast.packedGroup 6 0x13ac163849d0c6a1aa4496860510ae21646f78abb0a0235fc56c4505ab2a15d4987450186ea13149658187052e395449f42c78c6a144ca92849d09d6144c568886b10ae1fec16344eb8c6a144c9cc449d875e0aa424e860304a5127631a8a54892f010c0004491a42e2262246c48504a1121e69c82d2890b00b42cf829f08f1120e5888b7116fe335459a447d862e1d0a14ec02f127e0a7223cc62b231a18ba047d16b140e023c56144778b0e181c6e9431b815202ac052831b26b90276106809c88db2f2c38044418dde00ca21acd9109ee380a213c57517ad10864a68368882b09b405f8754880f27bc9b782d287ef12a48d9861710a50fbeaa68ab6860309bc9c783011ff50fa62cb85df209618a21a5c34b28d50f9e1bb83d7058a37021f2ca4b02262daa1f0c30126de0f5a1efc8bd07b50f1e37786331eca0fd43e887050782513c85443a592e6030438c82f70ce10e6e9378cd304fa09dc71e438f801a33e41388cf487130c84a89838b25c209c424a43658f5a1a2a1a9c32120b6258219ec61901dd0cce2c3921f0486181c6cc432d88fa407a186cc951b8d0bd63578711111a1be418382390f86573416942e98c662fda114c23904510b7e40188010ff61ddc434881d20f50b260fb8163088613b427486ff1b6d0af68f28960835f22ec0d742b5a6d240ba159c37b19d10ac60588ccc855f469498342ad8c6e511a14ac1f11d150a263798e3684af1b14867424f86f23f92124c6f119fd08ce37784ea84530dec6e242278c6e120a10ec2b3056a52b20dfd103037d08261978e4683df09c483a40ef81de48da0f3c61b03ce0c5c6b782090dca07ba104d6090ca63d1c97b918f0796475c21e81ef179210e49cd41ef8ca6582491b82490942577c97b83770bb20bfc0608625041e491c473854f13fa1d3c7b341e7a5ee10320efc37f1ae5038632f80e083bb0dcc46e41ad835a19ba0edc34d010d074e2b88a510b3507062c8959107fa119c05f80ad017a3fca0dfc64b014e498c14593b1134506ee1b98311133106e61c89138836f1acc2c888cb269a23b20d7c0930a7906b6ade944483370a2488c41918456512a0bcc34d000105de6b38e1682eb158c2538f0e82d7090c5b8416992e61f1a0aac65712e615944d74151859e19ba0a6c8b9106636ea09fc1090df104ee506833a825b044c1d2412ba88a19b2090cb01159a52d45434117944e2ab2083c4f52029040e36092de820356d491b40fd82de0ac207cd5b1120d03be69b85a881c356ec46840db94ea2a7c1c38a7e819714b454c823d15bd031e3758c2a818727d4102901881432d6c1028a4c813f061c2a591a3130e1a5c0a48c911c72175420a916526c619c204dc6c30ab212ec28786ef0d5a244401f88a110d24b1443881d701aa202c24682f10ece1412049c59104ca091c124911308ca00ba047c2051d861b741bf91b710bd021e12f8000809f1aac31a8052808b56c4ad9892e80831b3c30993fa806f1b3c9fd40338d5e0bd2018c54b066500564e088310f5a0cd434389dc801b33cc75d82771d7d001e12b8f251e45000e35d8a328003000478180031f1600342128f91009e3e3c2368dcb1b420fbc02580311a3e001c721803301a2019c39b90e30332360c76580f30232134401b40038062347c00680011e06013c7c78c4508d23e4421780030e6e474400a814c8007001c72180411f2600c468f804f1f1e00342348f91085e3e5c1408f2b00023c0c00190e308e2372c8c98199035a021c8ce404181860032018c00d0856032c218800c802b06f46e5400d80023c0c00681e91f1a001c01880411f2613cc7ca80451f2239748f9926d209e092c0008f0303d2001c7218003026e49c400a8ecb033e43b46e5404580023c0c018804f1f1e11a47c5846d1b42372a020c0011e060514006403180023c0c006814500623e340cc80011e0600340f4804f1d8e04dc93880ef0082152c2a240419f2613cc7ca8d1f000e390c01980011e0639747c880d100ce1cdc871850f023100de69f8416806300047818141001b39e40278f8d00023c0c0068f9109fe3e540f684f723e63e4c22283d2801b013c7c78f8d00023c0c23684691b963e2c0258da11b0606640df8ecb001a034468f815b132500360038e4301e2013c7c78f8d091e016c0008f0300ea13fc27b8f951f2607b40ad8d1f0066019c08180f90e69000600680310001003600081d9009e3e3c0038e43006e3e2c01e8041001a111c2168d1f1f1a03340338739220100360068f92808300040208d1f0862111c08b404181360b7401b8f8b009e3e3c0008491011e3e3470784f309fe3e4c73c8445008201147cb8f7b116a02846aa408f800610b424e842f1f263e5c27a88b51cf20304022c04f1f1e07bc44b812a8083000c17182df05ca3e247b78f9900f6463a01bc13b001b15d4000c04f1f1e000424784871f1a3e4400684251f1500367ca804f1f1e00042438f9109263e640038e43001a347c01991570e761dfc39a878d013e1214001847108b6372c3c280771d9607cc66080c101423dbc19e8f7b03324a248c98f2a801b013c7c78001091e3e3424380c6800300dc7cc800d1f12075c06d8f931f2a013c7c78075000e390c00180411a3e00cc0669157008a1cec17182e90efe3dec660800103e6372c2bc8ecb05923e440cd85ff2b02) (ReplayFast.packedGroup 6 0x1c4039817b120a14b447f417b805603e42a8816502f6027c280807100e60d649e286c10d8a08e412281a30c1e251a0bdc07100e6167446941658056027c4bd88f9134201c44ab8381183a1eec3e8901e81f301cc07c816502f601bc0d98dde82cb03e40b28e110345060649b8387126105962e080f902f601bc03989e303663764279851d1bb903e60bd80f90056189414a849b2b6e03ac016892f03021f2a07cc62702f600ac31286b12bae19b433882a7005200b407c95b32116557c9aa81b125921b7c370813702c905ee0bd862502f600ac038806f0c4e07c46d682690c4e187c87f927f19b107c60bd802b03e20a541799444852b187c33741f182f6189c015807100de07c46d482698ce2575c8a241f182f6189c015807100de15dc33895d7228a422c6cb417b80e201cc76c8bf90d6201c403981bd1d5a15d428e8ed6813f477c366922902f600ac04f81f10e2a01cc0388edd0c5601c403985970b3e068c4f18ed30b9e566c76441f1a9a21b343588625212e07e429b8cac813f05ec2f193a12bf6027a0bdc02b0d6205ec0cb831d005601c403a80731daa0bf43258cee83671ac40cbc1b32b4505ee36686b100ea01bc0398ddb1b4e05ec9d090970e8a188c95b417b80de01d40398ddb1b4e0bf404fc1f1075500ae04f806f00ea00ac0bd8da71dee065c6c782691c1613d428e8e08805709a40bd8ef7013e1ac4037802b017e02f4a6884a709460ec414a8435032e4a3c9aa86270d4a1b3c2d581a304de170c2d3402b84d205ec77b809f005601cc0378bf9032e36246ef904b09fe376214ac09f17f209a40bd837b28aa0a5489d82d6852b01bc04f80731bc209a4a2a8ddf1dee0a546eb443584d2515477b809f00e201bc6d68db1052a368a015c62504d251540bd8ef7013e01bc8258467005615a40cb8fd50b56170c21a85b5103615ec257861f0cd9170e03782951c0e13fc6ca45ab80de37f46fb84ff1b1915a6134945502f63bdc04f807100de36b46d88295075a368a14ac7050aa6272a134cef7013e01c4037807304d207cc0fc8da71b3a189484b856684d33bdc0bd809f2a0641743588da7206a4a3c3a280290d4a15a40378075017e12b4254859704d2068a0bdc09f00de01d40bd80730542376a0bdc2a11dee027c5fc817f02f60a542d594d11aed16ae3588ee524961b34a9e417b85b24e246e4862102f509a670082691b99027e77b809f0b563bbc03880730baa170c4b2925b1229170e03880750de2170c90445d580e201cc4af925b121d170e40a86ab294916ae04f807100ea16ac4b489bb12364e1c3e08eef102a48244d445ab8b56170c053409f813e16aa2dbd26505420cc41b583a902d1027e1bd809f103d16ae1bd8eef044216dc2ea93890bae18cc2d5898e8baf175c355807500de17644d2840509021fcc9c145d980e201d403792550aaa204c40a87f310fe12042028983271624ea2ebc071137626a42aa822c8bab4e040388075139626dc35692092126219c319938913bd16de1bd82211dde01c403a85b712f6272c4db9209102e1f0c9c3892a8b6f0dec11093811dde16d42db89a50d5a219c31989bb1f96170e16692808b6f01c403a9255102e1f0c2db895b270e24222dbc07100ea495440a887f102e1f0c2aa807324a64e2c49845b580e201cc88185b51312272c92989648b6b440c849807100ea01cc92a852b249225ea2d5c071128e26a4a9389ba8b4f374470a85cf1c05169689488fe8b3b233c296c6c506b114064ad893129ce25ea170d209101a1a9a06ec07100ea01bc06e951d138a14b44d892091022205c84087770b3a25d428083a1124a254435388bf296a0b844794501aa3a14044f8459d80ea01c406e951d138a14b44d89209102e1f0c2ccd387124914b606e951d138a01c403a806f113622fc2968539897e3402296c0dd2a3a271403a81fd2052547428089f1124a204440b90810f864e1c4ba83a112a252d447388f28a030374a8e8925138a01c403a92550aaa204440b881521021f0c43f938712ea254436295eb0e0e0dfc31c8dc9296a23ca275d267270d132603a902881bb547406e44218a96152445540dd899222fc27581870a960de4036807100ea01bc0398e251c721a5c5fd8c0517521294210862501ba037c33844eb89d6275c492807500de01cc4ba93870f7e1e743f98e5b11e61e1c4ca89b089d713249e988be8993249426489f10dde01c403786af0a0223cc29686f910d234443bb87f5136206a427591be8a5b18dc4794501899227c437785010f0e26c2280c07100de1a9c688876d22064e1c4ba8633035e275a264c07100de547449284c912ea4e1c3df87c10fe61dd439388bf0d4e06a44d8810d1e9e13ac35a854920ce23ca275c40100ea0ab2264c371074214e426488bf030e543c4c3836b0c4a1c62264c92500e201bc74189b10226426435342b38d3e132426284c7090a274c159802e873b53d41ce9028893b13ac24e822f07d513ae31984eb0de6259a275c3eb093a0b1c2758eef07d633b453944eb87d654ac739449d8c1618cc2d585f3080a169493486f10cf612741f591791df200c4564449d8c6616ac2028eb30d7a3c34559439d82da116485a410f86f6152c1ce8733021d0b1e1f584eb058e1274280852d10d6215c6f7822f167514ee49f836c8a5b33b41634501a8ba))) (q (ReplayFast.packedGroup 6 0x3e40c081af10ae203c0cb87e7047206420cbc07100ea4dd448a4191901e1e94038807528962504a00852a830316440db86b31c4a01c4037807304aa06041fe819108f214d46ce419183021f9c1528eeb118649d20c0c1b704aa16449df86292362369c327864d222e56143338903230905ee038806f113e1a9c49d40f981f2215a06ec07100ea037207cc7bb00e201cc07c88ff06b6241207cc7bb270e1e940c8893081bb243c9048914813f027c115898f0486242204fc02b1212144c015941b126d00ae01580dd121224dc07c88d700de01cca5a823d0f521e74943402b81f205ec46480f902f6233c07c817b0056485c3b89081013e512c444921f0472236c94188e882f700ac038806f02f6069c3ba87d7226905ee102802a82cb1e743ea9134805700ac44f802b1132037445380f911260c840378073061208f415d40f9805601d407c818102ca22bc44c90291022205c84087c3270e228c44f944b0472011a0b2c165013e060407c80dd02f6065c4c49217040a1dc43b687752102440c3eb938712ca25044b083bd021a0dfc28d93a12a0a547c98c90550591065e06e80f902ca027c0c0817b00ea065c81488112102146c98c8937243e18644c7419782ca027c0388075242e08143b6877521261f5ca80852882f701c403a806f122a05ec484418181f200ac06e807100ea01bc0c089151212226448784bd040a34020c0c18101f203740cb89a5130613244069216832f01c403786a7032e1dc44a090811111065e038807500de0b820c0c6af01f200ac0388075115e22ac378920910222054840819710d1059607c802b01ba059445388c5115e06c444f416581ba03e4038807500de05944e589a102f7081429c416581f201c403a938101ba059490b876d2126495448a85b50ee242040bd89a502264f8c4a0417b81f200ac0238239289625020b2c0f9013e03740388075121226243579255102e20543e18869270e256c1508633131e1d7c92f40f981f20604495818102ca027c01580dd113224144848373242e08147418775121e1f5c91f817a8303059406e807100de06040d481f112b60dcc74189830d4e044c87741f18302027c0f881a902ca1ac406e807100ea485c10287710eee1dd484088250fae2584a25888907820ef40868239060e0dfc9d0855110ea1434936895f06e6468c16d85310a5e4a4475a41f18352060407c809f01ba268490b877121022584444810d293e26da0d4c09f02ca1ac40d48549234624c20d4c18101ba24dc49d9217022642620c0c1650056228c1b98e83113e00ac07c88c5013e059445188ab0a1e147404f806d0e7a01cc0d1830104be0a847bb416580561bcc0b288990d5e4e1c3de87c32102060445586f9032f227ca2582390ffa12ec2878839201e16142d184010b7a22ca0c0c02b02ca2264275810d293e027a0b2c16500e201bc90b88cd0eda440c9c388fe82f7485c3bb882527421544287887482cb027c01580dd00e201bc4538909270e1f043ba86a7035252844c140f981ba00ac0b288a7032e01c40378e83130603e44ad89090dc64e1a07cc16501ba065c74189830056229c377807100de06bc4c7863301f105960cb86ef013e01c40398165242e1db43bb90312206494c0e6818102f625a20c0c165035e06020e6c6ab1ad505ee37786b12346197c74181a30d8205ec350888b13f218e437c93ff0c66251a0bdc2a124ca48d429a837f11f618b20b2c17b005606bc4598633013e1ac403a806f2346108420284810fe2187c0b2417b805605ea0cbc02b06e6065c0c0817b914605ec3e190a68303037490b876d20621c2ca4b8180832f0374484895b270e1f0c440870b207a06020bdc02b01ba01c403988a324a6229a0b2c50f28a103e66888908813f03744cd802b117e01c490b876d2126027c89e89c4813f00ac45f80dd1336485c04f89d70eda440c2cc89750ee61fcc3ce802b117e01d40378073035e1644479863705824f94156409f805622fc06e899b242e1db4881859912ea1dcc3f987750ee201d403785a10d5618cc43484810dde1a0c343840513e226c42628549124a22443f69486805700ac4a8802b124a00ac04f88f3005603e44ba80dd133600c44e281b1103e27c207cc02b00e201cc9e28239246618cc3f389d6813f0374015899b013e25d41c09592813f0dd401586af00e201d431b809f138a1bc46bf886921022054a26920913ae569c4d8409f85520dd4036807100ea01cc2a58187013e301c5fe84630c4a0a8c1528211030a0a441f9409f805618dc15483210d5e573c84e9081021a5134a7681cd2b3a275a015c0dd29fe00ac07c816502f64e0404f807100ea08bc0cb81b111f224ac4db86af0c6e410a0bdc8e1128224540bd81b386422f6a0d8c38b00e201d492a91212bd5065e0388957119e24ec2aa8637045905ee4a0838b13950596645809e81f3027c1ba80f90442262207cc9370056235c04f807100ea242407c89832412204484094b481f30dd42a691a0813f03e404f807100ea01bc1d68165032e25ec498838b02f5065e04f80f902ca0eb4358807100ea01bc0d8895707023b9c0cb8df88363027c07c8165075a01c403a806f070e05ee77381b31bf10596038895b134224dc42087c3110240f207cc07101f215440b2817b12b624dc4209131206d05ee0b280f90aa2) (q (ReplayFast.packedGroup 6 0x426c78f837f0eba4aea23dc2431579119e5a08a790c6a0b1c6898b42858f261416389a7168212740208b44858f2af40208b4508ce197c53c82c7168250b411c851328362bca233cb1b168e2af45a28f43168250b411c80e1209a223221ad203154504ae095866e8843146c37344078d7a14221fec24d016900ae0158766813700ac04d41e5805607921f9c02b239d03de01580f687c300ac87343b180563bd2007c02b001d0eae0158750814700ac051435b80561d221acc02b0e8d0cde015874a863b00ac391431380561e8217cd369080d0b86256918285932d542028b46858335dc13342bf96fe29146c38b3485774bec18b89351fed056e228815b08990a9e28d834a852b18d44ee41f181f206c60df81b083bf091426941b1836253fc5b894ff210e39440f8823103bd07c6a7f8ad70486421c728805d1a4a4efc54885cd03e108ae6d98b4c8363186ca6f81b107a5077e02e834d010e2c2a0dfc1bf03be088e30d831283bf0ebc4de81df044602d20efc52104260ebc58393fd15a60c8442b88550f4a1ebca5e8a8d0ca2223c4738b6f03be2caa0dfc22b093a06fc12a8ad2837f12740df8b2b04ab186c129c64b01dd06fe24e81bf04a608e43f380b508f62dbc3048b6f0d761bcc36c8c0310ae21843c087bb0fb20dec7898b0684a7357488c41bf96921f9c11c9119037e1e8a115c81f0456186c129422b8daa421c728834d04621274583808716dd07c6a25929483633cec8eb40f981f22de40f881b112422dcc56c8b0d217a2ddc1158a930b9a5132115c0f916f206c44908b730c6607c485e8b770b0e187c1a58b4f15b22c343578eef148208148a78b310602090c303825f18b2418a0d8cb610a1e08ac07c8b7903622dcc30e87ab10023fbc807422b961a03e45bc81b116e6187456c8d8b289507c607c851d16f103e656c825501f20fac5b940f984aa29044e6829501f208ac2068b6081f3095407c8a93205a16542008b610c6e07c214ac0f9047a2a4a12ac25516e627344e18b6104d3145430d8fef0e5d095607c82c7152503e607c8609025e2dda115c11306761af496840f9937e2dcc35e886b0a26215c3f382391e422cc43d280f883e304b452041b195b206c456c8e6516f106c630f84bb215e147458686cf0a1e2ddc3038cb30a2106a60d4827705063ed20d4cf831fb1069e6958d530b9e358a0d1c113040226b457793bb1005065e2b2871c83234cbc9e640958da20f8400086cd012a176c0c0c24d0122097c02e41758ac6248a04ac0950d224d340ba417b80ba2c445568ccf15dd05d604a83d707b21b340ba8b11155a090c741819082eb039c0fe86d1075e2c3c5548a151a8a144c3048dc30aa22bfc38e845d02ea0be465e4095812a154438e91530cae416204ac6d10d9a0f84000818107b207f42ed817b04be2ab4535823d032202541268f5720aa1c3c740898083232ab458181910426045a0c8d2f906750256366818107b20f5c2ed8a6b01ce44fc50c8095010a37cc82a870f094a498a0c0c3d903fa35120bdc6cd0da201740c0817b0f6e2b520c0c7b7161105ee36886cd00ba1edc28990f9151d049e21c866929f6422208fc49f275903763198248813f181ca14409386ea061c965861b0b220404465853a80eb1ab437c4073a46a0a841bf83bf10e501c63778eb680df28240428a5c80db157431d93b6805700ac036885710d501b6036886b005501b6038806f00da024c3b788c9013e00ac16384912b52246a038c06f00da203c3b7809f00561244018839d122901be06e806d80da1eec9c387a500de512c498406f8f7601b411c87e704860642036c093101e1e943cc8197034601b411c833b066a04343468f4f030201c403a852b11c101b60d181970056024c42c880f0f4a1e64354806f00e61f9c05a854d280601b40bd8e5b00422382036c37500da3d3c0c392cb024e047c49f9261005d068e0cb80930fe201d4037840103461f9c0d386330901069e3f8807500de23a431b848083471e6411c81a7081e068a0d3c7a528961e6403780731cb6233a0d1c18111d1065e04983731d06027c015809310c21f643d281970472302405a86a3063e1a8419b87691b3d065e3d280f910b2203c19a944b0d1a05ec01586a90c6635fc4a0417b80e201d429589ba81f314f411c8335063e06bc3ca40dd8f76027c03885a51209024e3f8879900561aa403a806f00e603e404980dd0fce23a431b82bf08fe208c18384af0dde4b544ef40dd8f4a1e6411c81811192512c467409380ea01c4407819724121eec06e82390125037601587e7016a26ec018819081271eec3d2876f0126512c9c3817b128e4e244984093901e1eec04f806d00e6246c47f80dd2056024c48241978f4a26a43f38239121e512c49d418180de01cc94340f9893a00aa04fc09f01f200ac7e1812f0345027e04f802b0302065c35f83af012206a435981a7269a14842ca892b136e493c46241a98056027c04880f9049a277c3c385211352145436b41978302065a0d3c07100ea01bc3598d710c364d348c98e0d1bea36bc08285350731065e07c809f005601b41d78957128e269c7e181a2830300ac04f80f90122448c7e1860303460b9c70886490b2e09344f785fb24e503e604f80f910ae060411c87a500560ebc4a3944b1235064648d938712d10606048802a81f3) (ReplayFast.packedGroup 6 0x37c6e782fd1c223fc436c885f10421c5c0fc929b25aa12bc2a885130af5037e030864b0e2e48a40fc90872a660dd40d1854b030e3244060817525aa237c06f81ca82eb152c0ba84ce834706a40309533021e127412980610c961c5c2a890870922180c914837f0d520fec7f881a30db2217c42c88210a2a15ec25792d5060e4cec53d8b490de2573a0d4c031103d068e35486d910ae1c0c95e88230de207c20c8c60307a506065608aa91c362ad205bd18b1c3101860c08061021e02dc35b86db10ae1e940e98191093a094c57f944b0472203c34c80b50c96155c314828b08b2386c8148b25130e2d720c8c061016e12741298aca816f018424e8181032202dc25d81a2816f043c35b86990aae094c1458ad315522b0436d8e1b10be218455a88210fb2261c05b8a0483470604030849d03221adc0d1943b0db6215c3d28253037e0c3c4c381a91d550c3e05a942f142906a611c80b50d32155c14586b70db6215c3488fe106f606a411e8a708353386c3cb8b8c8347238c08786910f4a1fec26c811304a62d24516854b130e411c80c8eaa832312f435b86db10ae1fec40784d70aa6210c814406183021b340c88acf034601840d48adc80c31b34368806100b9068e36686d100ba0e9c56e80618b0e01820c8c19104aa064444883a683231b349d9818103222d940d188910d9a2c4419086eb152e42e453794b5148a42044c38d7f16e1068e36681a3166a0c3c37590b911190c3e3668a450da21a444608fe11622276402e82311a4a076a0c8c1910d9a1b4402e86330665088e28886f50665064636686d100ba161c0c08b0300c3181c03041818a261b3499686d100ba4f0c1188087069a088c9df932926b6181c1f94095812a1b4432d8f3f182e38849a4830e82f71bc4a78409583220cf4111810f063608c41d085db012a42e40008371030205ea1d0d08707424a9c3a64095812a48a20c8c3cb07aa0f4491492d50f26064472e433d8d9a48bc325909728aa0ae41d192a7061f237c96a42e1a036408c2918ef0821f043c0f383a7021f302c0874155a6da0242087c3fd016a043c9768d24821f043c2a8852102aa1af428990770dae07f442f88e710421c5427d4235a232506c575415585c238ea087c2e102aa08d419e8e3b042a02a44788379061e022c80b810e867b08d4478897d135e1c7434d8de512e508d62318235192105568688699016a05548d2864b0f26155c1d19321255105561708e3b06e20e848478191298e15942b18719061e461410b815485c30b841d34253874e06a630d889104a505f646588ec824f1864a628619024e0e9c0be82c1094505f60be86192989069e69681a682fb18640be81272b660e9ca9e84a2833b0eb4002959082fb1864093866f0cea06740be88bb236248dc8eb856b1dd610f471c8005170a4a2c28e86e702c60fe46df419d8c4a56120bec619298a049c1d383ad024e186425141278b22186c2dd8127059e19d433784a10c7216e421e837b0dfe13240f384012bbe248421c8d6f217a4c64373903f11761a6c5e483ad09ba00142a280990351049e26481e70c3616ec4b683ad000a13340f3861b0b7213240be8921067a4fec49e8bc92bbe1b3c81f896d075a001434d8439087a12dc78084dd0a8e279409383ad1e2234a46638a0f257606742878edf1d9a09e477844dda3f603ec98444cd8cea4aac8d8433d924205f42a791a082fb4e2430d896d0442079c2b383ad02f906a61d68d292576143c34281a91aae03e46ad852319f505f630d88bb24fe0cf43268d6502fa2f22264c61b1176101a261c639216d129608f81f31149124633787191cda1c5a23dc6c12b3e4faa233c37319e23eb465e900085c30c5c1bb92f72542186c5e48d712c121334896822305c2445c9508377266a119c312854688cf07e40d783b485c30ddc950847d11ce088c97b861b179204143299609099a0bfc79882e10a8d029e11c80a715f22bb488c87a30f5a40c4430884b10d6119c58b40a78472029c58f91190f461eb48188861207a21ac5ac8467a9ee0172053c23928961e8c3d2903122061f44233902b07020a2c1de8591014e18ac7e5863927fe3bca233c23928961e8c818841300ba1864a4b896d1675104e6ae944a880f16448898bb887e71bcc17441ef87160c843ec87ad0e620eec0f7944a80eb18dc03a43138c6e00ca163d4b513d644d214ac4dd1a290a1e122829484cb40242ba8f1a83a7074c23d8b4129ee2bcc23d8b41058e2d0c1a687eb010d074e5a381d3167e09945a2828708ce164453c82c716863f0c42b84130f4a1a34a5e8abc83a709945a2828714f20b1c5a181d316363f0c42b87a52b162af20e9c265168a0a1c233859114f21aa45a386ef058e2614049904d0fce28a411c81d3080240b48b14287968e15641328b45168e0b1c5a1860926360dfc9db86391b922c6c1c983911f8621743c4863d00da0aa4360897f0a26351483c80d507e60c4c39c90f7080e336c89b91cb050d101e5a28fc310aa20149268407098604ca132c265168211ee23d849084cb09942ac8b4684cb2bcc94082390b222af48858619168e1bbc1638b430642097ca2584950f5a0dfc95d86f9000a099482644a3800a5612248c2c71686181c55e82c71686161c579849d168a53fc5a386ef20c618d453c944b0f521e8c41b87af0d92))))) (q (q (q (ReplayFast.packedGroup 6 0x33e06a80e3003a3194067866501d1033e65781391932064c644801d18ca038c06780550cde32d430a81e50b9e313c13780650291064e348813901aa12d425b80c70326100422986650e2e073c6578c9903c613fc5f841e38df61a549388541065d073e35a86b30d62072c9e189b3275618cc446851326b625341a641938d6a035425a84b701c600743588193039e26cc0f4866f196e078c2ba8c2083d3007421d93ab18be09dc61890db1891073e647843b1961064e06a84b5096e038c00e8603116a19bc8c781e303260a0c63241938272326c5f9857517b9056e65881cf196d04e606a80e3085e04e40ad81931962073e27a8bf483270354071842f0272056c00e819317c613d463241938506038a0adc01d028904e600e80d5085e038c09c814598ce0a0c65b413981aa038c09c80d5085e031c0a2814318410516071801d018e0a0c0a18c10827310bc00e857518ca03a61418cb0818f038c06a8c79018e304c074857518e903a600e815a818f03540c980c7028a31d40f480e918f21bec34986fd096a086409c94cd09e645dc637842f24fd031e00e86930dfa0f5c8b981f501d212d406382ae832731e45f284f501aa038c00e8c7502b73174222828318f9038e5d080e3170e056c27a8b9e82b72e840718b8701aa10b427f8b9a81c72e5c5d0814b02862e7c2ba8b8a81ab038c06a801d0ce219d437d869502b60154631819317de2fcc5f8848b087e2fa47c387350aee11a45ee85530ab2156c5f6847503e20d642538ba70a820b7448941938326052c0a28c7918e615dc609419381aa329463a8143183d056e07180d5170e2ebc5cf40e3803a19d433886b302b6330c0cd830303262e840718c66832713fc0c9419b8956469a0c9c01d18c22e6c13b8c4a82b7035400e86710c7219d435986fd0d621ad406885e104de2eec169815b0dd6021c065933d09fe318413e8b9a82b730ec27f8c32829300740c940d581aa007433886750d66329c2798c970c2a12ac21193ab198630da06ac50d01aa15cc00e86750c2a0074633920f01c709dc62940d5973e2e742b98ba081a3034406a8b8f04ee308a06ac27d110d034600e8b95185209cc6204065803a1acc37e822500c9031e0748934810349c4859816280f7007413d8279172901de2e4805c80cb391c126405180a21acc35a8fae803b007437e86972b9601dc009807b004a3d7404095c2803b0074032815b0c2a09b2032c0650d6605241268e41003a034418780650d66031c0a4824d0792052c04886b3049a1ac437580e3184630bc19f8bde818f1acc0a4824d060e0a1c9d590110af2303a032c01d0896052406386b3061e00740a4824d0cce112c21b80d10c061a4435883c9028e019438c82d101964eac37586891835031e063851318e9019618783c901a200743018697028e1124225815300564eac03282d105963702015cbf1183632946278c8919322f5419f80d505da1224015406580ca0c1c35886b527564f0c289819b26b5072e289932882b71a4cade40d1861e0f5400e814101a22e5a0a0c141086e112c9b340d184260f341ea86fb0d661a5c37e86b501a230ac7e2824d26da0f9c6df8bb305522144236885b033e2ffa068c3d5003a4eac63a843f086611146368c6f18e6122406882731c1e0bec00040e38d661ac412686eb018e2e3c60781570296072a00ec01d03de1acc34986910d62038c0a4824d0dd630cc6a885fd02b5038e00e80e282b71ac402e8f1d2925038e0a482fc803b038c0f7820f080200740ad86bd0a261b6c42b87fb039e484a0adc6b5010e1bec34986fd08a211340ad815f182631cc2bb95bd18f20e8413389b507b239120e7c10d0d6a021c35e86b3093a144c36d88610fb2217c41088570f761e9437d86fd0d2a12bc83c85830aa20cbc2ac81fd0a822b7c7db8b13039e061ca5a8fc5166e2a6478980910591007635a86b3093a144c04386bd0039083e35a80870d7a1acc24e8513133e00765b3820f0ab20072107c6b5010e1acc24e8b6724b237aa071c6b30d6a021c0f780e301d63b4422a84510a1a100424e820f0e5e2d9c6f586090c72519c5b1420f81d6039c9ca41ef861e1bec35986910d621a541e58149068a22a412686eb041e303c6a8891f03de278c6868c37013215dc61d43cb8d66052471d43a3880a134a1d0c6931fd90d1605e80ad20390cbe35986b1065d0cf635986970dfa1ac46358c791d260ca2197cfb1093a3a12063c6b30d620934063432995f61274536430f82923914358834d0d661ad41268c2b0dd640646b080872a7a032c1c58c6a85fb1acc358887685971acc78442878d66093497a41ef8d66052412686b10cd238ec02e86eb184630f42e38c3e83972f7c1a28bc6837f520ca0f93a48353180c14341a383de1be20c1c6ab0c6a51f20bac58707220ca4360825f0c0e0b2c24a87b10f6a2e9441b84f90ba5037e0e38e24811f021c5b28061215d021e1ee80df021e01841298175010e074c51b8b63040a182435d922b10dd021e129810f02ea023c36a80df07ba0d349278a15148628b462a825f0c120a140438a23060227da0bac0df07d5023e08780df04a60f74030864b210e124438b86030aa2023c35d83eb1596420ca454169865e4982045c37500ee022c04685b7030605fc0b440df821e1274129908700c2192c24886032452) (ReplayFast.packedGroup 6 0x1bbc55f860705d1034e06880d9169a034c0688abf1456493c8fa81d281b3038c51f8ad7040a036412980f901d22d7c076c113215503a68fa80d981c62dc406c8b2f01d22a44076889101f103b651f8d75161503a60718a3f01a2361431a80e9061208aa074c6ef03e1038e06980e301b203a4510924f23ea2c8a074d1f501c602d411c80e9146a1454a0d8a1281d3094c07c86ef1b0a493c2649423150650e2071ca0301a62a9c12980f92006347206cc0d914062b5c10280d3069e095407c8257154d036619180d90472038c88c87a50fa21e8c818834f01a6095407c85051291036605a80d90646038e51f82050f4e0e0458540d9816a05ac51f80d504a603e206ac20504c1034e068806507d62c1a068c0d301a203541f58b070cba180c1758f5a81ab034c068951d16162dc406a801d06ee2dc44e3921f0f5a1c040e392af03990356a8e8a91161618d40d880d481a70344069951d1616079c548876b074e0356971803281a7034405a823901a603542ca8fea81ab250c20640d3803a079c05a854f1c4a0ae40e040d1aa3a2b5c1f58ad301a200740f38917016a153c71281c081a3245c20640cf824e2c1a063c12715a5030618f8ae91e9a299a03dc01d0e0101de2358e2e80cb0fac05a823900ca104c560406580ca02d41fe864b210e224403b86030922160434c95b880ef01941fe80b5112208e41f58feb21061cb455a406580ca01641f580b50472170456f8f191fd5019602c806500ee180c05a807b1c221924162866e80f702d411c83eb00b201ec523806500ee2a6497580c10f364204a258ade81830214475407b80ca180c02c8cfd00ef22d430183eb14862df40c8864b0922160468684590d320c1c075849b0aae24bc1458e3316660ea438e856516de081496340658cba01641f58adf15b62474728405987162552028c0d30c821f3440c83ab076201641a04043880a456a015c9ef1e910076028802b003a41f2015c05100ca051c0af80c1005610dc5f58043018e2fc2021c06500a20304015844902b23e92015c02b01820144032815f028e056a015c05100ca00ac359869102be010c03d86930d621ad430180cf086217f403b805d0c0e072a060c05100ca054c0ac80d48057014400e802b088e112c33a402b818201ec02886b30d621ad4068802b01b210dc2158c3d192613547fa8ace81b3038c015c0d100f60304711810d00ca014400e86b30dfa1ac461c8cb1089210dc64c86eb05b60b4c06c8159028e0bfc60d8bf103aa13fc65788bd005617847a240d180f6007435986fd0d62180c06880e9187201dc37589ef05a503a606880e380ca01440a393ab05a103460288431019f180c06840c180ca033c0604077989e32c434986910d6232642fe8076818301440af80c0819f0194028815327562f1a03dc06500a2056403d80cf021a0356028806b00ca051c0af801d0dfa1ac48c890c707bd033e06a80cf00c9035602884470896034600e867480f70194028807b02be033e02881530a262f52060c15317a901ee032805102be01ec37d86fd021a07240608051086249c42898bf117d6031e27f8cae80f70194028807b018e112422380cf00ca01ec35a80870c72014400e86b30dfa1ac41f581470a263edc8c8939d2065033e37d86b30dfa1ac435a8bd50f72182c0e540c780ca01440af80c19f4a307c652407b82a60142032c051003a019403d84470ce901ee0328c7d003a31740288c75275609e424b8c2a80cb01442258c75089231cc0a0857918250146348807b24521a5c06886fd00f60da40328051093e00748c183db018e033c5cc407b80a2019425b849f0d2607e448c82ae80cb034402886fb0d2a01942a280d480cb014400e8671095a01f407180e90cb215940608065003a01ec358821725ce0d3462e82770001019600e80e90ce2014438a807d095a038c2b28659018201ec03286fd0d6203b41ed8f59089e4b9c1a68c5d04ee3342074c01d0ce201446f38051003a19c425685510dfa1ac48c18cf707b60d3419e40e380a203562b3801d25a9034602885e301a24b6400e805103e619c466092d51da1034696c80d100a207cc348849f096e19943a7871923e5034603c8051003a19d433784b705fe047a03dc07b096e014424f869301a21c4c15740d181a2035400e80510d2e1bf474981f903da2e641ed80c681ab1a4c8d28e510d260352068c0510d2603447938e5101ab09bc2ab40d180f6033e028849f00ca154400e86970dfa47cc2b38c832306099c0fb81f30a3e0f6c0638c8517ce305460084f70f0a32245e681570679031e35986b1065101ee00e86750c2a483a032c06500f610cc5cf842f173a031c2bc8b8a818f01440f6806500f610bc254801d0d224b9c8638217074a33da03dc0651746033c03d8b9080cb0074063842f0cde0194634828104f630a48628c40819f00740674065818e0074217866f05060192067cbbb0cdd031e00e86750ce21acc0cd8bbb19860342032c27704fa315c8628c3c80a3031c07180d5003a01442228145088a10b40a580650506327c27f8bf480cb007463084ff17c50146071801d0272033c028866f0c2a4eac074806509e63182032c27700ca13cc625406584de01942798c3281d300746338c3b04ee314c137806480a3035409c80cf01c61994229801d00a24eac61482831879)) (q (ReplayFast.packedGroup 6 0x94c30d816e83df3d3c00f41c986f607220f5c1cf003d07a629f801e83b7117400f41b9880a4aea0bed5771ac905be91b88bb0126067206cc54d0a320acc2428e3f23a9024e04980d88213007c3788c02812b07ac486902681172b0457b8bd3228629ea030c37f246a29b202fc05f0116087202fc095003e017c5bf855901162cd456e86af00c22d4c5888483037240f415f816d10fe084c8ec882116ca072c9a5409595ba022c59a806116a605f452280950f0e1d6c5b2409580be022c59a8add06461abc5bf86ef217217d404d8b650a92131428c953081172c440458a9715ba42e402f844116fd022e030820f16a5018656e8061148a017c0ed8b7f20423474588406180c20dd402f81db003e2dfc95186c30116428c44087d9077a07f40fa408b80be07a45bf406180be076c1db8b7f166a2f4419192a30d86341c851830710f222043d287bb02124464ab88a4504720a2c1558df1152d017e02f806101162cd477781f680c302545a98add00c22cd4379832303f207bc04a9315148a2b745a9940f28720ef40b7950883f3503c0308b35012a4c545a990b9229e2c42030c095262a2b745a98b1111220b1c54b405f8456291402f808b0439017e1158a4502fa018404a8add16a62764045922921a22cd41bf81f900be0c8c145829b06aa3b043dd866325a908ae0308b65012a2b745a9940f040a044c11586f521a2154416f92f084572d9456e8113012a2d4c096949d27c211d499f4217842e47f4a5640959622025454b8add13b220fc1268321297a1e8c3d7864b0d96394402e823104be426c1be8c251e720dfc91486990c52278c79784fd0b9647e204ac9d90c96025499088e683b72dfc0f4817d076e4c541de87cf030b40c4385417d8332076c0be821d01162dfa0bec18516a62b740f4870b0ab22c4443c832111aa1e943dd81fd12c2043497f8b3502fa0d5a0c2c21906f2152c4ec81f7166a061c965816904260614148802e843b07dc59a42198332076a0b7ca4502262d94086820502de1e8c3d590931042141c00f8553205211ac2bf416f948a044c5b2810d0a0e2914102801f04322cd40b79119047234c42a984bf102e39843ec87c300fe0f048959222843329140898b65008e207c11c8b7f297e3d8a10bc2b727c21dc43ba90810fae0cec10e83c0841f276406f41f7a1722b7441f888c83eb12fc3858879101e156489c949902da07d42a690a483eb1c2c43f882110f21fec2ac8b650396274426b41f18d5e219a0f7c381162107b625e852483d30e2c58841db918207220becb350f4a446c2a5810d02da17b435786f32172208a045c3750116072400f408b811605f454b408b93b2018c045826300ba0ad40ed8b1082fb1bc428f837515ba18dc25f8b110d96192c11783c306be01840be85852689079652f8aaf158e1e2c571401d803a121a0f1c01d208d075600e8314839f00749a640b9803a02e20e4c01d1fc106f600e83988263007409841b1803a0f120d1c01d0379066e00e87f6832700747124191803a417a0bec01d0d4905ae1d6858f02cf298c2a98fba82b72b941918b3c8297149ca5b857c829321ac848839c82533bf475485231df503e689982ab2ae103a63858deb06fe1d7453640cf810e29b4063885710aa21843d287af0fb23aac0678b131f3e2baa067c3bb04e25352063d243179d00ae2f8802a80b300742c88101246e56147758059026204a42318253000a0304aa092988183164493f91d7117635bc33a91e3087210f40b34059ab0a094c1d68004803f016400f951d019e031c55f80c715ea07c4377801f0182147485790bd0d362d2ca5792390a21033e063801f2a3a2d22063c0e9019e031c00f40e981d2033c55340e981d203041bd81490b820be4303825f003e06c407c838b019e0edc777814b075a35dc1508ac9239218cc20286390299052e30f8fa08293007c067804115a903a60678a57036203e4067900329cd033e0d880f901d2051431980ce828b1bbc35781a281d3033c00f81b101f2090c060814108021014a518afc819f07c42ac80cf071207c2067c0cf003d038e190838b0f4d0166093801f83e2007c07480e3028a0aa406c8058828b03a4071801f028a01665a48059160d05160a48145003e030430d93890b223f2c9f6834d01c22ba42ee8b2d00010526071814502920e1c4aa414981d2038c00f8b4915ea03847518b4a828b03a406c8a8c81d31274071401f81c60ebc00f87e703ce43542c888cb08f1007e0718e3b003e2cac4de80df803a037a00fcad301c638ec071810f01f203047778b5d0122145400f40e395ae038c5b8824301d1050631986ef0273456c1b281cc81d307c40718b710c662b5c3f18b0a81c70364060938915ae03640608b2f03ce186c1298b4d1f9648dc1cf80f881b316440be40d38c6a0a32068c01d2345030606081b1154e03e40688d751405030606880d3024e030451e8205160e036407c8e851a3903661908127137a1b3439e8b6f0d92097c9158c0c818306c407c86ef0d5e03043d68d6a818318cc060921f1425030606981b101a2030408981b101f21bbc35786f9109a1f6441581b101f21bbc35794392906508c28d90bd013e2c22060c0f90dde1abc0688961040a480437c816d0eee4f84a1c92e5213a47f41bf80c081a3034406980411696049c5a481b101f2) (q (ReplayFast.packedGroup 6 0x1aac060808701ba052a0e3c0490542073c11c81e700020b9c02e8587038e083c319915a838f079c00082e70472071c02e858704aa101430386ab0b5e20b43199382838f030410a808d0426039c31985b281ff012416681e71ad101260558377062e079c16b82d3009244b410c848c81570c6c05583772a9611f403d92f703ce071c86e40ab815602a418d82a1076a03fa12ac1e7000218cc09881e700020ccc173805c849f212c7b28878848f03040a586c30ab2579210bc6c123ce0a2443c405f840a085a000c00100bd0866000821882b700040ad4235800237fa118c001265901be000806e822f000408b40db8002036a115c0011271028600080a080bb000402e421d80021baa10ac0011ee9084e0008e9e841f0004864420d80024d6a0fcc0012b1d07de00092e283eb00047d841cf800249720e5c0012171072600088c08383000457d41bd80022f0a0d8c0012b1106be0008926833b00044cb419b800226720c8c00113e5060600089ec82f30004590416f800227ea0aac0011589052e0008ab882930004556413b80022b3a098c001160504be0008a88821f000453f410980022a7a082c00111e904060008b5a81df000459e40e980022c62073c00116d9037e0008a7481b3000457740c780022c9a060c00115c902d60008a6a814f0004518409180022892046c0011499022e0008a5c810f00045044077800228e2036c363280d019677690090a463ffa031d4ab003d0166262801e8023038c2ba9512800301940438077000200440608ad0802347d4036400180da47d400880012aa6215c3d2806d0fce08e4ab0807700ca512c573400180da022c30481e70001004603b806d0fce08e40438065011a44643d6886100ee01b404580590fce091c04380632aa63f0c0088b6a811b47d4594407784d201b2000c08b00da164403180590fce3efc36a834d0002021c7e582c500ca0eb45318fc104f2186c7f1406d80b2022c1bd806500da4bdc18b81cf01220554242848d1c8e0234026829b049e085410689e880db018c24e80b5003e031c2aa806d0c123d2c587838915b501b602c808b06f602d400f80c71b6a155424e86b900ca021c69e80632aa64f5460193b710ae217442a82f10f4a201403b8b1d16a2262c560956121860e4c120806d0476029a03bc0870d72019424e8d3d18064f540458059070e35ec592851500ee4842063c0b5093a01940438d3d00c62df459b8adf1e321aec7e1832310ae217c98f8c03101e20840868e85003e021c24e806316fa1aec02c80c70a9a2d9c28a83cf23d9031e043849d13c2007c0458059018e03645b340c780b2022c1bd8515097a052a05ac0590392022a053c51311b241e4235847309660f84260858b08360fb2045c08b010e018c24e80a715be3c6472940a7814e022c0328063093a02d40638b3315b60c8c1c88bdb1c762d42063c0b5014e022c032849d1f863a8c42b906d156902d6045806500c612745548aeb1ac22c3c3049560814f022c043806500c6127454c89591529022e02c81b702de0162043c087021e019402c872b17c1019602c837500ca2254043406580ca01649c488bb0125019603280630daa022c71d824d069a029c1378d331c5a112c2898f54814f01940458e3b0daa01641a6824d093a0dd40318ff1014e1a8c34e819b1c5634cc716844b088601ec7a08f550a9649e408440a786ea0d9c1d9836d1aee0c140c391c88117019471d805900360194ad980a7054656c465c871b1aa20c1c36a849d00c63fc41a68d0f2aa608bc098886102123f9c3ec92eb0c6e022ca9d8a68814f0194ad9953d2b62354402c837506ce0dac12686a1030e18ac31782af0ada199c334834901ce09d2032c0590062052400f405980ca016405a8239117603bc30d91f5080e029c7e188570f4a033a053c0651176016430d8407016a018c07781e7014d0196063810f00ca018c24e8af7142a2c3c7e1885f10c220843ec8da4818f144c24e80c710ae1e9405a823900b203a497b80ef01be08d2074c49d00ca0164589810110aa40c4074410180c612747e18b0e81df1274077810115522b7c0878064820303bc03180b526d20164082810104a62abc5718c5503ce2b1a082c4c900b1040603186d515760fbc087817881df018c05a936900b21b5408280ef09920402077c0ef003e041403180590276281c6c38aaa81df0414031916f00b206bc097813b140e079c30d80ef158618e4879413b9f863a8c43089ff0fb2079c88e8aa2825f016408281af00c602d49b486d502030fbc0804105816a48f402c8063093a2b6c55480651d46037c55a41018002079c1a640c180c62a945598ea3159901661fe91f5016a016463888bb03825644231859100c63bac12986d50da649cc30d8105081606740c88533037a06c406040cfa896446409d4059819e1b541a68591016a49cc30d91f51dd60bbc02c875e819f22ec30d8d71068a56144a6800480c7033c0318ced0169018e0318bbe819f018c080824d0202127403180870daa072c04880b51c2219240978615051627bc48f91e90d360a5c0c08d3d019e022a031c65f05ce1924080849d00c629b42cb862b051607d4289895520fe2cda0fac49d12aa2c4a031c597021e021c368865b19fa018c3f492e90bf210a44b783e88203165ca16860d1c220404070914c82df) (ReplayFast.packedGroup 6 0x2cc1a240dd8d92426a06ac50f0d09023e0478b66819f010c04cc0990c72033c0188dc8819f0304067940f000605540a580d5070e03242ac88708133000c0aa80cf000203043778f650131035636180c0819f132406793b30192000c1238154819f000c0a580c1035e05544e180d5010d032606780c902aa010c06086330002132406e820504c2052a06ec0cf0092010c0608155010e06bc4e1859124e604ec200863701164e24070814b00ba0e1c06e92a1003d03768f388790ff6143c9a040cf8006032631b808a813321e49ff814880d305bc102810e8073112407480cf088e0394376814701d203fc4e48043007201a404c9181117a03242e48e7b09ee3e72064d00709ee3a6a04cc0c90b92057475384f7204501a607280e90862026407f89c90dda051c01c8669008601a445a814d117a328413c8f9a80d33ff48098ea10582041a01cc127087a03a421889c90dda054c373837f028e19a4250809900d2010c2c980dd025200e430385c914da047c064d02509fe13cc73f40398836107402d869b09d205740ab8fd91d4a3ed472f8e1305c6078412c80f1007203241f0415786fe13dc74e8e1d1d4e364c26a811f176e0582094c69b09d21adc31c812902ae32748098e051cb23a8426a84f5257a4b140b0415786fe181c536811f029b25c413c8cc91f5104a68058fa304f23f3208fc69d0d3612848f98567190607cc37f836f0c4a151206ec0e50dda054c21e86e70d3613a434c8099086201a40938043049a05640a381c5023e0eb406e860714da3a3c2c740dd875a0374090ce9b1ffa13dc80340dd94da298495d823f01b9047e03c817f1ff103fe223809900d21b9c34c81ac81d342f40af86e8819f0264034843d024e12bc0218447215e518434d815309d227e4067863301d2032c5b5850f074503a637786f90f5a048428788a081bb143c7b440cf824e010c5a88b0f16fa0e2c0744099888e0d2a034c44900123d1c0af834a8013111c22480e50dce002403486990d3a010c15881dc80d31a7491a40098892111c3768153087a1b9c34d84e9217a10c402183ad024e051c00480dd0b1d0026218843d0892111c373800907fe010c23285668013112422386ed028e05643738069087a1a6c0a984e90d6e42f421884b500860eb409384af01fe19bc08f883d01ba1bfc1bd858f0aa233dc0f980991b7218940048239019e428c51d8a0b148e292c50d84bb0445033e43c887f0f4a2084067857b0a1e280208fc449088e1bb40a3806902a610f4373869b09d242f421884b500860eb4093917f25824a14110955f036a007c2b3858f2576298c536850f0c0e0b8207fc449088e1bb40a3806901ca054c218843d062219a4373869b09d21a7485e8043075a049c06e858f0ace460425291f124ae00ba06ed2bb14c629b4287860703724032007d065001d01166b08a1514d20814042863706120594161404381ba010c022860307ba186c30f81cb049a0174000821d069a161c616906281d32c3c54a8b5103662b6a021d3bf0085037644880428157285412f8a42808b010c686889101560ea405480bb015e160433484910e3a1a7408f836f20de0112055c0ab2a661a6493f40ab8b020f4c07589d4812b181c0a64043a9fe010a023c32306420362021c25307ba0174000940f0c66010c10e8003048605240a581550de64d5a021c0010c660f7402e8d7d000218cc1ee805d0b0e010c0a5860714ed010e000921f22320362018c0311122000caa082c1008608bc8c98046808700c444880031aee0a841b981bb05b20ecc35083610c5e117426486008063010c29e8001112218cc021853d00020dfc00180310dde02ac12180c08063000c1508e1100ba010c29e837f01ba00c404a40dd80024ecc303861100fd02561508e1100ba010c29e80010b0e0dcc169831106fe000c1d981f927660c7c04a80e91fa24d14060404391220a841bf84c9000608e405580010c66010a055c6ef0d0e07dc06081010f4e00c405040439c22017400085870472010c109915a8087384402e80010b0e08e49d9800301ba02ac02181d281bb161c107915a8157384402e86c10b0e08e40f890630df237b4818863923ce222c00f86a100620efc68c409da8c6030204ac01f03ea12fc7e8894a80ff074ca1c8076809b0dcc10440498c660002004c2d51be245fa001c04d095e0b9c02e80ab00920a6c0e38197000600247248eef00fe0a840f380010c0e025412a8243080a25da04ac1cf0b0e083c3198d26809b0c5c0018eef03ce0004173805d0ce219d431c86030c660134107814d029101360f380010156012414d81c7017a0c5c001809d06ee01ec0048e490ce219d430186250d02086400f81b503463bbc12a82431d72109c09440038156012414d81c72312002472480ab00920a6c0e380bd06ee01ec97b91e3012a000c91696090892070c222816280070124312863901560a6c0e380bd25ee0ddc15d82e700ba065c001826f0e9e002404a91e30d020dfc72481e700021aac18b804d0a32057c0ab80dd0a8e12e4319839b022e088c6f680c081bb0ddc2a7807a809b45fc68540098156012414d81c7032e0c5c16680ff009a002406e4197817a4bdc692864b12fa065a004c0090139071e97b89e881bb01241738239054201740f38001038e1e1c00f80dd039e18cc30389dc81bb)))) (q (q (ReplayFast.packedGroup 6 0x640e793b3019e001442687fd01e2024c4d640f1800a033c97280430032073c0678005020e044c1c381c905e9038623b816f0b35032692380628123097c3844005800a072c31b8043025e0324048822b277a02d2048c1090b22006c0db88cb287a037c0878e110b5208e4261805c800b010c0018019000a0384054809081c303c4024823901fa0384021861b23ae03242008323066a1eac3d288010fa2046488e80e68233044c0d640fd81c2066400181d3019206f410040e18006001407080a9014d038607080f18fce0122070c043047203c40468633000203242c880e1213e11ec02e40f1800a02a607881e2800b000c00c80050c66000430d91d70802010c0778555018e083461390ac800b010c00280e70c660004064861b01fa475c91b81c9011a100411c80271f96360414582cd021a4fe49e24005800a00640d886330002032430d80e1246e017411c90a123cd00160648049061a072430d80a906fe0e1c002819b014e009c5e487e724c646c408d82cd0c9a193c2df40a9897a1bdc30d821701c20172048c091003203bc0bc80c7040a02a2069cd75026102a607680c880bf044c02f4089832a059201dc16d08b20592005d0e321f64b94446803b064613443798199208a0464000800b02e6034c149923280633f4425f9040803300c4264817f06e60a8412d8dc906d6193400c808903420572044cdc90c9a34bc32388fd0112492a00cc64d05420dcc16982d9063201ec0a690ed00323a52044c2a11ff60cc41b9836b04b602a40448ccb02ae24fa0b0c12f0882039a083c1a301cd041619086c51819030e37881cf01d2064a052d019019635840618d48813b12e402c855300a5024e0488113018d009e01386330002164445d801b01e2186ca1e927f24e603945bd91b12b220b340be8bc8804f03c4378854d2766219c00d8043020e12f4013810102aa05e4191888d014a1c9411c81970d82024a013c0f10de215349d981050086041c116801b004e027410681ec813b1bc41c38351013a08e43f38196804f1bc437c87d90dfe009c1dd80ef01820c2417a8108820f15349d98105003603c406381d301ce0e1c0134093a85a0172013c871004e1bc4433903110e219fc04941058aa603c2049c0530e1a18e4783401b82fe010c00d809300c502ce37886af0df254e40bd40a58de221a440a80a4816303049e18ee8815f18d406082450139018e00080af0162091431a8043045e3f4400f8063097e154c0598231074502ce37886350d560c8402984591c96254c02e40b1845e02c203ec07d02c902c600080af2786083c09d900f0ffe1fec4168043018251443018dd4815f02bc31c817f020a010c058822f00c6042400f855501261924000805d080a1b043838f7310f102be0bf8105015e02c60bf8093039502be00f822f00c612f4356817f00860424058845924c60004057808a8163155402940af82fe16840e5801f0de2101410e8138814b161433e839680c7010c0bf812f003e1bc400d809300c6000423b805c80c7010c073817f025e007c378801b0126392c00089cf08b2155431a813b048a1be4a9c8052803f047c00f401ba386006a00fc04301e2018c03e80a5015e02c405989b5003d018e0788043020e018c0b0801f02ca12b491d410786ea0a8c1b6836b0d42432a031c0f1020e0dd40b482110522257449f802f06da018c7688680820f041c0ab816482ff010c0d98375035e05b49c480010c6600c40bf86ef1b92033c31c8e2703e105fe0bf81b3823e0dd40d7c03105420daa0bfd38900020dd437882a10c6600c491a8dc906d60c7c326864f02fe08a404e401f823e03c400f41ad8976136a0d1c0c1022602320d0ccc31d29063e2fb805c808b180c02280110d9e1082039c0e903d100ae7258e11267200ac7a840458802004402284390822102425b8001087a010c25780731e02065c0c781cb049a06843778bb1011a021408441a18d56213c09c87f30116089c043418f8006063a0cbc0010486026410e418f916a180c1a6818f005e09446a390f119e246ea0c7c34d008600a40c78197273e534a0cbc8b50c060a749b9418f8c0607041d68ec5044a087a039c43d00e60d341054073800608bc1bc958110890116afe8011802201742078607000100463018401008a137c21c801100e615640c78d751af2181c1c48a06831f0d2c2ac86ef0d5612bc3038ac30c66063c2a68eef2a5a29f20c7cac3145e24cc85481a129b901ce00880450802010c31980730c0e2b8a039d21f0d561ea43d6882d0df21a0c12185b08023180c21c92210d6e1a741a584b5087a049c02284af080235e40088f0100862d545be8adf148e097c1908205058e303454c837f14da03440dd8f4d09c60202008c6ef008615640088ac116a228b4357832104be25ac24a806114f500462ac838b1aea4b842308a0504fe0042022c2a7031e180c093851b1af21b9c34e86b7008a181c57b40458086181c5898a150ab20814022826100e62baa0c7c4af0c06010c0938b17161e1bbc355855908720d2c3198af91af24f7450b418d80b203a42734187827604c4189812e82df1164725805c803f150c00f41658a8a007a0b0c463003d05760c6801e82af119400f414d8a6a007a094c18f003d047e0c3801e820f132c00f40f18a96007a074c549003d0086355802081cb) (q (ReplayFast.packedGroup 6 0x424c69888690eea028401d8069034900ee0238043000218cc005808d00061aac01581090032073c43487750fea03bc0028867212634c40748059080200ec05083f5033e0d4484e80c08077485401d84808057010c00580030142023400282a9010a00ac378807f118e350c5d68bb5029e0632015c2a90056010c00580030142023400086330302011c355886907ea1dd43fa80892912089c25880728017016c0318043009e03bc0238383070a00043558633000a060428c812317c2063404e80c10016335c22d84b306b5016e0318043009e03bc0238383070a00043558633000a0604103851902462f840c6809d0182002c22d835a809f010c03181cf008e000435580ef0c66219c84986f90f8600142a68191030214640918be1031a027401380c102b6154c70c845b04361c441fa91ad015e05c48cb40478006010c0808047003205e400086ef25de0552023c0010006010c08086ef021e011c0318179039a1eb44568154808f000c00080430202000c053810f0c661bbc35582330c72011c2578155048a323418381a90ce5011e00180a7021e055400186330ab21aac37790a903fe067410182330d8621c4178808510d21fd423f849301461f241d587ef12d6100c9c984bf0492013c19083948043011c0108eef000900860008043008e018c0e7805b012600840778005048a18d42a684190d5654b411989dd0d361a7c31c85c50c06063a010c09300b6000412291192102011c0028021012f01645f040938006011c0318043039e000408780df049e042202dc04300b60264045405b8086011c031800302aa000431a86ab048d013e12286350dde1aac427884d009e4b140bd90410f3a420422c86390b0a0ce4318819f1901011e0238003008600640e780010d56026402d80a7020205e43198323000a42741248069821a03a402c948480b7011c021809900b62f04000405b808e010c04c8019000203bc319814501b1011e0e58001008e016c045805f0486022a02fc6ef0d56000c4339093109a001409c805f297211a40348cd680b7011c377807703960004355800500b6213c42688670f3a42048498087048a017c19a809329721584193832508e202cc4368e5a812709140a0405b808e1bbc03b81cb00021aac002808501261004201884f0df2219c41687f30eee424c04b847f0912016c0d5810d297207ba04bc0010d56011c37781cb000a024c411881d0df21ddc427882d080610040428077091e11a402d81ab021a414c0f7405b80b61aac0eb9371047e107c2b88c8d04061f948934093808e1bbc00086ab01c101ce355896b0ae232348ad80d70b121e3a023c0770396000c0218001000a0404046810900560214044804700ba161c75e915b0b62433422c86f1105e0ee4074805900e50226021808d02120214015800302020004355840101423adc03fc0050de203a402c80971a86139203bc1cb0006010c00086ab000a00c4080808d02120214015807708020284a1c83bd0de21f440f7876f021a4f82015c043021200ac00040778086000c0808001008e0cb402e40738eea47040b24047810a392c7088459051619e415640318dde072c00086ab030a219a015c2450181000e0218002804f1464263889d024a35b2001c0050062185400183711c9600ac013807a8007000ca07807700e6073c03f804729ad01fe060814b0bea0522001c031000a000caea4077800a000c01895d5039501ce002800300620424afe800300021bbc04581cd0f5a487c05a405f81d20164a8a403f81d20222018c0310c3600c48eb840f000900ce02c80728063000402e86070062000c0e54031800a000c10e804300ba00042c380c320c5009e55080e8803702ec85f40058066009c0f5803f0066006c01380470086073c9d98003000a2134840833504720874a1e8585006100fe0a480330036052c013804301824ecc0028cd503d500ce01980270006010c002803f02760584098403f935a143c401803f0f5a1bbc34380c1297a0422019c0270006010c1158107022e1bbc9d980270006001443488230066061c4008879278621947bc88a1000218e4257917a804f010c064805f00ee009c04980430132022c06093b3000a1bbc41187d12b92052a03bd3b3000a021c10280b080bf032403b807f00be4ecc00286f310ce440c5c687d10646010c44680c701ce03e409740c7800a4ecc37988691002143c807407781924ecc021800500ee009c04981cf01e2031a03bc0c900be010c0028077025a02341258ce480ef039c069807680ff03249d9800500fe033c0218019039e03c64118879023203ba067c0050192010c00c81cf019e0dec0e082f4819f01fc07880c880ff010c00c81cf01924ecc00280e7018e06c4067807e8193010c08086ef03a6017c00284bb0ef5017e02f80c903a5017e021805f004e024c06480c701ce04ec1918387019e2f6c09740cf8086039c1c38005190d0326200840524ea0002049c3750191017e9d98043000a024c07e80cf0236017c09f823d212904fe3778687011a143c22f405fa766010c00281070dde208c43c805e8237010c084822b00d242aa02fc05f011a0466a4b809a819f010c0608087019e022a07ec093276604bc03b80050086039c067c6ef10461f442d64093a766010c0028019019e073c04980e7018e04fc03b40938086) (ReplayFast.packedGroup 6 0x5e31c830106e619c433782d300720a6401180a11a41003618388e506b631ec3388763235a00e48c58a71002e09ac6908d1b06c60032031c0050112097c19086af0d82170438186ef011601b492b826b003a018c0588d730f621e943dd944b04820334735823b05160a4c31587910b0a03dc424401d9b92222c1b982a101b202d434f86a10d322a0400e40cd80da0c84381944b047208ec06c808500c639ac05888830abe39ec07080e718f63c140668d2081b34d3c6e4888b054202ec3508bc481130014044409986420e2c36083430f621e9490f405781b2001c273869b0131008e011805681db04f402b40e7828e015a070c14300ad037e0a9805681b7057c02b40d9829e015a006c00d04fa0e3a067c50f019d035e022845280af013402b40d38c6a077a067d245201d032610280ec80cf001c273402980ce1ce419b4025804e455403e40178052009400b8083054a18aa01fc0070846466c26384e4805700fc015400181fe0002063c03f03c9018601f8060818700fc0b540c1807e04aa05fcd79000102f601f8434808301040004023807e008a05dc03f2a7902e601f81dc816b00fc6bb40b3807e4a62058c03f14d902be01f8a62815b00fcad840a7a7f60002052d0af0001028e9108000814300fc9a8409da632000204cd0890001025e01f890a812b1b9c00040938d9e0002046c03f03a5022e01f8990811300fc4c54087807e28b2042c03f0759020601f8ac280ff00fc560407d807e2b1a03bc03f16a101ce01f8aa280df00fc57b406d807e29ea035c03f16a901a601f8b5880cb00fc5584063807e2c7201bc0370001017684680008093011c51b4027807e4574aa74021812e0084002805301d20164001802700ba018c0329257000203a402c84e5031a043485e805b1392187c01f83ad080211546948045141e29b453185eb0091019600080e9051d00ee05e80ad017e127c01d4063831a047407480591c7e017e00080e900b2000c013805f0d3a488202fc001053e020c05c86cf26de08dc16791a080bb00040c6815328d5016e00080e900b2139420490bd07ee278c01940218002049c01f800101d2016402984e508120634065824d00b6187c85e805d2b6656c4429856f0042356202ec001217a187c02c8d09082a075478b405b82a6015ea35800080a7146c000404f82da44f408f404d8a3a0002013c0271a050126000803f0092010c0938ac715be081428d8007217a2abc0f28ae30d96097c0688abb22aa4d1a024c001007e145c00392210d36139420084e71c7e012485e8921158218cc01f8ac30d562a8c48586ef012a05d423b86391562294c08e87c680930124000892115521aac3198205046618e430f83c68093000428b8d1d0aa215540ed818d02da04340df4047809200fc00081d31aea08141308ae70dde049c30f8aff27f6011c34e8f6314c901260218001007e074c1028b0515a20c841638a8b024e023c90f82430f4a1e9c3e8837f25760f0491a82a1060e0132023d47729e500fea8e8000807300e4000403d86460c84578403b93aa00ca018c11f0ba1003e136826b017600a409b40098ab22c5a003c00101d2002c98c89450dce1b3c34e869b0dda153437f834b024e00ec004803902b2452c33a800f04ba0ecc1d68007171200ac53140098002002c373869b0076002427186ff024e36d468b86ed0d9e3c740749319128a1a742a6834b00623c0425a84b7008a0cac212883d062219a4040803d001e058c9b68a812516059c032403d80024c644a2834b0286119c0b5403b8002002c093824d01d215341a59319014a251401d8031004200041a5800b007600c437386cf0d3203a455086290002049c1268f1d0cd23422018c00100161b9c36780308077000401c806b22964c2a018c66d08aa12ac6ac402b8c0e29b2010c453008a3da47b584f31ec1006685e8000801f00040048d17001e3c0486b861f0ce9003e000861f0012102407280010dce1a7437f82db1a2e441c73180e90086251409390bd0012138c1a588fd26be00bc09a810b0312058c0368039000e2e24030860714c5002627284e91e82345c0078001000a1e0c07486ff0696002441e86690cd61b9c34c8453154218a2007c00109d2002c376815308ad002e30f8000800b049c000c00123ea0012001c07900f9000600580190ac212fc3618003005600c40318049008e1bbc010804300021aac37c8867282e3dc4029817b0f5a20141c5838d01b6052c11a833b0a1603cc0074031801600ac00080490062022c10e805e8063006400086ab0092002c2b08047097e05ec3778867100a1b0c010850b01ea424ca4c8031071a0e2c37c879f001e2404043400f80ae1aac37c87ad048a512409c8335007a0f8c192800f026500c603b802b8086026400086ab0092002c377884f105a219c8499031003215849bb94990c7211648b3809f00b9006602480010062002c01580190d561bbc4339031000a016407485191e7a0634272811d007e253c92b86391ef100c60028eef0057001402c8be10016011c018838b016a002c00086ab0dde1be43bb800500b203a4a968005008e021c037806927c1002e021800b011a000431980050d5600ac0848019039e03bc43390931a6203a402c803b0a32139201dc0050086000c0158109003203bc005808d00021aac31981cf10ce))) (q (ReplayFast.packedGroup 6 0x10c52340018002584a011c01b002e005435780250d820004011800301522bfc2aa8707258a21e440791ed08d611bc067402580060054047850f00060054047801b002e1abc02180a913b62c4c37882bd064204540888029004a154c0f640298d9212f437884d7108e1fe43fd858b0b1a424c3d7881d063a38d43b289b90aa602da012c47308de530a010c01b002a001402180211626000c44280468043006c00180c9008d005e0018017002a006c0028049004227dc002806d0086032454c4021802a005c002804300361abc11e8025005200845894029861208f40028043296a46a43d48a470f3a3a62012c003002e006c00a8005009201bc4428086804301c450a40178042005400d800500862a6403580cb1626512c12f82850f46180c84987af014e037434e837f002e02c2010c005004a006c01080010d8200543578d6114d24fac1848aeb02060dd41bf8029066a0c7c1b38031051640ea014c6ef210232ea013c00500dd0096002801500de008601080010dde005400d832104be584c002806d296a1eb403a40218006000400d808d0042008e190838b0121008600a8003000a2bfa00ac6330036090c3038014803b18cc962401b803a006c002804115b50076001801d00360014565800b00862b7c3618001143e15647bc80d5095e21ec2008809009a2e4c20c844c803b000c00d80050a1e2b2a00dc0410b42008c012801100421bbc00e801b0306296a00ec0210dde11dc527801d292d009601180410086031a011c00300160104021804d1e3a008c5688aaf15c6097c28786071f69008e05286b70d321a7400580411e3a010c2d08021002249fc05c8027010a4b7c1838675007234a2010c04300fa0014010804101010086001807f011a00043038073117220d44148c34803b21f445c401b95560e2c040400d8006011c51d400780060f949de400380162a14012800300a6037c0334003804a002c029800709ca10240018455262219b2001c00b0046014c003802509ce025407684e500060cac04e89450d32003400d84b7003a07ec317835d00f500760068053000e034400580950d3a02748fa801d049a3c74684401b80a6001c0128e3f09ca102427380fb00f200bc005809500060cac34c800d054a18ba001c0250016003407480030036076c019812902ba278c0298453082211540418d4e8037006c01d800b00a64c3200dc02501d2000c005800d00420dcc014816513c6010c00d826700a6114c71f8409031618940604029801a0574021856e80430034005804319061a74010402580161a6c010c0530129007605d80ad125e0dba006c043004600344a2801d23ea02c402e80af0d5618cc0108001046500760068053010a25140c680ed00520034029894500390036029800700ba47d4042800d00b20634272810d080200b405880af004a00ac2f5400d8de201748fa8085005a02c405784bf0d8e18cc012802b0486027c11188ef104e00f4818800d26ed00b60298007171200b421d84ed01da00a2016cb89000e0254016869b008a1392016c265200d00a60058053000e025434d84e5084a0114090402380a6015a00ec18d0032002c06f930c802f013c2e840138486004ca88401180820034000801115b601dc2ac83888023003431986ab0d8a000437780170716219c5de887100220fd200bc6ab00021bbc0409061243d004e1c58001243e090c1c487a301c646a4008c4990f5e07641728050801b0004006800f80822c3a006c00100822aac1218633013605045808401002d0006005800d0b8218e400785c70b8a013400980050b82181c072866d1e3a00040088fa70a1e2bfa007c00d0c7618f42e087030c72003c009c9e329f60292007c0a50d3601342e08639001e001c27380ed002600747b48f6109ee39da00ec005049a054403d4013809a001c052869b09ce037c00b8409000a3abc05f8783023a3cf407682391ac20344882805f056a2514061400f814a1a640268639000a1704011801d001e3584336800108a6069c01a8013082e0fc4314401380aa19b425a866f0026012c47e817703a20314014401d809a0014661943f0039008e026826b005a1d0400ecde301b60004226401780a6028c00395428023014c01f80d6801f3cdc2e78f60801b003c00685c10e0618e404b800500fe1aac0058559017a3c7430381751f72019400d801d0181003e00782a90716002c2e086391e3a030433782f305ee18b44f18294801f0e2c0068639001619bc336830701d60eec3e987b3001e001452c85c11e3a02cc62d400f8cde0c1c2e0870324ae0c44135800f07161c0c12f86072aba3e8418f80b90109003e002891d003a477455a400d8016097c0068099001a161c19086af0d8217043778639001e00444948849104e1ec441a83470ba613dc61a808d00a63c5c7da4011897e12ec0468053031a016c0768011202613c4750401189fa13bc752400f86421b0400783430e623d4a007c5c5001a161c19086af0d82170437786390e0a003c0468053000e028c34d84e5002219b2007c4bb1092201c2878502801b18e400682a9001619bc06095bd0d320292006c3210c7618f42e087030c72097c031838b0712557427081050f621ecc08681fd03b21e943dd87d328960eec11c823b060e0c2c13e8005001a005c04286710cde00e4011800f1a41) (q (ReplayFast.packedGroup 3 0x6c0028001000601040104003800618cc00b400380861bbc3788003003e003200bc001008600940208016804b07c4818800500223de2011c043002e008c54e840501a5008e00b80a90de2154c31981ec8007000c758402180062d8a00bc00316d5003e000800e802b000c00a8043011a101400580410006023400080690a1e49f200ac001008201da000c0030002023428780170042000400a800500de097c2e0804d06f6010c054806b05f225142aa8fb280430014001802104be1b2400d8001011a005c00a808702260d4c02180a50d3a0182010c001002a009a000c0050042006c00a85c1004602ac50a83210002) (ReplayFast.packedGroup 2 0x78003000a010c000800900822df2001c04300020024001804d00322c5a001c00b006e010c000800900061ab400d8023000d00260008005002a001400d800b001a1c0c00186ad0026004405380930d6e002400e400f8a1e000a006c00d000a003a006c005002a15641c4801a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37998 : (runProg 6 (evenMask 217) (s37998,get4 s37998 0) p37998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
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
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 18] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h43 h48 h64 h76 h84 h90 h91 h100 h102 h107 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u38 Z2362 38) 48) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7787,(R u1 Z4 1)⟩,⟨(R u48 Z768 48),(R Z4942 u90 90),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1712,Z6258,Z1712,Z1712⟩,⟨Z2665,Z7016,Z2665,Z2665⟩⟩,⟨⟨(R u38 Z263 38),Z3886,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u20 Z986 20),Z5246,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z6566 u28 28),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z2941 57),Z7224,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4256 u90 90) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R Z5468 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2209 43),Z6781,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7412,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z629,Z4430,Z629,Z629⟩,⟨Z1554,Z5868,Z1554,Z1554⟩,⟨(R (R u48 Z2479 48) u64 64),Z6898,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3500,Z7583,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,Z7846,(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4971,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1797 100),Z6342,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2757 117),Z7056,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4064 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1058 117),(R (R Z5313 u90 90) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2013 71),Z6654,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z7276,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4295 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),Z5519,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,Z6809,Z2308,Z2308⟩,⟨Z3319,Z7481,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4467,Z663,Z663⟩,⟨Z1583,Z6018,Z1583,Z1583⟩,⟨Z2560,(R Z6922 u28 28),Z2560,Z2560⟩,⟨Z3550,Z7603,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z878 20),Z5035,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u100 Z1859 100),Z6406,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7096,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),Z4116,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1101 u30 30),(R Z5346 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6717,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z3029 57),(R Z7310 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4339 u91 91),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1362 u28 28),Z5611,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u125 125),(R Z6839 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3375,Z7510,Z3375,Z3375⟩⟩,⟨⟨Z695,Z4631,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6094,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6947,Z2613,Z2613⟩,⟨Z3595,(R Z7688 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,(R Z5208 u91 91),Z932,Z932⟩,⟨(R u117 Z1909 117),Z6506,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2868,Z7173,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z365 71),Z4223,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5410 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6752,Z2177,Z2177⟩,⟨Z3106,(R Z7353 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z593 76),Z4384,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1485,Z5767,Z1485,Z1485⟩,⟨(R u43 Z2413 43),Z6882,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3441,Z7550,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4692,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z6183,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z6981,Z2646,Z2646⟩,⟨Z3642,(R Z7738 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7794,(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R Z4950 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1740 100),Z6274,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u20 Z2675 20),Z7023,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z285,Z3919,Z285,Z285⟩,⟨(R (R u20 Z996 20) u28 28),Z5275,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1984 7),Z6586,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z7244,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4263 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1193 20),(R Z5483 u91 91),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2214 43),Z6793,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3233 u64 64),Z7418,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z637,Z4439,Z637,Z637⟩,⟨Z1558,Z5963,Z1558,Z1558⟩,⟨(R u57 Z2516 57),Z6905,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3512,(R Z7588 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4981,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1847 100),Z6358,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7063,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R (R Z5321 u90 90) u91 91),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7293,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4310 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1248 57),Z5550,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u46 46),Z6815,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4567,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1595,Z6038,Z1595,Z1595⟩,⟨Z2579,Z6927,Z2579,Z2579⟩,⟨Z3568,Z7615,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5049,Z909,Z909⟩,⟨(R u100 Z1863 100),Z6418,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7105,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4191 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5374 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6727,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z7320,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4348 u91 91),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1366 u28 28),Z5626,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),Z6851,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,Z7520,Z3384,Z3384⟩⟩,⟨⟨Z701,Z4646,Z701,Z701⟩,⟨Z1637,Z6119,Z1637,Z1637⟩,⟨Z2623,Z6960,Z2623,Z2623⟩,⟨Z3610,Z7701,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3874,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z966 u84 84),(R Z5216 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1925 38),Z6526,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u120 Z2914 120),Z7185,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4231,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R Z5423 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,Z6759,Z2186,Z2186⟩,⟨(R Z3119 u128 128),Z7366,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z597 76),Z4399,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1496 u125 125),Z5781,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6886,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3447,Z7562,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),Z4706,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z6202,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z6992 u28 28),Z2651,Z2651⟩,⟨Z3649,(R Z7745 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7827,(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R Z4956 u91 91),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u100 Z1753 100),Z6306,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2695 100),Z7031,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R Z295 u102 102),Z4054,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1044,Z5290,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z7253 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z450,(R Z4276 u90 90),Z450,Z450⟩,⟨(R u120 Z1212 120),(R Z5497 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2245 43),Z6797,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3255,Z7442,Z3255,Z3255⟩⟩,⟨⟨Z646,Z4448,Z646,Z646⟩,⟨Z1566,Z5978,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6914,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3521,(R Z7592 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3783,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),Z4989,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1851 100),Z6370,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7072 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4098,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1083,(R Z5327 u90 90),Z1083,Z1083⟩,⟨(R u48 (R u38 Z2032 38) 48),Z6694,(R u48 (R u38 Z2032 38) 48),(R u48 (R u38 Z2032 38) 48)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7298,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u43 Z512 43),(R Z4315 u91 91),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u121 Z1280 121),Z5565,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2325,Z6820,Z2325,Z2325⟩,⟨Z3339,Z7496,Z3339,Z3339⟩⟩,⟨⟨Z684,Z4583,Z684,Z684⟩,⟨Z1603,Z6047,Z1603,Z1603⟩,⟨Z2585,Z6931,Z2585,Z2585⟩,⟨Z3574,Z7625,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5194 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1867 100),Z6435,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u120 Z2856 120),(R Z7132 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4196 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z5381 u90 90),Z1114,Z1114⟩,⟨Z2136,Z6733,Z2136,Z2136⟩,⟨(R u121 Z3055 121),Z7332,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4363 u91 91),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1459,Z5638,Z1459,Z1459⟩,⟨Z2401,Z6866,Z2401,Z2401⟩,⟨Z3390,(R Z7525 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z705,Z4675,Z705,Z705⟩,⟨Z1644,Z6146,Z1644,Z1644⟩,⟨Z2635,Z6968,Z2635,Z2635⟩,⟨Z3615,Z7715,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z971 20),Z5229,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1931 38),(R Z6546 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z7202,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4236,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5430 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2193 43),Z6764,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7393,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,Z4404,Z615,Z615⟩,⟨(R u126 Z1530 126),Z5826,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2453 u107 107),Z6890,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3454,Z7569,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z745 71),Z4731,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z6218,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R Z6997 u28 28),Z2657,Z2657⟩,⟨Z3672,(R Z7754 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,Z7837,(R u65 Z23 65)⟩,⟨(R Z808 u112 112),(R Z4964 u91 91),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,⟨(R u120 Z2703 120),Z7037,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4059 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5302,Z1051,Z1051⟩,⟨(R u7 Z1997 7),Z6638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7262,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4290 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 Z1224 120),(R Z5508 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6804,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7458,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z652,Z4462,Z652,Z652⟩,⟨Z1578,Z5994,Z1578,Z1578⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3528,(R Z7596 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5019,Z864,Z864⟩,⟨(R u100 Z1855 100),Z6386,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2825,Z7078,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1095,(R Z5338 u90 90),Z1095,Z1095⟩,⟨Z2083,Z6710,Z2083,Z2083⟩,⟨(R u57 Z3019 57),Z7303,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4330 u91 91),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1312 u28 28),Z5579,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2334,Z6834,Z2334,Z2334⟩,⟨Z3353,Z7500,Z3353,Z3353⟩⟩,⟨⟨Z690,Z4626,Z690,Z690⟩,⟨Z1614,Z6070,Z1614,Z1614⟩,⟨(R Z2607 u118 118),Z6937,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3589,Z7630,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z921 20),(R Z5202 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1871,Z6443,Z1871,Z1871⟩,⟨(R u120 Z2860 120),Z7156,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4214,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),(R Z5396 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2159 u46 46),Z6743,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7340,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z589 76),Z4370,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1471 u30 30),Z5646,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R u43 Z2407 43) 48),Z6876,(R u48 (R u43 Z2407 43) 48),(R u48 (R u43 Z2407 43) 48)⟩,⟨Z3422,(R Z7529 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),Z4688,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u128 128),Z6162,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2642,Z6975,Z2642,Z2642⟩,⟨Z3619,Z7728,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z977 20),Z5237,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u38 Z1943 38),(R Z6558 u28 28),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u57 Z2937 57),(R Z7217 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4251,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5438 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2200 43),Z6768,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7401 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z623,Z4418,Z623,Z623⟩,⟨(R u126 Z1542 126),Z5837,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 Z2472 48),Z6894,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3469,Z7576,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),Z4932,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z6243,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z7003,Z2661,Z2661⟩,⟨Z3707,Z7778,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z7788,(R u1 Z5 1)⟩,⟨(R u48 Z773 48),(R Z4944 u90 90),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u38 Z1718 38),Z6262,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2666,Z7019,Z2666,Z2666⟩⟩,⟨⟨(R u38 Z266 38),Z3899,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u20 Z989 20),Z5269,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R u38 Z1950 38) u46 46),Z6570,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u57 Z2942 57),Z7225,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4258 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5471 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2210 43),Z6782,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3211,(R Z7413 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z631,Z4431,Z631,Z631⟩,⟨Z1555,Z5899,Z1555,Z1555⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6899,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,Z7849,(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4973,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),Z6350,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2758 117),(R Z7058 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4067,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1064 117),(R (R Z5314 u90 90) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),Z6666,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7287,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4306 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5543,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6811,Z2310,Z2310⟩,⟨Z3321,Z7484,Z3321,Z3321⟩⟩,⟨⟨(R Z674 u46 46),Z4558,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1588,Z6022,Z1588,Z1588⟩,⟨Z2567,Z6923,Z2567,Z2567⟩,⟨Z3563,Z7605,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z879 20),Z5042,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u100 Z1860 100),(R Z6409 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7097 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,⟨(R Z1102 u30 30),(R Z5347 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6718,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7311,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4340 u91 91),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1363 u28 28),Z5612,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),(R Z6841 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3376,(R Z7512 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z696,Z4642,Z696,Z696⟩,⟨Z1633,Z6106,Z1633,Z1633⟩,⟨Z2616,(R Z6949 u28 28),Z2616,Z2616⟩,⟨Z3596,(R Z7693 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5209 u91 91),Z935,Z935⟩,⟨(R u117 Z1911 117),Z6514,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,Z7174,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z366 71),Z4224,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5411 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z6753,Z2180,Z2180⟩,⟨Z3107,(R Z7358 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z594 76),Z4390,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1487,Z5774,Z1487,Z1487⟩,⟨Z2441,Z6883,Z2441,Z2441⟩,⟨Z3443,Z7558,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4702,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z6190,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z6983,Z2647,Z2647⟩,⟨Z3644,(R Z7739 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3722,Z7801,(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R Z4951 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1741 100),Z6278,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u20 Z2681 20),Z7024,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,⟨Z1023,Z5276,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6594,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7245,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4264 u90 90),Z436,Z436⟩,⟨(R u20 Z1199 20),(R Z5486 u91 91),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u43 Z2215 43),Z6794,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨(R Z3234 u64 64),Z7419,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z638,Z4445,Z638,Z638⟩,⟨Z1560,Z5970,Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R Z6907 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3515,(R Z7589 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4983,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1848 100),(R Z6362 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7064,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R (R Z5322 u90 90) u91 91),Z1077,Z1077⟩,⟨(R u71 Z2022 71),Z6686,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7294,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z493,(R Z4311 u90 90),Z493,Z493⟩,⟨(R u57 Z1250 57),Z5560,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2320 u46 46),Z6816,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3328,(R Z7491 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4570,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1600 u91 91),Z6042,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2581,Z6928,Z2581,Z2581⟩,⟨Z3569,Z7616,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5050,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1864 100),Z6422,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7106,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4192 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1107,(R Z5376 u90 90),Z1107,Z1107⟩,⟨(R u121 Z2126 121),Z6728,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7322 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4350 u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u76 Z1439 76),Z5627,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2384 126),Z6852,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,(R Z7522 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z702,Z4647,Z702,Z702⟩,⟨Z1638,(R Z6130 u28 28),Z1638,Z1638⟩,⟨Z2625,(R Z6961 u28 28),Z2625,Z2625⟩,⟨Z3611,Z7703,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3875,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5220 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u38 Z1927 38),(R Z6534 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 Z2923 120),Z7195,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4232,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5425 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6760,Z2187,Z2187⟩,⟨(R Z3120 u128 128),Z7367,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z598 76),Z4400,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1497 u125 125),Z5782,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6887,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3449,Z7564,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z739 71),Z4707,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1675 1),Z6206,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2652,(R Z6993 u28 28),Z2652,Z2652⟩,⟨Z3651,(R Z7750 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,Z7828,(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R Z4958 u91 91),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u100 Z1754 100),(R Z6310 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u120 Z2697 120),Z7032,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4055,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1046 u53 53),Z5291,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1993 7),Z6622,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),(R Z7254 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,(R Z4282 u90 90),Z459,Z459⟩,⟨(R u120 Z1217 120),(R Z5498 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 (R u43 Z2248 43) 48),Z6801,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3256,(R Z7446 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z647,Z4450,Z647,Z647⟩,⟨Z1569,Z5979,Z1569,Z1569⟩,⟨(R u121 Z2541 121),Z6915,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7593 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3784,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4990,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1852 100),Z6374,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7073,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4099,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R Z5330 u90 90),Z1088,Z1088⟩,⟨(R u48 (R u38 Z2045 38) 48),Z6695,(R u48 (R u38 Z2045 38) 48),(R u48 (R u38 Z2045 38) 48)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7300,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4316 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5572,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2326,(R Z6829 u28 28),Z2326,Z2326⟩,⟨Z3341,Z7497,Z3341,Z3341⟩⟩,⟨⟨Z686,Z4584,Z686,Z686⟩,⟨(R Z1604 u91 91),(R Z6062 u28 28),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2586,Z6933,Z2586,Z2586⟩,⟨Z3575,Z7627,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R Z915 u90 90),(R Z5195 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1868 100),Z6438,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u120 Z2857 120),(R Z7134 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4199,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),(R Z5391 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2145,Z6734,Z2145,Z2145⟩,⟨(R (R Z3069 u91 91) u107 107),Z7336,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4364 u91 91),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1461,Z5641,Z1461,Z1461⟩,⟨(R u48 (R u43 Z2402 43) 48),Z6867,(R u48 (R u43 Z2402 43) 48),(R u48 (R u43 Z2402 43) 48)⟩,⟨Z3412,(R Z7526 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),Z4676,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1646,Z6150,Z1646,Z1646⟩,⟨Z2637,Z6969,Z2637,Z2637⟩,⟨Z3616,Z7716,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z973 20),Z5230,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1936 38),(R Z6550 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R u120 Z2929 120) u128 128),Z7203,(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4247,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5433 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2194 43),Z6765,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7398,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z618,Z4414,Z618,Z618⟩,⟨(R u126 Z1535 126),Z5827,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u48 Z2459 48),(R Z6891 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3455,Z7572,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z746 71),Z4732,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),Z6222,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z6998 u28 28),Z2658,Z2658⟩,⟨Z3675,(R Z7756 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7838,(R u65 Z24 65)⟩,⟨Z811,(R Z4965 u91 91),Z811,Z811⟩,⟨(R u43 Z1779 43),Z6334,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u120 (R u100 Z2704 100) 120),Z7050,(R u120 (R u100 Z2704 100) 120),(R u120 (R u100 Z2704 100) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4060 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1053 117),Z5305,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2007 71),Z6642,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7263,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4291 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1228 120),Z5511,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2284 76),Z6806,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7459,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z653,Z4463,Z653,Z653⟩,⟨Z1579,Z6002,Z1579,Z1579⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3530,Z7598,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z866 20),Z5020,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u100 Z1856 100),Z6390,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2842,Z7079,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),Z4104,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R Z5339 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6713,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z3020 57),Z7307,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4331 u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5580,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z6835,Z2336,Z2336⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩,⟨⟨Z691,Z4627,Z691,Z691⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6078,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u118 118),Z6939,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3591,Z7631,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z922 20),(R Z5203 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1873 38),(R Z6454 u28 28),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u117 Z2862 117),Z7158,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4215,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),(R Z5403 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2161 u46 46),Z6745,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7341,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z590 76),Z4371,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1472 u30 30),Z5652,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 (R u43 Z2408 43) 48),Z6878,(R u48 (R u43 Z2408 43) 48),(R u48 (R u43 Z2408 43) 48)⟩,⟨Z3425,(R Z7530 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4689,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u128 128),Z6166,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2643,Z6976,Z2643,Z2643⟩,⟨Z3620,Z7730,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z980 20),Z5241,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z6559 u28 28),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u57 Z2938 57),Z7218,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4252,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),(R Z5441 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2202 43),Z6775,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3205 126),Z7405,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,Z4419,Z625,Z625⟩,⟨(R u126 Z1546 126),Z5855,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6895,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z754,Z4935,Z754,Z754⟩,⟨(R u65 Z1703 65),Z6246,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2662,Z7005,Z2662,Z2662⟩,⟨Z3708,Z7779,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7791,(R u1 Z6 1)⟩,⟨(R u48 Z774 48),(R Z4946 u90 90),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u38 Z1729 38),Z6270,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2668,Z7020,Z2668,Z2668⟩⟩,⟨⟨(R u38 Z267 38),(R Z3911 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R u20 Z992 20) u28 28),Z5271,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1977,Z6574,Z1977,Z1977⟩,⟨(R u57 Z2943 57),Z7239,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4259 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R Z5472 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2212 43),Z6790,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3231,Z7414,Z3231,Z3231⟩⟩,⟨⟨Z632,Z4432,Z632,Z632⟩,⟨Z1556,Z5958,Z1556,Z1556⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,⟨Z3503,Z7585,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,Z7852,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4977,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1845 100),Z6351,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2761 117),Z7059,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4070,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1067 117),(R (R Z5317 u90 90) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),Z6674,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7288,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4307 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1244 57),Z5545,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2316 u46 46),Z6813,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3323,Z7486,Z3323,Z3323⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4559,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1589,Z6030,Z1589,Z1589⟩,⟨Z2570,Z6925,Z2570,Z2570⟩,⟨Z3564,Z7609,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,Z5045,Z882,Z882⟩,⟨(R u100 Z1861 100),(R Z6410 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2850 u56 56),Z7100,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4119,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z5350 u90 90),Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6719,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z7315,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4346 u91 91),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1364 u28 28),Z5615,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6844 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3378,Z7513,Z3378,Z3378⟩⟩,⟨⟨Z699,Z4643,Z699,Z699⟩,⟨Z1634,Z6110,Z1634,Z1634⟩,⟨Z2619,Z6950,Z2619,Z2619⟩,⟨Z3606,(R Z7695 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z943,(R Z5212 u91 91),Z943,Z943⟩,⟨(R u117 Z1914 117),Z6518,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2910 120),(R Z7178 u28 28),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z367 71),Z4229,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5417 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R Z6754 u28 28),Z2183,Z2183⟩,⟨Z3117,(R Z7359 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z595 76),Z4391,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1490,Z5777,Z1490,Z1490⟩,⟨Z2443,Z6884,Z2443,Z2443⟩,⟨Z3445,Z7559,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z4703,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),(R Z6194 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2648,Z6988,Z2648,Z2648⟩,⟨Z3645,(R Z7742 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7813,(R u1 Z16 1)⟩,⟨Z787,(R Z4952 u91 91),Z787,Z787⟩,⟨Z1746,Z6286,Z1746,Z1746⟩,⟨(R u120 Z2693 120),Z7025,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z290,Z3966,Z290,Z290⟩,⟨Z1025,Z5286,Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),(R Z7248 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4274 u90 90),Z440,Z440⟩,⟨(R Z1206 u56 56),(R Z5487 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,⟨(R Z3235 u64 64),Z7420,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z641,Z4446,Z641,Z641⟩,⟨Z1563,Z5971,Z1563,Z1563⟩,⟨(R u57 Z2522 57),Z6908,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,(R Z7590 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4985,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1849 100),(R Z6363 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7069,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R (R Z5325 u90 90) u91 91),Z1079,Z1079⟩,⟨(R u71 Z2023 71),Z6689,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7295,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u43 Z506 43),(R Z4312 u90 90),(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u57 Z1254 57),Z5561,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2322,Z6817,Z2322,Z2322⟩,⟨Z3333,Z7492,Z3333,Z3333⟩⟩,⟨⟨Z680,Z4571,Z680,Z680⟩,⟨(R Z1601 u91 91),Z6043,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2582,Z6929,Z2582,Z2582⟩,⟨Z3570,Z7619,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5056,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1865 100),Z6430,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7126,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4194 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5377 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6729,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),Z7328,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4351 u91 91),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5630,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2393 126),Z6853,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7523 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z703,Z4648,Z703,Z703⟩,⟨Z1640,Z6134,Z1640,Z1640⟩,⟨Z2629,Z6965,Z2629,Z2629⟩,⟨Z3613,Z7705,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5221 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u38 Z1928 38),(R Z6538 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u120 (R Z2925 u118 118) 120) u128 128),Z7198,(R (R u120 (R Z2925 u118 118) 120) u128 128),(R (R u120 (R Z2925 u118 118) 120) u128 128)⟩⟩,⟨⟨Z386,Z4234,Z386,Z386⟩,⟨(R u7 Z1146 7),(R Z5426 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z6761,Z2188,Z2188⟩,⟨(R Z3123 u128 128),Z7368,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z599,Z4402,Z599,Z599⟩,⟨(R Z1498 u125 125),Z5788,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2451 u112 112),Z6888,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3451,Z7567,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z740 71),Z4729,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1680,Z6210,Z1680,Z1680⟩,⟨Z2655,(R Z6995 u28 28),Z2655,Z2655⟩,⟨Z3663,(R Z7751 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,Z7830,(R u65 Z21 65)⟩,⟨Z798,(R Z4960 u91 91),Z798,Z798⟩,⟨Z1758,Z6314,Z1758,Z1758⟩,⟨(R u120 (R u100 Z2698 100) 120),Z7035,(R u120 (R u100 Z2698 100) 120),(R u120 (R u100 Z2698 100) 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4056,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1047 u53 53),Z5298,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1995 7),Z6626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7258,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z460,(R Z4283 u90 90),Z460,Z460⟩,⟨Z1222,(R Z5501 u91 91),Z1222,Z1222⟩,⟨(R u48 Z2254 48),Z6802,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3257,Z7456,Z3257,Z3257⟩⟩,⟨⟨Z650,Z4451,Z650,Z650⟩,⟨Z1574,Z5986,Z1574,Z1574⟩,⟨(R u121 Z2542 121),Z6916,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7594 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3786,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),Z6378,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2790 62),Z7075,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4100,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1089,(R Z5334 u90 90),Z1089,Z1089⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6698,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7301,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4318 u91 91),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5575,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2330,Z6830,Z2330,Z2330⟩,⟨Z3351,Z7498,Z3351,Z3351⟩⟩,⟨⟨Z687,Z4586,Z687,Z687⟩,⟨(R Z1605 u91 91),(R Z6063 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2596,Z6934,Z2596,Z2596⟩,⟨Z3577,Z7628,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5198 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1869 100),Z6439,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u120 Z2858 120),Z7149,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4200,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),(R Z5392 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2151,Z6735,Z2151,Z2151⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z587 76),(R Z4366 u91 91),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1469 u30 30),Z5642,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2404 48),Z6868,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3413,(R Z7527 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),Z4686,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z6154,Z1649,Z1649⟩,⟨Z2638,(R Z6972 u28 28),Z2638,Z2638⟩,⟨Z3617,Z7719,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z974 20),Z5233,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1937 38),(R Z6554 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z7212,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4248,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5435 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2196 43),Z6766,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 Z3181 62),Z7399,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z620,Z4415,Z620,Z620⟩,⟨(R u126 Z1536 126),Z5830,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u48 Z2461 48),Z6892,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R Z4921 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z6226,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R Z6999 u28 28),Z2659,Z2659⟩,⟨Z3677,(R Z7763 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7843,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4966,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1782 43),Z6335,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u100 Z2706 100),Z7051,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4062 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,Z5306,Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z6645,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7270,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4292 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1229 u84 84),Z5515,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6807,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7470,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z654,Z4464,Z654,Z654⟩,⟨Z1581,Z6010,Z1581,Z1581⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,Z7601,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3822,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z875 20),Z5030,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u100 Z1857 100),Z6394,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2843,Z7082,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z331 71),Z4114,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1098 u30 30),(R Z5342 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),Z6715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7308,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4332 u91 91),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1353,Z5586,Z1353,Z1353⟩,⟨Z2339,Z6836,Z2339,Z2339⟩,⟨Z3359,(R Z7502 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z692,Z4628,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6082,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6941,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3593,(R Z7648 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z924 20),(R Z5206 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u38 Z1876 38),(R Z6494 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u117 Z2865 117),Z7167,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5406 u90 90),Z1129,Z1129⟩,⟨(R Z2162 u46 46),Z6746,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7342,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z591 76),Z4382,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1475,Z5762,Z1475,Z1475⟩,⟨(R u48 Z2409 48),Z6879,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,Z7537,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),Z4690,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u128 128),Z6174,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2644,Z6978,Z2644,Z2644⟩,⟨Z3627,(R Z7734 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z982 20),Z5242,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z6562 u28 28),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u57 Z2939 57),Z7220,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4254 u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),(R Z5465 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2204 43),Z6779,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3206 126),Z7408,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z626,Z4420,Z626,Z626⟩,⟨(R Z1547 u90 90),Z5856,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6896,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3471,Z7579,Z3471,Z3471⟩⟩,⟨⟨Z758,Z4936,Z758,Z758⟩,⟨(R u65 Z1704 65),Z6247,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2663,Z7006,Z2663,Z2663⟩,⟨Z3710,Z7780,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3718,Z7792,(R u1 Z7 1)⟩,⟨(R u48 Z778 48),(R Z4947 u90 90),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1736 u36 36),Z6271,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u20 Z2670 20),Z7021,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z268,(R Z3915 u91 91),Z268,Z268⟩,⟨(R (R u20 Z995 20) u28 28),Z5272,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1981 7),Z6582,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),Z7241,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4262 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R Z5482 u91 91),Z1182,Z1182⟩,⟨(R u43 Z2213 43),Z6791,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3232 u64 64),Z7416,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z635,Z4438,Z635,Z635⟩,⟨Z1557,Z5962,Z1557,Z1557⟩,⟨(R u57 Z2509 57),Z6901,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4978,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1846 100),Z6354,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u117 Z2764 117),Z7061,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R (R Z5319 u90 90) u91 91),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2965,Z7290,Z2965,Z2965⟩⟩,⟨⟨Z484,(R Z4308 u90 90),Z484,Z484⟩,⟨(R u57 Z1245 57),Z5549,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2318 u46 46),Z6814,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3324,Z7489,Z3324,Z3324⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4566,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1594,Z6034,Z1594,Z1594⟩,⟨Z2576,Z6926,Z2576,Z2576⟩,⟨Z3566,Z7614,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z5046,Z897,Z897⟩,⟨(R u100 Z1862 100),(R Z6411 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2851 u53 53),Z7104,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),Z4120,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R Z5351 u90 90),Z1104,Z1104⟩,⟨(R u121 Z2117 121),Z6720,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7318,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4347 u91 91),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1365 u28 28),Z5616,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6846 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7518,Z3382,Z3382⟩⟩,⟨⟨Z700,Z4644,Z700,Z700⟩,⟨Z1635,Z6114,Z1635,Z1635⟩,⟨Z2620,Z6959,Z2620,Z2620⟩,⟨Z3609,Z7698,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3873,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5214 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1919 u102 102),Z6522,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2911 120),Z7179,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4230,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5421 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z6757,Z2185,Z2185⟩,⟨(R Z3118 u128 128),Z7364,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z596 76),Z4392,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1495 u125 125),Z5778,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6885,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z4704,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1669 1),Z6198,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2649,Z6990,Z2649,Z2649⟩,⟨Z3647,(R Z7743 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7824,(R u1 Z18 1)⟩,⟨(R u76 Z790 76),(R Z4953 u91 91),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u100 Z1752 100),Z6294,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2694,Z7026,Z2694,Z2694⟩⟩,⟨⟨Z294,Z3967,Z294,Z294⟩,⟨Z1028,Z5287,Z1028,Z1028⟩,⟨(R u7 Z1990 7),Z6614,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R Z7250 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z447,(R Z4275 u90 90),Z447,Z447⟩,⟨Z1210,(R Z5494 u91 91),Z1210,Z1210⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6796 u28 28),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨Z3254,Z7421,Z3254,Z3254⟩⟩,⟨⟨Z644,Z4447,Z644,Z644⟩,⟨Z1564,Z5974,Z1564,Z1564⟩,⟨(R u121 Z2535 121),Z6911,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z7591 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1850 100),Z6366,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7070,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4091,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R (R Z5326 u90 90) u91 91),Z1082,Z1082⟩,⟨Z2030,Z6690,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u43 Z509 43),(R Z4314 u91 91),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u121 Z1279 121),Z5564,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2323,Z6818,Z2323,Z2323⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩,⟨⟨Z683,Z4582,Z683,Z683⟩,⟨(R Z1602 u91 91),Z6046,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2584,Z6930,Z2584,Z2584⟩,⟨Z3572,Z7624,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z913 u84 84),(R (R Z5193 u90 90) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1866 100),Z6434,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7128 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4195 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1113,(R Z5380 u90 90),Z1113,Z1113⟩,⟨(R Z2131 u107 107),Z6732,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3046 121),Z7329,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4362 u91 91),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1447,Z5631,Z1447,Z1447⟩,⟨(R (R Z2396 u102 102) u112 112),Z6854,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3388,(R Z7524 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z704,Z4674,Z704,Z704⟩,⟨Z1643,Z6138,Z1643,Z1643⟩,⟨Z2632,Z6967,Z2632,Z2632⟩,⟨Z3614,Z7714,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u91 91),Z5222,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u38 Z1930 38),(R Z6542 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7199,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,Z4235,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5429 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2191 43),Z6762,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7392,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z609,Z4403,Z609,Z609⟩,⟨(R Z1499 u125 125),Z5823,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6889,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z742 71),Z4730,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z6214,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z6996 u28 28),Z2656,Z2656⟩,⟨Z3670,(R Z7753 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,Z7831,(R u65 Z22 65)⟩,⟨(R u76 Z801 76),(R Z4961 u91 91),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1763 u102 102),Z6318,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2700 100),Z7036,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4058 u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1049 u53 53),Z5301,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1996 7),Z6634,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z7261,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4284 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 Z1223 120),(R Z5502 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u100 Z2282 100),Z6803,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7457,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z651,Z4461,Z651,Z651⟩,⟨Z1577,(R Z5990 u28 28),Z1577,Z1577⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6917,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3525,(R Z7595 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,Z5015,Z859,Z859⟩,⟨(R u100 Z1854 100),Z6382,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7077,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4102,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1092,(R Z5335 u90 90),Z1092,Z1092⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6702,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z3018,Z7302,Z3018,Z3018⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4319 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5576,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2332,Z6832,Z2332,Z2332⟩,⟨Z3352,Z7499,Z3352,Z3352⟩⟩,⟨⟨Z689,Z4587,Z689,Z689⟩,⟨Z1606,Z6067,Z1606,Z1606⟩,⟨Z2602,(R Z6936 u28 28),Z2602,Z2602⟩,⟨Z3579,Z7629,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z919 20),(R Z5200 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1870 100),Z6442,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u120 Z2859 120),Z7155,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4203,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u118 118),(R Z5395 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2157 u46 46),Z6737,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3092 u64 64),Z7339,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4367 u91 91),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1470 u30 30),Z5645,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u43 Z2406 43) 48),Z6870,(R u48 (R u43 Z2406 43) 48),(R u48 (R u43 Z2406 43) 48)⟩,⟨Z3415,(R Z7528 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z4687,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z6158,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2640,Z6973,Z2640,Z2640⟩,⟨Z3618,Z7727,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z976 20),Z5234,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1940 38),(R Z6555 u28 28),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2936 57),Z7213,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4250,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),(R Z5437 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2198 43),Z6767,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 Z3188 62),Z7400,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z621,Z4416,Z621,Z621⟩,⟨(R u126 Z1541 126),Z5831,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2463 48),Z6893,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),Z4931,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z6238,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z7002,Z2660,Z2660⟩,⟨Z3679,(R Z7764 u28 28),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z7844,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4969,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),Z6338,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R u100 Z2709 100) 120),Z7055,(R u120 (R u100 Z2709 100) 120),(R u120 (R u100 Z2709 100) 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4063 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),Z5312,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z6646,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,(R Z4294 u90 90),Z473,Z473⟩,⟨Z1235,Z5516,Z1235,Z1235⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨Z657,Z4466,Z657,Z657⟩,⟨Z1582,Z6014,Z1582,Z1582⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6921,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,Z7602,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z877 20),Z5034,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1858 100),Z6398,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2846 u53 53) u56 56),Z7084,(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1100 u30 30),(R Z5344 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6716,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3022 57),Z7309,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4338 u91 91),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1358,Z5609,Z1358,Z1358⟩,⟨(R Z2342 u125 125),Z6837,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3373,Z7503,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4630,Z693,Z693⟩,⟨(R (R Z1630 u30 30) u64 64),Z6090,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2612 u118 118),Z6942,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3594,Z7683,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z926 20),(R Z5207 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1897 u53 53),Z6502,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2866 117),Z7168,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4222,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R Z5407 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z6750,Z2164,Z2164⟩,⟨Z3105,Z7349,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z592 76),Z4383,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1484,Z5766,Z1484,Z1484⟩,⟨(R u48 Z2411 48),Z6881,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,Z7549,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4691,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6178,Z1659,Z1659⟩,⟨Z2645,Z6979,Z2645,Z2645⟩,⟨Z3632,(R Z7737 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u20 Z983 20),Z5245,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z6563 u28 28),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4255 u90 90) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z5467 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2207 43),Z6780,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3209 126),Z7409,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z628,Z4429,Z628,Z628⟩,⟨Z1553,Z5862,Z1553,Z1553⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6897,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3472,Z7581,Z3472,Z3472⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4937 u90 90) u91 91),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1706,(R Z6254 u28 28),Z1706,Z1706⟩,⟨Z2664,Z7007,Z2664,Z2664⟩,⟨Z3712,Z7785,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37998 ok37998)
