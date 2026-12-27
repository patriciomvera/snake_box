import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s26244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026926278358106136) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 117653516157000) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613973) (lf 7305676347593705472022) (lf 1613973) (lf 1613973)) (lf 3195163)) (node (node (lf 9731907717) (lf 85767007830044) (lf 9731907717) (lf 9731907717)) (node (lf 106114751783085) (lf 828739306377019400) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772442819) (lf 7305793449980110340134) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 10134659219) (lf 1035922479140929580) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 7231916385199915925512) (lf 16711688377) (lf 16711688377)) (lf 16175177957) (lf 100066028216348)) (node (node (lf 2214830093) (lf 136352328237176) (lf 2214830093) (lf 2214830093)) (node (lf 1477224663142137864) (lf 936849886958714892) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 25233924214) (lf 117653516124171))) (node (node (node (lf 1335429) (lf 8265105198911463276568) (lf 1335429) (lf 1335429)) (node (lf 1515697) (lf 1080987063388209224) (lf 1515697) (lf 1515697)) (node (lf 1761433) (lf 747682203089240090) (lf 1761433) (lf 1761433)) (lf 3326247)) (node (node (lf 95118293082253) (lf 8634040082585348653084) (lf 95118293082253) (lf 95118293082253)) (node (lf 434227) (lf 8191020976244990836744) (lf 434227) (lf 434227)) (node (lf 56631493189671) (lf 7674737344151785357360) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 99516339658901) (lf 1008906384169500724) (lf 99516339658901) (lf 99516339658901)) (node (lf 140750441906352) (lf 7453376393276635529224) (lf 140750441906352) (lf 140750441906352)) (lf 131407411994831) (lf 1008900883591462956)) (node (node (lf 10625756950164750401552) (lf 1080981570527821910) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436448781) (lf 7674539170375017906196) (lf 5436448781) (lf 5436448781)) (lf 17248952545) (lf 1026943869403299936))) (node (node (node (lf 1409392645) (lf 8486276978811053899804) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1080989262411497548) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510338127) (lf 101166881308704) (lf 6510338127) (lf 6510338127)) (lf 3391803)) (node (node (lf 1695883) (lf 9150638988642703196188) (lf 1695883) (lf 1695883)) (node (lf 99517816152213) (lf 7231817306008113594376) (lf 99517816152213) (lf 99517816152213)) (node (lf 127008828350631) (lf 8191246189211708604484) (lf 127008828350631) (lf 127008828350631)) (lf 3506553)) (node (node (lf 118207768879251) (lf 1008905279020531764) (lf 118207768879251) (lf 118207768879251)) (node (lf 55530236715075) (lf 7231790286609372577804) (lf 55530236715075) (lf 55530236715075)) (lf 16175194289) (lf 1035926877187244043)) (node (node (lf 15235113123) (lf 123158187999304) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 7305676346494193844244) (lf 14966989007) (lf 14966989007)) (lf 3178761) (lf 6641530511643681980440))) (node (node (node (lf 7231862348606289805445) (lf 963870386285101084) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709976289488486540) (lf 9150639026026098540640) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140752589668560) (lf 828755800930730020) (lf 140752589668560) (lf 140752589668560)) (lf 3162443)) (node (node (lf 3288604689) (lf 105564659580972) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685179542) (lf 7231862342004387381256) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1630363545429098570) (lf 702645113813434392)) (node (node (lf 12416393367) (lf 8634085131775761973300) (lf 12416393367) (lf 12416393367)) (node (lf 98531217821732469624815622) (lf 738667307118886924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16510632114) (lf 12885491723)) (node (node (lf 12148121765) (lf 1053959973434638422) (lf 12148121765) (lf 12148121765)) (node (lf 62128917192777) (lf 828747003898052630) (lf 62128917192777) (lf 62128917192777)) (lf 3293455) (lf 819754098428903448)))) (node (node (node (node (lf 548869) (lf 83567984574488) (lf 548869) (lf 548869)) (node (lf 11879637129) (lf 128649974612040) (lf 11879637129) (lf 11879637129)) (node (lf 52232641372183) (lf 882806692101259286) (lf 52232641372183) (lf 52232641372183)) (lf 3211553)) (node (node (lf 106507) (lf 1035913683047874588) (lf 106507) (lf 106507)) (node (lf 132504104607919) (lf 8190984947447971807240) (lf 132504104607919) (lf 132504104607919)) (node (lf 195719848542276) (lf 8191246172719034187814) (lf 195719848542276) (lf 195719848542276)) (lf 3457381)) (node (node (lf 12013723795) (lf 8412724198492798189612) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 8781442887394336833544) (lf 12953559221) (lf 12953559221)) (lf 1957999) (lf 1008892087498440732)) (node (node (lf 103914386137229) (lf 131953610063944) (lf 103914386137229) (lf 103914386137229)) (node (lf 12175328513094792527882) (lf 8191246158425383026700) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2040055) (lf 136348770959432))) (node (node (node (lf 1597575) (lf 8855446045267516456984) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1080990361923141704) (lf 1400875) (lf 1400875)) (node (lf 136354475983000) (lf 828753601236353050) (lf 136354475983000) (lf 136354475983000)) (lf 3391789)) (node (node (lf 774698310208405636) (lf 8486511165991677591580) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170899) (lf 6051207670890045292552) (lf 12148170899) (lf 12148170899)) (node (lf 13208400242012121219110) (lf 936856486981271620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441009)) (node (node (lf 12147957909) (lf 1116992775226589236) (lf 12147957909) (lf 12147957909)) (node (lf 4765294659) (lf 7674755336560062316552) (lf 4765294659) (lf 4765294659)) (lf 8855513644349823500462) (lf 1116987274648551468)) (node (node (lf 2617548835) (lf 1117015865104990304) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 792714901499150356) (lf 5436465227) (lf 5436465227)) (lf 3162371) (lf 1080987064931844192))) (node (node (node (lf 4630683653) (lf 864790094971043868) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510458404) (lf 1117024657037197388) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15101321375) (lf 111063023042592) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 1433759) (lf 810742496027377708) (lf 1433759) (lf 1433759)) (node (lf 846777897163571364) (lf 747672307484590088) (lf 846777897163571364) (lf 846777897163571364)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 6715326495144419672198) (lf 963869282075770932) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15369543875) (lf 8191020978444014092300) (lf 15369543875) (lf 15369543875)) (lf 17248952497) (lf 12214919244)) (node (node (lf 55528894275619) (lf 131954281152584) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714443) (lf 882806691967041556) (lf 16040714443) (lf 16040714443)) (lf 3293449) (lf 8264843990133075312664))) (node (node (node (lf 319495) (lf 1053942378832674844) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 8855491123045232099428) (lf 11879702695) (lf 11879702695)) (node (lf 6778806339) (lf 7674728330355460833316) (lf 6778806339) (lf 6778806339)) (lf 3391821)) (node (node (lf 11879456909) (lf 1026926279700283436) (lf 11879456909) (lf 11879456909)) (node (lf 101717107974297) (lf 6494001586253917896712) (lf 101717107974297) (lf 101717107974297)) (lf 130307900137643) (lf 83567715745799)) (node (node (lf 828746454143238280) (lf 8634112153373526245428) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 963883583311200390) (lf 891789696731185164) (lf 963883583311200390) (lf 963883583311200390)) (lf 8121147479) (lf 12886040652)) (node (node (lf 15369412773) (lf 1035951072483262560) (lf 15369412773) (lf 15369412773)) (node (lf 101553901283135817486237712) (lf 792716001010778134) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227925) (lf 8264952076524132401176)))) (node (node (node (node (lf 548875) (lf 1080947480969412632) (lf 548875) (lf 548875)) (node (lf 1368201) (lf 1026938369496236104) (lf 1368201) (lf 1368201)) (node (lf 14967038103) (lf 1071957876451164182) (lf 14967038103) (lf 14967038103)) (lf 3195173)) (node (node (lf 1155211) (lf 1008892084881031196) (lf 1155211) (lf 1155211)) (node (lf 106114751766673) (lf 6051198663690790535176) (lf 106114751766673) (lf 106114751766673)) (node (lf 195719848296484) (lf 1071957877793341482) (lf 195719848296484) (lf 195719848296484)) (lf 3424615)) (node (node (lf 29138736029715) (lf 8634103141776224976940) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685058205) (lf 936849886690279432) (lf 12685058205) (lf 12685058205)) (lf 62129856897103) (lf 1035913683047514123)) (node (node (lf 846763051944411276) (lf 125356540198988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1053955576127045770) (lf 7231799298206673846292) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2105533) (lf 126450682920971))) (node (node (node (lf 1335443) (lf 9150666008041444212760) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 1117010363385823308) (lf 129204361732267) (lf 129204361732267)) (node (lf 14899822746) (lf 936849887898239002) (lf 14899822746) (lf 14899822746)) (lf 3244337)) (node (node (lf 1216014781417340934) (lf 8486529180390187106332) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 1482805) (lf 828744803935240200) (lf 1482805) (lf 1482805)) (node (lf 15504007367) (lf 936857586492899398) (lf 15504007367) (lf 15504007367)) (lf 3359091)) (node (node (lf 12147925125) (lf 1008911881727639604) (lf 12147925125) (lf 12147925125)) (node (lf 13356277955) (lf 5534689831825006821388) (lf 13356277955) (lf 13356277955)) (lf 1974385) (lf 98960878764039)) (node (node (lf 6644097059) (lf 1117018064128245860) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 936830091722489876) (lf 5302214727) (lf 5302214727)) (lf 3227907) (lf 1053967664244621323))) (node (node (node (lf 11074084997) (lf 8264952078723155656732) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 8486529212276024311894) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843297) (lf 891820483057057824) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 1187857) (lf 9150395803058917769260) (lf 1187857) (lf 1187857)) (node (lf 846777897163456660) (lf 882780298318970888) (lf 846777897163456660) (lf 846777897163456660)) (lf 1974503) (lf 85770966892555)) (node (node (lf 7896026205551422750854) (lf 1053941275965358132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 47833655337027) (lf 7231799293808627335180) (lf 47833655337027) (lf 47833655337027)) (lf 974899) (lf 125356540198923)) (node (node (lf 55528894275589) (lf 125357211287628) (lf 55528894275589) (lf 55528894275589)) (node (lf 8781650092566125297862) (lf 7305793440084505690132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244301) (lf 6641602569237720039448))) (node (node (node (lf 1368199) (lf 105563585871900) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 9150666053121420951658) (lf 16040452263) (lf 16040452263)) (node (lf 7181459523) (lf 828759099599880230) (lf 7181459523) (lf 7181459523)) (lf 3260753)) (node (node (lf 14027202705) (lf 94563100852268) (lf 14027202705) (lf 14027202705)) (node (lf 12416639129) (lf 7453232278088559411208) (lf 12416639129) (lf 12416639129)) (lf 1071986469458690250) (lf 963853892201398296)) (node (node (lf 10537361555) (lf 12886392904) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 7305658327697637818380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712130791) (lf 126456722931723)) (node (node (lf 8412526040113556504708) (lf 1080989267780304996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 131956429430990) (lf 936831191234117654) (lf 131956429430990) (lf 131956429430990)) (lf 3211543) (lf 9150395792063801491480)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635693080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 1117010363385823304) (lf 12416491657) (lf 12416491657)) (node (lf 122609976533143) (lf 8781532967083465801750) (lf 122609976533143) (lf 122609976533143)) (lf 3211559)) (node (node (lf 1155085) (lf 1080949679992700956) (lf 1155085) (lf 1155085)) (node (lf 16174686353) (lf 7231790284410349322248) (lf 16174686353) (lf 16174686353)) (node (lf 15369543845) (lf 936849889374634032) (lf 15369543845) (lf 15369543845)) (lf 3441003)) (node (node (lf 99516339626131) (lf 105565331554356) (lf 99516339626131) (lf 99516339626131)) (node (lf 141300197695665) (lf 7453367386077380771848) (lf 141300197695665) (lf 141300197695665)) (lf 13503521126143666995278) (lf 100067101212683)) (node (node (lf 14966579351) (lf 136351656640588) (lf 14966579351) (lf 14966579351)) (node (lf 5167996997) (lf 6051225691885624573972) (lf 5167996997) (lf 5167996997)) (lf 210014640652382) (lf 1008923973335646294))) (node (node (node (lf 872488965) (lf 774704902646890524) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1080987063388209228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 630813) (lf 882796790993436704) (lf 630813) (lf 630813)) (lf 3391797)) (node (node (lf 1433745) (lf 8634112140179386712092) (lf 1433745) (lf 1433745)) (node (lf 1387137825643986964) (lf 7674521149379438624776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040911015) (lf 1071967774337515594) (lf 16040911015) (lf 16040911015)) (lf 3408249)) (node (node (lf 10256777027746147745798) (lf 1080969475765698612) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 15235342531) (lf 6124985642184786214924) (lf 15235342531) (lf 15235342531)) (lf 202317723467824) (lf 1008905279020367879)) (node (node (lf 11476983971) (lf 1080992565644099690) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 7674584206371291693076) (lf 7449731143) (lf 7449731143)) (lf 3350935) (lf 1117019159478976523))) (node (node (node (lf 13221601413) (lf 9150395794262824747036) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 8855464099248444571744) (lf 130303739076749) (lf 130303739076749)) (node (lf 1585320401457250336) (lf 936857579513495584) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511)) (node (node (lf 5435957261) (lf 963870387358842924) (lf 5435957261) (lf 5435957261)) (node (lf 828762948696850582) (lf 999873890375434248) (lf 828762948696850582) (lf 828762948696850582)) (lf 2040049) (lf 9060319243)) (node (node (lf 18143619768329) (lf 8855401024664405458996) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630687899719) (lf 6125012663782550487052) (lf 56630687899719) (lf 56630687899719)) (lf 1666396739890462770) (lf 136351656640519)) (node (node (lf 12148056227) (lf 136352327729228) (lf 12148056227) (lf 12148056227)) (node (lf 62128917192783) (lf 7674737328758622568468) (lf 62128917192783) (lf 62128917192783)) (lf 3162383) (lf 8264916047727113371672))) (node (node (node (lf 9739988966106397196292) (lf 1035933477881298972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1369155862660481040) (lf 630578716770140168) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15369789603) (lf 909828290939273254) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 1812111379) (lf 1053936877918814252) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184565) (lf 7231889363602151653384) (lf 136902151184565) (lf 136902151184565)) (lf 1071985919098699946) (lf 1080947482513244184)) (node (node (lf 18143888236557) (lf 125357211959396) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120437257) (lf 7674638245168773726220) (lf 44535120437257) (lf 44535120437257)) (lf 16577650871) (lf 9060319304)) (node (node (lf 161635054706694) (lf 1117019164310962278) (lf 161635054706694) (lf 161635054706694)) (node (lf 1080987069898670224) (lf 828753600967917590) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3326231) (lf 105563317403672))))) (node (node (node (node (node (lf 90117) (lf 1035933477612863512) (lf 90117) (lf 90117)) (node (lf 12416508069) (lf 123151745384520) (lf 12416508069) (lf 12416508069)) (node (lf 1605780) (lf 828759098526138390) (lf 1605780) (lf 1605780)) (lf 3244315)) (node (node (lf 10268844169) (lf 963856087936204828) (lf 10268844169) (lf 10268844169)) (node (lf 132503030849709) (lf 7231754255613330292744) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772442787) (lf 7674728331454972461094) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 10403094675) (lf 1080958476085723180) (lf 10403094675) (lf 10403094675)) (node (lf 9150449853405433594008) (lf 7305703361494888349704) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 16175177901) (lf 85770967285788)) (node (node (lf 86322065875085) (lf 12214435912) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 1071957875780075532) (lf 1663051) (lf 1663051)) (lf 25233924214) (lf 123154362794056))) (node (node (node (lf 1597573) (lf 8486466127796380549144) (lf 1597573) (lf 1597573)) (node (lf 1450121) (lf 1117015860944044104) (lf 1450121) (lf 1450121)) (node (lf 2040033) (lf 765696601867157530) (lf 2040033) (lf 2040033)) (lf 3162411)) (node (node (lf 95118293049477) (lf 8855401011470265925660) (lf 95118293049477) (lf 95118293049477)) (node (lf 417811) (lf 8781316786604770230280) (lf 417811) (lf 417811)) (node (lf 61029808136231) (lf 8191246178216592326704) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 10537345173) (lf 1026920782679015476) (lf 10537345173) (lf 10537345173)) (node (lf 140750441873584) (lf 7674737322161552801800) (lf 140750441873584) (lf 140750441873584)) (lf 131407411994799) (lf 1026915282100977708)) (node (node (lf 1297089471455658008) (lf 1026943872557416544) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 5167947789) (lf 738671705165398036) (lf 5167947789) (lf 5167947789)) (lf 17248952513) (lf 1026943867054456843))) (node (node (node (lf 2483134469) (lf 8855211860285916020764) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 1117018059967332428) (lf 26941055131661) (lf 26941055131661)) (node (lf 1576312652513853518) (lf 891809487940616224) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3440955)) (node (node (lf 1302663) (lf 819754099771080748) (lf 1302663) (lf 1302663)) (node (lf 103916265447573) (lf 7305604282303086018568) (lf 103916265447573) (lf 103916265447573)) (node (lf 135805726941351) (lf 8781587036667273412678) (lf 135805726941351) (lf 135805726941351)) (lf 3187075)) (node (node (lf 100615985504407) (lf 1035926877187407924) (lf 100615985504407) (lf 100615985504407)) (node (lf 55530505183301) (lf 7305577262904345001996) (lf 55530505183301) (lf 55530505183301)) (lf 16175177937) (lf 1080962875944468532)) (node (node (lf 8338730055520019054755) (lf 125357211287624) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040730831) (lf 828759098391920660) (lf 16040730831) (lf 16040730831)) (lf 3211529) (lf 702645109585575960))) (node (node (node (lf 1105927) (lf 1008906382558887964) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 9150666047623862812768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1859683) (lf 882806693040783396) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 5436088337) (lf 105564659613740) (lf 5436088337) (lf 5436088337)) (node (lf 1107986125593821334) (lf 7305649318299359805448) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1630363545429098538) (lf 774702707851493400)) (node (node (lf 10268876937) (lf 8855446060660679245876) (lf 10268876937) (lf 10268876937)) (node (lf 98531217821735768226848774) (lf 747674506507845644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023543) (lf 12885524487)) (node (node (lf 11611185285) (lf 1080981571198910550) (lf 11611185285) (lf 11611185285)) (node (lf 53331750363153) (lf 7674539171474529533974) (lf 53331750363153) (lf 53331750363153)) (lf 3326223) (lf 864790094702608408)))) (node (node (node (node (lf 548871) (lf 1008889885857742872) (lf 548871) (lf 548871)) (node (lf 1450151) (lf 131948912148552) (lf 1450151) (lf 1450151)) (node (lf 65426780905495) (lf 891813891356016662) (lf 65426780905495) (lf 65426780905495)) (lf 3244321)) (node (node (lf 221195) (lf 1053928081825792028) (lf 221195) (lf 221195)) (node (lf 12953460909) (lf 5534689829625983565832) (lf 12953460909) (lf 12953460909)) (node (lf 195719848542244) (lf 828759099868315690) (lf 195719848542244) (lf 195719848542244)) (lf 3539301)) (node (node (lf 12013756563) (lf 8486511174787770613804) (lf 12013756563) (lf 12013756563)) (node (lf 12953559213) (lf 882806691161735176) (lf 12953559213) (lf 12953559213)) (lf 62129856929895) (lf 1008892084880637963)) (node (node (lf 86321998758028) (lf 136351656640584) (lf 86321998758028) (lf 86321998758028)) (node (lf 13893198019) (lf 8191291194421656813580) (lf 13893198019) (lf 13893198019)) (lf 2105593) (lf 117656804573260))) (node (node (node (lf 1204363) (lf 9150593950447406153752) (lf 1204363) (lf 1204363)) (node (lf 7181017131) (lf 1080992560946430024) (lf 7181017131) (lf 7181017131)) (node (lf 14966939803) (lf 7305658335394219212826) (lf 14966939803) (lf 14966939803)) (lf 3457325)) (node (node (lf 774704907278172292) (lf 8634085118581622439964) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388643) (lf 6124994647185017716744) (lf 12282388643) (lf 12282388643)) (node (lf 13208400238163494748198) (lf 999906881764573252) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457393)) (node (node (lf 99516339626117) (lf 105565196451892) (lf 99516339626117) (lf 99516339626117)) (node (lf 5033730115) (lf 8191291192222633558024) (lf 5033730115) (lf 5033730115)) (lf 1080995317913600174) (lf 100067638149127)) (node (node (lf 2885984291) (lf 1035953270835429476) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 101165002129428) (lf 5436465223) (lf 5436465223)) (lf 3187075) (lf 1117015861950873696))) (node (node (node (lf 4630814725) (lf 810733699665920028) (lf 4630814725) (lf 4630814725)) (node (lf 1351104630041640972) (lf 8412724221582542372950) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14967038159) (lf 114361557975072) (lf 14967038159) (lf 14967038159)) (lf 3195205)) (node (node (lf 1695903) (lf 8264952087519248678956) (lf 1695903) (lf 1695903)) (node (lf 846777897163571348) (lf 765686706262507528) (lf 846777897163571348) (lf 846777897163571348)) (lf 16175128805) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 1008905279020564532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15369543813) (lf 8781316788803793485836) (lf 15369543813) (lf 15369543813)) (lf 16174948529) (lf 12214435851)) (node (node (lf 29140078338053) (lf 136352327729224) (lf 29140078338053) (lf 29140078338053)) (node (lf 14966972615) (lf 891813891221798932) (lf 14966972615) (lf 14966972615)) (lf 3326217) (lf 8412417942723020161048))) (node (node (node (lf 581639) (lf 1080963976596946972) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 9150666049822886068324) (lf 16040468655) (lf 16040468655)) (node (lf 6778806307) (lf 7674737337554715590692) (lf 6778806307) (lf 6778806307)) (lf 3178833)) (node (node (lf 14026940557) (lf 1035933478955040812) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 828753600028393480) (lf 12953526455) (lf 12953526455)) (lf 131407411962059) (lf 83571943997464)) (node (node (lf 1269787) (lf 8855473082258443518004) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 936825693675978764) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974951) (lf 117660630179926)) (node (node (lf 15369281669) (lf 1117015865776078944) (lf 15369281669) (lf 15369281669)) (node (lf 101553901350691461298487312) (lf 101165136347158) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3277077) (lf 8412526029114077249560)))) (node (node (node (node (lf 286739) (lf 1116976278525247512) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 1035945568885194824) (lf 12416589989) (lf 12416589989)) (node (lf 16577650887) (lf 7305793441184017317910) (lf 16577650887) (lf 16577650887)) (lf 3227941)) (node (node (lf 1269899) (lf 1026906483658948636) (lf 1269899) (lf 1269899)) (node (lf 132504104607917) (lf 6124985639985762959368) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789605) (lf 7674728333653995716650) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 29139004497941) (lf 8634112148975479734316) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 999900281473581064) (lf 12684992669) (lf 12684992669)) (lf 7584211023) (lf 1080949681804935196)) (node (node (lf 103364630315148) (lf 126456051843148) (lf 103364630315148) (lf 103364630315148)) (node (lf 44535388921925) (lf 7305586274501646270484) (lf 44535388921925) (lf 44535388921925)) (lf 1941693) (lf 131950455947340))) (node (node (node (lf 1597587) (lf 6641602571436743295004) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 1026943867054456908) (lf 129204227498147) (lf 129204227498147)) (node (lf 1654938) (lf 101166075904032) (lf 1654938) (lf 1654938)) (lf 3260721)) (node (node (lf 1187979) (lf 8634103132980131954716) (lf 1187979) (lf 1187979)) (node (lf 29140480991253) (lf 7231799291609604079624) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504007335) (lf 999907981276201030) (lf 15504007335) (lf 15504007335)) (lf 3391859)) (node (node (lf 6641530511650192507012) (lf 1026926280237154356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 62129856716849) (lf 98965106786356)) (node (node (lf 11476967587) (lf 1053968768856572006) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 999880487445200916) (lf 6375989323) (lf 6375989323)) (lf 3293443) (lf 1117018060974129252))) (node (node (node (lf 13221568645) (lf 8412526031313100505116) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 8855473100950141190230) (lf 103915460059277) (lf 103915460059277)) (node (lf 6510338129) (lf 936856480001851424) (lf 6510338129) (lf 6510338129)) (lf 3211591)) (node (node (lf 1140957193) (lf 105565331488812) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 891787497707929608) (lf 101717107957927) (lf 101717107957927)) (lf 2040039) (lf 12214919179)) (node (node (lf 1253401) (lf 1080962874132234292) (lf 1253401) (lf 1253401)) (node (lf 56629748359235) (lf 7305586270103599759372) (lf 56629748359235) (lf 56629748359235)) (lf 811091) (lf 126456052113510)) (node (node (lf 10773132750418740527108) (lf 126456722931788) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1712209) (lf 7674728321559367811092) (lf 1712209) (lf 1712209)) (lf 3260685) (lf 774702703623634968))) (node (node (node (lf 1630343) (lf 963875883843239964) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 5460866824533992112136) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 7305703377987562766374) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 936845489248239752) (lf 963864884029227052) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16711622839) (lf 7674593206973476683784) (lf 16711622839) (lf 16711622839)) (lf 1071986469458690218) (lf 1008889888475185176)) (node (node (lf 711654513434574986) (lf 12886392908) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535120453701) (lf 7453232280287582666764) (lf 44535120453701) (lf 44535120453701)) (lf 16712130743) (lf 136352327852152)) (node (node (lf 1368103) (lf 1117018064799334500) (lf 1368103) (lf 1368103)) (node (lf 123159329751184) (lf 999881586956828694) (lf 123159329751184) (lf 123159329751184)) (lf 3227927) (lf 105565331324952)))) (node (node (node (node (lf 1106053) (lf 1035911484024651800) (lf 1106053) (lf 1106053)) (node (lf 1515685) (lf 1026943867054456904) (lf 1515685) (lf 1515685)) (node (lf 1108007568553853078) (lf 7674737329858134196246) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227943)) (node (node (lf 80999653353768227677749252) (lf 1116978477548535836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607889) (lf 7305577260705321746440) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062975421309026468) (lf 1071957878195994672) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457387)) (node (node (lf 10537312403) (lf 100067638313012) (lf 10537312403) (lf 10537312403)) (node (lf 106115490054320) (lf 7674728314962298044424) (lf 106115490054320) (lf 106115490054320)) (lf 132507192090855) (lf 94567328710700)) (node (node (lf 53328528777241) (lf 1008923976489762902) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336231399437) (lf 6125012668180596998164) (lf 42336231399437) (lf 42336231399437)) (lf 17249018097) (lf 1035945571099918422))) (node (node (node (lf 1409359877) (lf 774704902915325980) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981860438154) (lf 1117015860944044108) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 191321466306588) (lf 891803990382395424) (lf 191321466306588) (lf 191321466306588)) (lf 3473717)) (node (node (lf 1695889) (lf 8855473069064303984668) (lf 1695889) (lf 1695889)) (node (lf 169328347742228) (lf 8191029983444245594120) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577781959) (lf 999913478834339920) (lf 16577781959) (lf 16577781959)) (lf 3424633)) (node (node (lf 1252047977019793414) (lf 1116998272784728116) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (lf 16175194349) (lf 1008905281637974068)) (node (node (lf 12013854883) (lf 1117021362663129194) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 828753600833699860) (lf 7449862223) (lf 7449862223)) (lf 3482023) (lf 1117019160754192486))) (node (node (node (lf 11074183301) (lf 105565331357724) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 9150612004428334268512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101321425) (lf 999907975236206624) (lf 15101321425) (lf 15101321425)) (lf 3342663)) (node (node (lf 2214731785) (lf 1008906383632629804) (lf 2214731785) (lf 2214731785)) (node (lf 1107986675685277862) (lf 1071931485487104008) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 136355549855972) (lf 117656804573195)) (node (node (lf 18143619751945) (lf 9150548929844295155764) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630687883331) (lf 6272586616372495335436) (lf 56630687883331) (lf 56630687883331)) (lf 2023651) (lf 136351656763512)) (node (node (lf 15369281699) (lf 1008923977160851542) (lf 15369281699) (lf 15369281699)) (node (lf 53331750395977) (lf 8191246162823429537812) (lf 53331750395977) (lf 53331750395977)) (lf 3211535) (lf 8486276976612030644248))) (node (node (node (lf 79791760533807327459983364) (lf 1053947876390813724) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1369155862660481040) (lf 6051162634893771505672) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15772475619) (lf 936849888703545382) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 1812127763) (lf 1080958476085690412) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 7305676339897124077576) (lf 12416622745) (lf 12416622745)) (lf 16175177963) (lf 1116976279532273688)) (node (node (lf 15944730714125) (lf 126456723587174) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477224663142154308) (lf 882806691430170636) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1117028512710705334) (lf 9328754760)) (node (node (lf 12282290339) (lf 1080992566315188330) (lf 12282290339) (lf 12282290339)) (node (lf 131956429430928) (lf 7231871356900223533078) (lf 131956429430928) (lf 131956429430928)) (lf 3424537) (lf 105563317436440))))) (node (node (node (node (node (lf 155653) (lf 1080969473886650392) (lf 155653) (lf 155653)) (node (lf 1368229) (lf 125351037075528) (lf 1368229) (lf 1368229)) (node (lf 1761367) (lf 7305703369191469744150) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 684626317392527492) (lf 1008892084880998428) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12953460911) (lf 7305541231908302716936) (lf 12953460911) (lf 12953460911)) (node (lf 8634112179769926238370) (lf 8191237165519779430438) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845)) (node (node (lf 12013707411) (lf 1116987273641558060) (lf 12013707411) (lf 12013707411)) (node (lf 352283) (lf 7674638242969750470664) (lf 352283) (lf 352283)) (lf 15906676909) (lf 963856091224653852)) (node (node (lf 103914386186389) (lf 123157516910664) (lf 103914386186389) (lf 103914386186389)) (node (lf 12175202411205714526218) (lf 7674728317161321299980) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3080313) (lf 131950455947336))) (node (node (node (lf 1204359) (lf 8412724187497681911832) (lf 1204359) (lf 1204359)) (node (lf 1515657) (lf 1080989262411497544) (lf 1515657) (lf 1515657)) (node (lf 1843353) (lf 891797393312579610) (lf 1843353) (lf 1843353)) (lf 3195179)) (node (node (lf 6346382602072256233604) (lf 9150548916650155622428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 5682272789415183171592) (lf 12282405043) (lf 12282405043)) (node (lf 65427854647335) (lf 891820490707484740) (lf 65427854647335) (lf 65427854647335)) (lf 3375473)) (node (node (lf 99516071190661) (lf 1053942380443287604) (lf 99516071190661) (lf 99516071190661)) (node (lf 1153027620096901296) (lf 8191246156226359771144) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1080995317913796814) (lf 1035922481355735084)) (node (node (lf 1297089471455658000) (lf 1053965470321688672) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12248998395249496195084) (lf 747678904554356756) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 17248821441) (lf 1035951068658057312))) (node (node (node (lf 4630618117) (lf 9150359765465805717532) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1117019159478976588) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101321431) (lf 107764488110112) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 1433735) (lf 864790096044785708) (lf 1433735) (lf 1433735)) (node (lf 101716973625493) (lf 7674539163777948139528) (lf 101716973625493) (lf 101716973625493)) (lf 131407143297191) (lf 3219847)) (node (node (lf 118209782145171) (lf 1053941275965325364) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530236715013) (lf 7453151215494289850380) (lf 55530236715013) (lf 55530236715013)) (lf 16175177905) (lf 1116991672695062580)) (node (node (lf 1351717) (lf 126456722931784) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 7231916391796985692180) (lf 13893198023) (lf 13893198023)) (lf 3227913) (lf 702645109854011416))) (node (node (node (lf 73735) (lf 1026920781068402716) (lf 73735) (lf 73735)) (node (lf 8707709976289488437388) (lf 8634112179761805312100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6913040483) (lf 891813892295540772) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 5436219409) (lf 963875884916981804) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719541) (lf 7674584199774221926408) (lf 106115288719541) (lf 106115288719541)) (lf 1630363545428901930) (lf 810731504870522904)) (node (node (lf 12416393365) (lf 9150593965840568942644) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821735768159698950) (lf 765688905285763084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 991351) (lf 12886007884)) (node (node (lf 15369347237) (lf 1117010368217940054) (lf 15369347237) (lf 15369347237)) (node (lf 62127843385361) (lf 738672804677025814) (lf 62127843385361) (lf 62127843385361)) (lf 3178773) (lf 810731500642664472)))) (node (node (node (node (lf 155659) (lf 1035911484024619032) (lf 155659) (lf 155659)) (node (lf 12416508041) (lf 136347495530568) (lf 12416508041) (lf 12416508041)) (node (lf 12618104422856248672326) (lf 936849887629803542) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3277089)) (node (node (lf 352267) (lf 1080949679992668188) (lf 352267) (lf 352267)) (node (lf 11879686289) (lf 5682263782215928414216) (lf 11879686289) (lf 11879686289)) (node (lf 1603336999258325028) (lf 882806693443436586) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079)) (node (node (lf 801725406134829203) (lf 8855446056262632734764) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12953559197) (lf 891813890416492552) (lf 12953559197) (lf 12953559197)) (lf 7584211051) (lf 1026906486276390940)) (node (node (lf 103364630364308) (lf 117659958689868) (lf 103364630364308) (lf 103364630364308)) (node (lf 15772278987) (lf 6493929535256949604372) (lf 15772278987) (lf 15772278987)) (lf 2039993) (lf 123154362794060))) (node (node (node (lf 1335435) (lf 9150611964845915668504) (lf 1335435) (lf 1335435)) (node (lf 10994736873683535806474) (lf 1117024657037197384) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1818826) (lf 828755800259641370) (lf 1818826) (lf 1818826)) (lf 3178801)) (node (node (lf 647185) (lf 8855446047466539712540) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 6272568599774962565128) (lf 12282388627) (lf 12282388627)) (node (lf 13208400242012120989734) (lf 1071964475802632260) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3482023)) (node (node (lf 10537312389) (lf 105565196484660) (lf 10537312389) (lf 10537312389)) (node (lf 5570601027) (lf 8781587002582412951560) (lf 5570601027) (lf 5570601027)) (lf 1080995317645164718) (lf 100067638149131)) (node (node (lf 2886000675) (lf 1053967669344944228) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 882786895388737556) (lf 6376005711) (lf 6376005711)) (lf 3195139) (lf 1117015860944044043))) (node (node (node (lf 9463472261) (lf 810733699934355484) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 8486511197877514797142) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038111) (lf 122058139484192) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 1695919) (lf 8486313016404165951532) (lf 1695919) (lf 1695919)) (node (lf 828761849185206420) (lf 792708304429383688) (lf 828761849185206420) (lf 828761849185206420)) (lf 1892581) (lf 3441023)) (node (node (lf 7896026202252887867526) (lf 1026919677798481972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125357547602052) (lf 675616912067182604) (lf 125357547602052) (lf 125357547602052)) (lf 9445818464107209818288) (lf 123157517230176)) (node (node (lf 55528894341157) (lf 117660629778508) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040714439) (lf 936849887495585812) (lf 16040714439) (lf 16040714439)) (lf 3178765) (lf 8855139800492854706200))) (node (node (node (lf 1122439) (lf 1116992773615976476) (lf 1122439) (lf 1122439)) (node (lf 11745452199) (lf 9150639029324633423974) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 8191246171619522560036) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 11879456905) (lf 1080969475228827692) (lf 11879456905) (lf 11879456905)) (node (lf 106115288719513) (lf 7231871349203642138632) (lf 106115288719513) (lf 106115288719513)) (lf 131407411962027) (lf 83567715745803)) (node (node (lf 1270030489893355530) (lf 8855491096656953032756) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1035945575395639430) (lf 7674584201973245181964) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 974935) (lf 123158188318816)) (node (node (lf 125905692565637) (lf 1035953271506518116) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553901350691461298454544) (lf 882787994900365334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293461) (lf 8486313005409049673752)))) (node (node (node (node (lf 548883) (lf 963853888912982040) (lf 548883) (lf 548883)) (node (lf 11879620745) (lf 1053959967663112264) (lf 11879620745) (lf 11879620745)) (node (lf 14430036119) (lf 7674728322658879438870) (lf 14430036119) (lf 14430036119)) (lf 3309861)) (node (node (lf 1400971) (lf 1035913683047907356) (lf 1400971) (lf 1400971)) (node (lf 12953460881) (lf 6493920521460625080328) (lf 12953460881) (lf 12953460881)) (node (lf 15906676933) (lf 882806693846089776) (lf 15906676933) (lf 15906676933)) (lf 3359083)) (node (node (lf 10182728842672787832836) (lf 8855473077860397006892) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864795044384964764) (lf 1071957875511640072) (lf 864795044384964764) (lf 864795044384964764)) (lf 7449960551) (lf 1116978477548142603)) (node (node (lf 10671579287) (lf 128655075131468) (lf 10671579287) (lf 10671579287)) (node (lf 5436448843) (lf 7674521155976508391444) (lf 5436448843) (lf 5436448843)) (lf 17181802684) (lf 136348502523980))) (node (node (node (lf 1597603) (lf 819749700650762268) (lf 1597603) (lf 1597603)) (node (lf 129204361715875) (lf 1035951066443415628) (lf 129204361715875) (lf 129204361715875)) (node (lf 794701) (lf 936838887815544864) (lf 794701) (lf 794701)) (lf 3309873)) (node (node (lf 1187975) (lf 8855464061865049227292) (lf 1187975) (lf 1187975)) (node (lf 169328347856932) (lf 7305586267904576503816) (lf 169328347856932) (lf 169328347856932)) (node (lf 16577847527) (lf 1071965575314260038) (lf 16577847527) (lf 16577847527)) (lf 3252619)) (node (node (lf 47830433718291) (lf 1035933479491911732) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235326147) (lf 666609712812425228) (lf 15235326147) (lf 15235326147)) (lf 202317723713616) (lf 98965106819124)) (node (node (lf 12013838499) (lf 1080990366620844134) (lf 12013838499) (lf 12013838499)) (node (lf 7449731147) (lf 828752501322055700) (lf 7449731147) (lf 7449731147)) (lf 3318163) (lf 1117018061242564708))) (node (node (node (lf 10000375941) (lf 8486313007608072929308) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 8486529217773582450784) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332689952801) (lf 999906875724562464) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)) (node (node (lf 2214731789) (lf 100067101442092) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 909801896485847048) (lf 101717107957911) (lf 101717107957911)) (lf 1974501) (lf 12886007819)) (node (node (lf 18143619768341) (lf 1116991671688069172) (lf 18143619768341) (lf 18143619768341)) (node (lf 47834058006599) (lf 7674521151578461880332) (lf 47834058006599) (lf 47834058006599)) (lf 811059) (lf 126456051843083)) (node (node (lf 10773348923200854310916) (lf 128655746220108) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750412361) (lf 8191237155624174780436) (lf 53331750412361) (lf 53331750412361)) (lf 3293453) (lf 774702703892070424))) (node (node (node (lf 1122313) (lf 1008911880117026844) (lf 1122313) (lf 1122313)) (node (lf 62125695672337) (lf 5534653800828964536328) (lf 62125695672337) (lf 62125695672337)) (node (lf 15772459235) (lf 882806693175001126) (lf 15772459235) (lf 15772459235)) (lf 3359063)) (node (node (lf 1204243) (lf 1008900880974020652) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 8191102041038283653128) (lf 12953526453) (lf 12953526453)) (lf 1071986469458493610) (lf 1026904286984699928)) (node (node (lf 1286173) (lf 117660630564950) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 828755799320117260) (lf 40136939708425) (lf 40136939708425)) (lf 16577781975) (lf 136352327729163)) (node (node (lf 161630826807302) (lf 1053968769527660646) (lf 161630826807302) (lf 161630826807302)) (node (lf 131955422773392) (lf 828752501456273430) (lf 131955422773392) (lf 131955422773392)) (lf 3277079) (lf 100065759264792)))) (node (node (node (node (lf 1138821) (lf 1080947480969445400) (lf 1138821) (lf 1138821)) (node (lf 1351817) (lf 1035951066443415624) (lf 1351817) (lf 1351817)) (node (lf 1843415) (lf 8191246163922941165590) (lf 1843415) (lf 1843415)) (lf 3260711)) (node (node (lf 81000833945388945089052676) (lf 8412679153700431380508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855301943827497320592) (lf 7453151213295266594824) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1892455) (lf 7305793455477668479024) (lf 1892455) (lf 1892455)) (lf 3162479)) (node (node (lf 12147925139) (lf 100067638345780) (lf 12147925139) (lf 12147925139)) (node (lf 1153027620096901296) (lf 8191237149027105013768) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 132507192090831) (lf 94567060308012)) (node (node (lf 53328528744465) (lf 1026938374999277654) (lf 53328528744465) (lf 53328528744465)) (node (lf 5436448837) (lf 6272586620770541846548) (lf 5436448837) (lf 5436448837)) (lf 17249018081) (lf 1080981567373705302))) (node (node (node (lf 2483101701) (lf 8264916049926136627228) (lf 2483101701) (lf 2483101701)) (node (lf 1053937981793255562) (lf 1035953265466703948) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1826911) (lf 936839987327189024) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 1302667) (lf 9150620974244193681436) (lf 1302667) (lf 1302667)) (node (lf 103916265447603) (lf 8781325793804024987656) (lf 103916265447603) (lf 103916265447603)) (node (lf 15503777959) (lf 1071971072872398928) (lf 15503777959) (lf 15503777959)) (lf 3449251)) (node (node (lf 1252047976952643590) (lf 98961147363380) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1017924579749298371) (lf 6493920523659648335884) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 17248952559) (lf 1008905279020367883)) (node (node (lf 15235080355) (lf 12885524552) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 7305658332095684329492) (lf 14027448523) (lf 14027448523)) (lf 3514795) (lf 1080992562758418538))) (node (node (node (lf 13221666949) (lf 100066027700252) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 8634112177562782056544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 17248821471) (lf 828753601907441700) (lf 17248821471) (lf 17248821471)) (lf 3457353)) (node (node (lf 3288473609) (lf 1026920782142144556) (lf 3288473609) (lf 3288473609)) (node (lf 1107986675685277846) (lf 6272631650169745866760) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1925227) (lf 123154362793995)) (node (node (lf 1261025489527668744) (lf 8412724202890844700724) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98530627489893313900199942) (lf 7305604284502109274124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023603) (lf 136351656640523)) (node (node (lf 125905692565667) (lf 1026938375670366294) (lf 125905692565667) (lf 125905692565667)) (node (lf 62127843418185) (lf 8191291198819703324692) (lf 62127843418185) (lf 62127843418185)) (lf 3244303) (lf 8855211858086892765208))) (node (node (node (lf 9740205138888510980100) (lf 1080969474155085852) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 167133284016144) (lf 6272523563778688778248) (lf 167133284016144) (lf 167133284016144)) (node (lf 15504007363) (lf 999900283486847014) (lf 15504007363) (lf 15504007363)) (lf 3342687)) (node (node (lf 3422740499) (lf 1008900880974053420) (lf 3422740499) (lf 3422740499)) (node (lf 16711622837) (lf 7674611221371986198536) (lf 16711622837) (lf 16711622837)) (lf 15906726117) (lf 1116976279800709144)) (node (node (lf 1946378261) (lf 128655746842730) (lf 1946378261) (lf 1946378261)) (node (lf 1477220814650114056) (lf 891813890684928012) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 2039929) (lf 117653516124167)) (node (node (lf 12282355879) (lf 1117021363334217834) (lf 12282355879) (lf 12282355879)) (node (lf 5839151171) (lf 7305658333195195957270) (lf 5839151171) (lf 5839151171)) (lf 3490073) (lf 963875883574804504))))) (node (node (node (node (node (lf 286725) (lf 1116998270905679896) (lf 286725) (lf 286725)) (node (lf 12416589991) (lf 126450682921032) (lf 12416589991) (lf 12416589991)) (node (lf 47834326425623) (lf 7674638250666331865110) (lf 47834326425623) (lf 47834326425623)) (lf 3178785)) (node (node (lf 1138699) (lf 1026906483658915868) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 7674476113383164837896) (lf 16174686383) (lf 16174686383)) (node (lf 1876069) (lf 7674737338654227218470) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 10403111059) (lf 8486466138791496826924) (lf 10403111059) (lf 10403111059)) (node (lf 172626681348122) (lf 8191147077034557440008) (lf 172626681348122) (lf 172626681348122)) (lf 1080994218402152620) (lf 1008892084880637959)) (node (node (lf 103914386186381) (lf 125356540198984) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291179273090748661770) (lf 7674737324360576057356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17249018103) (lf 136348502523976))) (node (node (node (lf 1335431) (lf 8486511163792654336024) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 1053968763756265544) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 2039961) (lf 936833390257373210) (lf 2039961) (lf 2039961)) (lf 3244331)) (node (node (lf 702640716170477700) (lf 8412724189696705167388) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12148170915) (lf 675614713043927048) (lf 12148170915) (lf 12148170915)) (node (lf 13208400242012121219142) (lf 909834889216999492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408241)) (node (node (lf 10268876933) (lf 1080963978207559732) (lf 10268876933) (lf 10268876933)) (node (lf 1597507) (lf 8781541966586139164680) (lf 1597507) (lf 1597507)) (lf 1080995317913796782) (lf 1080958477897957420)) (node (node (lf 1297089471455625232) (lf 1080987068085960800) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1695823) (lf 765693303332274196) (lf 1695823) (lf 1695823)) (lf 1157561459784024256) (lf 1035951066443415563))) (node (node (node (lf 2483200005) (lf 819754098697338908) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 1117021358502264908) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101321423) (lf 108863999754272) (lf 15101321423) (lf 15101321423)) (lf 3350935)) (node (node (lf 1695879) (lf 810742495758942252) (lf 1695879) (lf 1695879)) (node (lf 103915996881045) (lf 738665108095631368) (lf 103915996881045) (lf 103915996881045)) (lf 135805189808295) (lf 3416479)) (node (node (lf 118209782210711) (lf 1080962874132201524) (lf 118209782210711) (lf 118209782210711)) (node (lf 11953832472922519257092) (lf 7674512144379207122956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 17248952529) (lf 12214919240)) (node (node (lf 55528357404707) (lf 128655746220104) (lf 55528357404707) (lf 55528357404707)) (node (lf 14966972619) (lf 7674638249566820237332) (lf 14966972619) (lf 14966972619)) (lf 3260681) (lf 7895909108658213191704))) (node (node (node (lf 188423) (lf 1035927980323160092) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 8855473108646722584676) (lf 11879702699) (lf 11879702699)) (node (lf 7181475939) (lf 936849888569327652) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 9731940489) (lf 1008911881190768684) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 8781388844198808289288) (lf 12416639157) (lf 12416639157)) (lf 1630361895557480490) (lf 105563317919768)) (node (node (lf 12416393353) (lf 8634103146174271488052) (lf 12416393353) (lf 12416393353)) (node (lf 127008023044291) (lf 101164465258508) (lf 127008023044291) (lf 127008023044291)) (lf 8121147495) (lf 12885524491)) (node (node (lf 12148056197) (lf 1026943873228505184) (lf 12148056197) (lf 12148056197)) (node (lf 101553310987325458780586000) (lf 747680004065984534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195157) (lf 810731500911099928)))) (node (node (node (node (lf 286731) (lf 1053925882802536472) (lf 286731) (lf 286731)) (node (lf 1515687) (lf 1008923970718318664) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 999900282413105174) (lf 14967038151) (lf 14967038151)) (lf 3178789)) (node (node (lf 614411) (lf 1116978477548503068) (lf 614411) (lf 614411)) (node (lf 16174686381) (lf 666607513789169672) (lf 16174686381) (lf 16174686381)) (node (lf 1603336999258325028) (lf 936849888971980842) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231)) (node (node (lf 1220629) (lf 9150593961442522431532) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 909828288926007304) (lf 12685058221) (lf 12685058221)) (lf 7584211047) (lf 1035913685262712860)) (node (node (lf 103364630364300) (lf 123157516910668) (lf 103364630364300) (lf 103364630364300)) (node (lf 15772246211) (lf 828744804740546580) (lf 15772246211) (lf 15772246211)) (lf 2105581) (lf 125351037075467))) (node (node (node (lf 1597579) (lf 9150638986443679940632) (lf 1597579) (lf 1597579)) (node (lf 96218878664867) (lf 1035945568885194828) (lf 96218878664867) (lf 96218878664867)) (node (lf 1818778) (lf 891813891624452122) (lf 1818778) (lf 1818778)) (lf 3211569)) (node (node (lf 647179) (lf 9150593952646429409308) (lf 647179) (lf 647179)) (node (lf 819754100241744018) (lf 6493929528659879837704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16040911075) (lf 909835988728627270) (lf 16040911075) (lf 16040911075)) (lf 3506545)) (node (node (lf 12147990677) (lf 963875885453852724) (lf 12147990677) (lf 12147990677)) (node (lf 5033746499) (lf 8781650052977196253192) (lf 5033746499) (lf 5033746499)) (lf 1076488969238724782) (lf 105565196288011)) (node (node (lf 3422871587) (lf 1080989267109216356) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 891794094777696276) (lf 7449747535) (lf 7449747535)) (lf 3219847) (lf 1117015862219309152))) (node (node (node (lf 10000343173) (lf 7896017197248293535772) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059301) (lf 9150593984532266614870) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008928926440472734) (lf 130854232637472) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342661)) (node (node (lf 7600842271574581133446) (lf 8855247897879028072492) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846776247694688404) (lf 101164196823048) (lf 846776247694688404) (lf 846776247694688404)) (lf 16712081639) (lf 83571943604235)) (node (node (lf 7896026205551489900678) (lf 1035926877187440692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1630279) (lf 828744804203675660) (lf 1630279) (lf 1630279)) (lf 974947) (lf 123157516910603)) (node (node (lf 55528357404677) (lf 123158187999308) (lf 55528357404677) (lf 55528357404677)) (node (lf 16040845519) (lf 999900282278887444) (lf 16040845519) (lf 16040845519)) (lf 3195149) (lf 9150287705672744402968))) (node (node (node (lf 1237127) (lf 105563585839132) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 9150666050922397696102) (lf 16040452267) (lf 16040452267)) (node (lf 6913024067) (lf 828755801064947750) (lf 6913024067) (lf 6913024067)) (lf 3244369)) (node (node (lf 14026940553) (lf 1116998272247857196) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184567) (lf 7305658325498614562824) (lf 136902151184567) (lf 136902151184567)) (lf 131407411765419) (lf 83571944030232)) (node (node (lf 10671595675) (lf 9150639001836842729524) (lf 10671595675) (lf 10671595675)) (node (lf 1035945575865442438) (lf 828753600296828940) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7986798679) (lf 123158187999243)) (node (node (lf 125906229436549) (lf 1053967670016032868) (lf 125906229436549) (lf 125906229436549)) (node (lf 132506252353743) (lf 891795194289324054) (lf 132506252353743) (lf 132506252353743)) (lf 3162391) (lf 8855247886883911794712)))) (node (node (node (node (lf 548899) (lf 1008889885857775640) (lf 548899) (lf 548899)) (node (lf 1450149) (lf 1080981565829988424) (lf 1450149) (lf 1450149)) (node (lf 16577650839) (lf 8191237156723686408214) (lf 16577650839) (lf 16577650839)) (lf 3162407)) (node (node (lf 1663115) (lf 1053928081825824796) (lf 1663115) (lf 1663115)) (node (lf 16174817457) (lf 828743704423596040) (lf 16174817457) (lf 16174817457)) (node (lf 15906676901) (lf 891813893100847152) (lf 15906676901) (lf 15906676901)) (lf 3391851)) (node (node (lf 10268876947) (lf 8855491092258906521644) (lf 10268876947) (lf 10268876947)) (node (lf 106115557171377) (lf 7305793433487435923464) (lf 106115557171377) (lf 106115557171377)) (lf 61030076833871) (lf 810742494416699403)) (node (node (lf 14966579355) (lf 131953610063948) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 8191029990041315360788) (lf 44535388921869) (lf 44535388921869)) (lf 909407) (lf 136347495530507))) (node (node (node (lf 7158066364012550996100) (lf 864785696924467228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1053965465221333068) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794653) (lf 101166210138144) (lf 794653) (lf 794653)) (lf 3375413)) (node (node (lf 1302673) (lf 9150611967044938924060) (lf 1302673) (lf 1302673)) (node (lf 169328347856916) (lf 7453160220494521352200) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040911047) (lf 936859785516154954) (lf 16040911047) (lf 16040911047)) (lf 3375481)) (node (node (lf 1252013892092182534) (lf 1053947878001426484) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 13624729795) (lf 6051198665889813790732) (lf 13624729795) (lf 13624729795)) (lf 202317723713584) (lf 98961147199499)) (node (node (lf 15235063971) (lf 1117019163639873638) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 7305649324896429572116) (lf 6375989319) (lf 6375989319)) (lf 3326211) (lf 1080990363466727526))) (node (node (node (lf 11074117765) (lf 8855247889082935050268) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 8634103170363527299168) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223393) (lf 1071964470836232224) (lf 6510223393) (lf 6510223393)) (lf 3260743)) (node (node (lf 3288473613) (lf 100067101474860) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 936823494652723208) (lf 101717107859607) (lf 101717107859607)) (lf 2040037) (lf 9060286475)) (node (node (lf 13745439023113) (lf 8486466143189543338036) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630151028807) (lf 6051225687487578062860) (lf 56630151028807) (lf 56630151028807)) (lf 679987) (lf 131953610252400)) (node (node (lf 11611185315) (lf 131954281152588) (lf 11611185315) (lf 11611185315)) (node (lf 62127843434569) (lf 7453376399873705295892) (lf 62127843434569) (lf 62127843434569)) (lf 3326221) (lf 7895981166252251250712))) (node (node (node (lf 40133852274697) (lf 1026926278626541596) (lf 40133852274697) (lf 40133852274697)) (node (lf 167129056116752) (lf 5682227753418909384712) (lf 167129056116752) (lf 167129056116752)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635)) (lf 3178845)) (node (node (lf 1543675923) (lf 1035922479140896812) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 6494019600652427411464) (lf 106115288703129) (lf 106115288703129)) (lf 1062978719843958954) (lf 1035911486239457304)) (node (node (lf 18143888236565) (lf 123158188703840) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453641) (lf 828759097855049740) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943) (lf 136352327884920)) (node (node (lf 1324114368157466630) (lf 1080990367291932774) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1080987069898670224) (lf 7674584207470803320854) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293463) (lf 1116992773347541016)))) (node (node (node (node (lf 1204357) (lf 1116976278525280280) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 1053965465221333064) (lf 12416589961) (lf 12416589961)) (node (lf 2040023) (lf 738675003700281370) (lf 2040023) (lf 2040023)) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 8486466129995403804700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 7674512142180183867400) (lf 1466419) (lf 1466419)) (node (lf 61029808365607) (lf 7674728336952530599984) (lf 61029808365607) (lf 61029808365607)) (lf 3285391)) (node (node (lf 86321931657349) (lf 963870387895713844) (lf 86321931657349) (lf 86321931657349)) (node (lf 140750441906360) (lf 8781532959386884407304) (lf 140750441906360) (lf 140750441906360)) (lf 132507192090799) (lf 963864887317676076)) (node (node (lf 1297054836503805968) (lf 1035945574254035030) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 44535388872717) (lf 7305604288900155785236) (lf 44535388872717) (lf 44535388872717)) (lf 17249018049) (lf 1117010364392734806))) (node (node (node (lf 4630585349) (lf 8412490002516081475612) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1053967664244621388) (lf 1417261) (lf 1417261)) (node (lf 6510338135) (lf 891806189405683744) (lf 6510338135) (lf 6510338135)) (lf 3359035)) (node (node (lf 1433739) (lf 8855491083462813499420) (lf 1433739) (lf 1433739)) (node (lf 101716973740181) (lf 693629111553441800) (lf 101716973740181) (lf 101716973740181)) (node (lf 131407143526567) (lf 7674737355146901635140) (lf 131407143526567) (lf 131407143526567)) (lf 3473785)) (node (node (lf 100615582834835) (lf 963869282075738164) (lf 100615582834835) (lf 100615582834835)) (node (lf 1613893) (lf 828743704692031500) (lf 1613893) (lf 1613893)) (lf 16175194321) (lf 1026919677798285323)) (node (node (lf 12013887651) (lf 117660629778504) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 7674593213570546450452) (lf 14027448519) (lf 14027448519)) (lf 3383707) (lf 6346382606463792283672))) (node (node (node (lf 13221798021) (lf 100066027733020) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 9150621011627589025888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 17248821457) (lf 7305658340891777351716) (lf 17248821457) (lf 17248821457)) (lf 3490121)) (node (node (lf 5435957257) (lf 1080963977670688812) (lf 5435957257) (lf 5435957257)) (node (lf 9076626847213796245654) (lf 6493992579054663139336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61030076604459) (lf 126452897726475)) (node (node (lf 10268893321) (lf 8486511179185817124916) (lf 10268893321) (lf 10268893321)) (node (lf 98531217785703672605851654) (lf 7674539165976971395084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763) (lf 12886007880)) (node (node (lf 125906229436579) (lf 1035945574925123670) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192781) (lf 8781587009179482718228) (lf 62128917192781) (lf 62128917192781)) (lf 3260687) (lf 9150359763266782461976))) (node (node (node (lf 9740205143287027277830) (lf 1116998271174115356) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702701) (lf 6493884492663606050824) (lf 11879702701) (lf 11879702701)) (node (lf 15504007331) (lf 1071957877524906022) (lf 15504007331) (lf 15504007331)) (lf 3440993)) (node (node (lf 5570224147) (lf 1026915279751970860) (lf 5570224147) (lf 5570224147)) (node (lf 12953526425) (lf 828759097586614280) (lf 12953526425) (lf 12953526425)) (lf 15906726061) (lf 810733704162213916)) (node (node (lf 18143888187405) (lf 131954281726064) (lf 18143888187405) (lf 18143888187405)) (node (lf 1477224663142154248) (lf 909828289194442764) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 25233924214) (lf 117656804573256)) (node (node (lf 15503646887) (lf 1117024661869101168) (lf 15503646887) (lf 15503646887)) (node (lf 5839151123) (lf 7674593214670058078230) (lf 5839151123) (lf 5839151123)) (lf 3162395) (lf 1008911879848591384))))))
set_option maxRecDepth 524288 in
private def p26244 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee032807a83eb01a40fa409f8112027a116c08d045905b6045816c86c301ac1b0435f80d60d7a04dc08901350e1e047838686bb01ac1ae436580d60d921b1c06b06c507e603481f8827b019c09e413980ce04e209dc06702750e160478384813b022404e4389811e0e22348c6bd0d2117ee35e85fa8d0f1af434346698d8e19a2314c6c70c5116c635a85b08c271ad430945e98d6a17a2340c6c31af916a636185a88cc31b0c34e46498d86198231ec6490c79197e340865e8d271ab434d468d8d5a1a4a32ec6ad0cb91a2635686888ab31b2c2ac467d8d961a5233dc6cb0d19191e32386a28cf3191c33e46738c8e19ca327c6470c9d19de33d86a08c2b19ec30a464b8d3e19e2306c69f0c1916b636285ac8c231b1432545b78d8a18422acc6b10ab110ee33b843a803316dc00c45b18b6200622d6c5ad003116a62d480189acb036c0328d649a1701a46854db381f604de0338136849f025412740ab812202aa1c8c097072108060388200847b025411e4237812a08da11cc095047108ee04a823a99a30254668436b80e60daa0a4c06f0291053e037814e82a301bc0a840a5812202920a6c06f0299052e037814a82e7024c0b9436d80e60db21b7c07306dd0da6039836899c30cdc6704cc980e233226d8c5c30bcf1b142f381149acb359403c4daf890200da6d6c5a70b2918ae356862a9b5701540534d4f81ba353a6d4c30b04b9369e07082769b4b013407380a69a7b12641a64371812234f2191c07306e10c6e19185910635199e32386668bff1b0c2ff4d239a1608ac6914d5f81ae342c1218d5e8c3f022406b82470086026a2d9c0190b66187a6d1c0f702aa04da6d0c093032e3662042c06d0109341609f810c99af014c66b40b1816214cc6824d9f848e035c68441f780d207da2efc5df0161367611f8d9b809a039c6944d9981e20f040674d979a8a027a6cac285019d0a1e14380ce8bd71a7c2f54d938a660fa26c8c6510b81361e032808f0b72361a6c6c4d107e936061978d809a5f34bc0584d318ca6198e36286628bb3019405885d90d86170403e80071af119560588d310271177605885d90bba1b0c35a85c10caa36341ae4d8f86f20f9a6c5c08b1b153636004807c9b1703ec6a84d87875201941978d869b1301946c3c37706bd178e2f180b09b0b02c42ec86c30b8201f26c1c06502b204e26c0c4df0711337e22a8cde9aff17143374d7d8bb202c2682cd0504f935ee2a583f89af334340fb4d77825e100a359c6c70d6615626afc09b1abe187a6b8c0651ae135d62e286309ae7036c03fc06500fd35c601e80789adf05646b6c0db1a3534e60328d249a37019469c867b0c3e07d400980071a3534e603285c90bee34e2697cd2f03f135ae06683f89ad301bc0cc84110295193635a864c9acf06cc130465b8c8e196a6a2cd450161176e2ed80b099bf02c41f68cdf0bb135966a9819e9ac717142e846418d8e19026b0c6730c8e175a6afc67b0ba916d62da86728b6719ec2d94d1d9a3a069235dc6bd0d7517862f080b09abb0a8415b4d5b843609926acc2a10569355e10782e29aab0f0c0674675816e02f433a46238d86188a30dc6b50c35354e30585c58d6a17126a7c0691a9d354603380b11a6204f231fc6cb0c7d353e01d80788b9f1b142e74d079a0e09e2054c091015134fe0468069035a34fc1168d4d8c32189636286249a5f34bc30d40a981d602a26a5c0691a7d35260bc8d47816202746a2c5d90d861732695c0d7048e09e248ac84110aa073445846178a1a24522dcc65b0b6b02c42dc85e28b57185c30f85ab0b6a170432c8d2a9a8717740584d2b9a5601f26a0c6b50ca934fe0d681f69a7b08fc0544d3b865e10241b24d3980f2001409b4d37813609dc317c5cf0d8a18ba69ac097077a033a699cd31016134b669680b08be71ad42f94d318be634be35a85dc9a5b177c67381368c6b16d431a4d2b80120d7a694c091015117be36185ee9a4f019c01e80db02b2349603c86ab81621aac2e046058d3e1812691cced04ed029e04880a69a2f345c30b4d218d86185a300c6c50c01194636186509a3f181c0d04d1d81621aac30345af8162176c2d7860102d917d62fa869f0c39346e09b80791a3317bc68bc6c30b8134563048d138d8a179a688c5b50c3d1a5e36386969a1f038c0cf4d0d8c3e02c42da85e09a1706b40fa4d0984ee341e0588d058c5a1aae36185d88ceb015405245bb8b761aaa0dec6750c7d06ee0dd81bd0ac11b261a78463099116fe2df86c89a07159c2bf4d01854233fe2c182b719fb1ae431cc6c70c7116fe2df86b70b0533ee15282ca99f310040c54cf7819a113a67ac10f056d33ce2b28582998706dc01b46758d9618da2fec50f06b2330a2dec5bd0bf90a6e365867485130a6c14480ce8d4b166429a86c90d961a921fdc6bb0d7a19fa1f8c3f101760fea127c1b3049e08da678c419021933be18482c899db185c361862c99d70c2c2ca4ce98cae339e34f85f499cb0dac258c4b109761582671c0c1018e00da0dbc1b5036e1582670c073078a0da266fc6c30cd53376135852c99b70efc66cc07306620daa66bc06d01de02120efc1ef03be00da66ac3130b29334e186859499a306e411b4ccf8b02122c666c6b90d0b1b1c3424ccb8d961b22664c1b904da0802663c3dd07c228ea662c35906f5) (q (ReplayFast.packedGroup 6 0xd645864f0789b21e72782c37706f23292781c5c10ca20d72780ce0501393bfe28285949dfb1bcc1f086f89bff0ca46ff4eef8f2238f2771c0c701863b8c7774ef99dea3be454b806f00da3bee0aa8ab09df301bc77a8ef780da2b3a77acef502b2056c5c74ef59756055c5f54ef383ee17d409e4ef19572055454f4eef8b1a3bac65d4eed82b23132775c0c71dd302d41f94ee79b7e0fe25d9c15702b22eca772c06f00da2aec56c815515413b8e20f844e9dc305640ad8b949dbf1bdc37583590de13b76037806d181a2c440ac8c4a9d3b031c05a8e9c8013171c32b837706ba002403d45ab8b5607da76dc1951db310540af814a9daf06a40fb4ed5809a039c042464d87520e4c1c283470c9a1992769cce306d53b461e6836a9d9f02ec05c852e8c4f03e40bd816c8357010c0d582450b62189c1164ecd81ae350a765c0fb02793b2619d85609a7f060c3dc46478946023c26f81ad0d6a07dc69f862104ea191c28c4e919d221462763c34b00b6126a33ec1850f7113ae1e484eb06760e4231bc67d0c6d3b1635c868509113b0e2bc856099d7169467542b98aaa0ae2760c46709113afe1a184889bc7164c0c78de30319093e23a8dcb049e13c23d3c50d08ce1e9c2704ebd855204741674ebb8a1611b42704eb980b202aa6eac097012a375275bc31d1d6b09cc29b4eb3995a2c541ba8cb49d632bac63a837518ed3abe34386a89d5b119c24587918f221a2a755c1e104b53aa60f082d09a2f345c03e4ea7848e2dd2752c3dd0a693a8e26b85069d4310f474fc097012610c274ec53f07f13a6e27b84f909f614b274cc6b90c72357274bc6890c753a56048809303213a4e1868e889d2319dc2f04ba7974605e459b4b658d7218e46ac4b5b812a2d6c5b2817902f62e9a5b2cb5b0122025459d817716c912be2578560984716ec29a4b9d84560c1c27186930c892d6e048809501262d6c611817f17393a3e233848a9d1b025c04984329d170c340c74e898122024c0c74b5f82fe05dc5af4e87861638422a9c54f0aa61032742c1bf03821582741c08d0bc13a060548313014d39fe03481a90b5139f61da832f09460d9273dc0fb0ca939e604783b30d0139de06b80e114f139d6074824d1a5139ce26e82389ce30f341b74e6f8a9639b61df83f49cd706cc11b4e6981f6019c2ed8d431aa216b430d835b03ed014602880849ccf119c6674e658922398e66685809cc3119c2474e5f872e0e4c5a04e5d8a6e396e2dd86be9cb3119423689ac9bfb37f41ae40198cce006272bc039072e027272acd810ba135266a481389ca703dc07d8b329ca316b42e1465580ce1952727c05f006d393623e8e4b8aee1582724c0bb017214aa723c1ab048208b20a8c195020e0542722c40f1c870f2c1b74e15878a3852699cb97081e2e4a09dcd330275390615283110595095e12b80e91a5138fe1e78cdc9c7b11942454e3b82420b2a71cc1e1059138762cf85948f73040c0b9424f84de093a388ce1d0e22108c3dc4e3789f6165270ac33706d51e9e24486870d311e4631e82b48e831ae467947118f2233cc35c8e150f4e190421c87410e2138d617b82d09c6707a41664e318af2106a717c57905b938b614b831a9c5716842ca4e29861216523b8c2a50599139628684e48eab11d427847418116023418382a10eaa1d043b882e50622169418f4e278b460a5c1924e258d72160a711c5a30b29388609684029c3f11e423b80369c3b38543d34e1b825e0b3a70cc2a1060d385e0d982389c1f023c0468e0e9c2b10d43c84e138d761a62708c28b0639383e23384e69c1b01a432c8d411a22350c00781f69c170cc41b44e0981d6381e02c80a69c0b173c3294b7981be034c06e8b7899d30d7c6c8807c8d37019c204869b19d204f2701c5ef0b99380623d84f09bff00fc1ba835f1bfb364403d444b889610b26fdc195020e05ca6e6c09b1b9a06826fcc10b02e537de06c8045073e027a6e5c4fd1b9537d602c8d289b5f120c6d74df3867215826f8c3110591345e68b81f6961f088c5874def82c235a26f6c415029937ae0d48d711a2e07d26f4c2a5059132e61e58322995f0ebc1d58cb9195e12dc1b54de782f2067a6f2c3ad0d01378e02a8d28862f0c5c2ca4de180720de41cf807b1ac7358c04e4ddf8036029a6eec61b1a15376e069803900f1376606683f29baf14b42958dd588f613da6e9c32906b9147628e80ce9ba3052c01983689b9f068404e8dcd8b9e18226e5c47509ed37262f485d09b8f354c0d04dc5873e02726e1c3bf06d137061df83f29b7f151c2a185949b7b00d41a64dbb881204f268fc6811a3d36e601881f09b6f06dc0f84db58b8a01f26d9c3cd19b136c60ba81149b3f353c6cbc03b1b610cb619684889b1f13fc12e425f8202052212dc25f0b26096a6c4c175014d361e33583e69b03171403c4d7d807635e66d880789abf13fc1304d499a3201e269dc3350ac1096602b82591a5134de03c8d191b651b1e06b8043048e1b1a697cce50295348e6d88d4e99cb15e416d42e1882a0da216cc2d90aba0b82365c0691a451b1e0448d368d8b02246af46c38112367a35ec0891b2d1ad60348d788d6301a469746ad81aa3522351c07319c91a861d88d868b5701ac2d5469f81be363a34ec08f1b011a6e1d98d3a8d2b0eac6c4407d80ca01f203cc06500f1) (ReplayFast.packedGroup 6 0x1c454981a90362129454886830d6e1264246857f0f6512960d881af0ab112860368071152601bc54580630db61e7c6a18d511a82005407e80ff06ca12942508afe9cfb128c6a18d4106ca00546a84aff8afe156435b45fb884a01b478b8aa08a23031c05a806d08a2084c28885fb07e62a7a573c6571a82339c6a1800d027117ee2288511042617ec036807308a23bac591470f804a006c2d185951c520c34099467f80da1c3c0368e9d04362b9a2fdc5fb0426144433f806d1dd61c3e10d8ae48bf71c3c3ab82130a2217ec06380b500e201b45888aeb07f210a420084051d3a152c5858b1515fe0ca41dc84a301c238341b2470f8426144406380b500e201b40a9816516222bac1fc8e9d0e1e2c526efc40116151b462c286fa8cff14443ab82130da217ee22c867f0bf6057435d806d0b0a1bec0b28ace9b9301c4036840115d91b4606380b50a220fcc368470f894613443874d8b8b0a0e046c4c65f0d811b46036821316562c44200816516360ca402586d11a6f02bc635c221160902be036807115e606a407080af18551b46036808901161b3c5438ac50336060c3684c2b80c62bc62f08d1103e902be038806d15e601bc55c8063015e0d5c1d881f7165218642d680fb0c2710ac5624511842601c40378af10c2610040b28c6b0a220dd460280db1dd6320c60a81a902b235c436785c11a42349c1ab81f68d5b022c3564c0588023bac62945118eae059421484050a2201cc7758c588a2300f43ab80c500e601c403780250036009c06d85111b12152c6df82c3026605d40c48313030a08dc6008bfd1856056469b4c0180e601bc0318d6f16a630143628c009b13036c039806f1836056437d8d710b0a170426a84d10d6e17bc37a86f71b0611942b380fd01fe1562288c0db0eae031c05a807300e201bc1fc8c87183606a40ac86fb1ae21b3c37c85850b821afc69085bb1a4e07dc288853498d72bc41098d8906ea086c0398eeb18d536263098401042636247758c689b13086c5784d4f8cc61862651c4d107f11c3e37b8123086e1c3a309c213018e02d4039861307e62f62309caf1042600a400d83751dd62f4c309834c8e3b01c45df806f172a35bc5d8461380e22efc2438499177200f40d4871d047e0754309863104422f1c06e82768e3b02d400d8d29168e1c741238c8984422f1a38ec4350e392bc610980c7016a2bc41f98bcc98db10045ebcc09171305646224af1880201cc1098eeb0f2732c4394c375195116be0c480a4842701cc03685af04262c347828f0b042601b4037810f02d216bc036807304262c340378c0b02ae3c32109c5af00e601bc10987931839084e1f183db0b5e1ca46c58af102a60f54039821317b62e2400a800501f62e7c2158bd7070a36043324b8980e62e246b8821b176d2e262e085ef026d17ae05a8dde84270f8c1ed85af0e522bc40a980b500e6006c01d80f70f26316c6128b891b1201c40398c89007604542f585c71ae2353c6368213194530960bf8dc88f271e4c78b4b5d96ba30940bd8b6896bb05fc0bb8b5c9b1705945784d3389aa0d322a8c5570aa21032578c79315971d5c21447938e520de42d7807300de1e4c565840115b7304c0ac8c5095971e4c39485af00de2afc0ad81591a652afe039806f17de055c5d7479388423c323a9c5650b311d16202844e8e5301cc2d7806d08ae2b4a391c4db04361274570870383521ad22d7c3e10b5e0f6c3c946d98052006c280834c8b5f0ddc1ea83db07c61d5c06380c300de01b403185af089e2c4c55d842902a6059455080f70db234b22d7c3e307b60f541bb87030a7a16bc391807100da018c57a842b15e2023c19783850cce178a391c72908561c8a394c07300de01b4597841b094615e42ba87528e471014036845715b62b541978e7d1a620e122d7c3e307aa0ddc1b980c7018601bc036842f089e10142d78729156516be202806f00da018c2008723154e2a2c55280f902ee022c2d7472380da362c55f8a8d01ee0554789470386e60ddc1ea83db07c601b43818b0b00da2c740378ab30eae100c0b28429080a1c8c394cd8b15811c9606380291e291c8e036807115da009400d842b16320cbc1c286651a8239f458f853b0b2a0b0c0c281328da70cbc1c2413b80c61b4c09d47039e3a3c641b9837707b61d5c062806d004e16543818313062208dc110821b09a2135479387290b0a1ae434287230e8a115c56647238e4a3c8c39147458482115c56547298e521d140e687b29e4f01b422b8ac69e4b18e415a4703886e1c0a791c46509113a6674c85849e433c845478a7302f22a32790cf2114f205ec55f4f2182fe05dc53b4f1f839a124278cc37306ee01b458584011e313c76014801b1e3712541a64f1980da2c4c1ea83e31df201b40378ab1152e03dc78b84051e253c5e06380c3089d372604e8dc902293c5627d83909e27195436d84210d9d3c3e7828b0c99d3005c0038ce89dc7113c56c47578eae3b8c2138f0e9e230c2c14983249e1f136477e86ea9e1b0f6c3774f0980e63c241bb837917a13c26039806d15360dcc54c4ef980de01b477c475780de163403882d90b1a3b8c3ab8f0906ee0de4039806f181632940ab8f0b88022f2a784cee30f061de41ef84d90f093c1e1a684028eaf1d1c20f858d1dc601cc036874d07c23c1c3ab84cf0ea6))) (q (ReplayFast.packedGroup 6 0x1b46e48ddf075604d40018007080201b40318ad101c62bc209ac06d026a100456880e30b1a0eac036806304722be404686810b9a095416287230a761c942a28b1f1632191c58042c5818e02d403680290036141424b8d2907222b845418b19048a0e5c04f425589f613f43914239818a01b40138255047213ec27e84e90e46023c58c42558a0a140c12a872301122a0a09ac595026a0a6e062806d004a006c01382c302661004189823715f104d614d822102690a6e1d580e503572f6c0d6808d00de01b4012801b026610042ca8ab3030a39a4560413580da10045804019815e11740d88345018a01c40368063004a006c0138af3162205942008b1b00321654161813302ea0c4c0c48237150e2bf402282210d8a2c1200cc0fd068a01b40d880af1622100458d8329083a16340b2806f157201c457980c7016a018c014801b053604bc16280a715ca2a1c02581a901120064594842b07222b1426e84e901f606ac57e401981120ca403183b107361bbc3c58385026a006214dc06d004a006c099829b07fa10ac0c18b2907362a1a1fec0c7016a00a42198de309fe0e4214dc7951d321cd207ec34500e601b407e8b2281ff13bc11e40fd868a01b40398b0d0b1a02bc5928ad301c601bc55a807115de018c222855305361e7c2b28cf30d721adc6658599075e35446a1801301fa03fc30d86b3093e07da14dc06d068a01cc586858d05361d6c3b9806d00e60bac586429b80da0d14039806f156a06c45868165015e2c9456980e30b1a11142528401162e15a42bf86b719960a6c20683fd00da01cc0378ab5026a06c4288806d00e62c942a980e30b320ebc2a8455380e601b4047808b164210ac561455180da01cc0388aef161a018c3408d430c0e15441628ae3009606a42d84551804a006c09981750349129603186cf0df61bc42b48cf30d6e332c14d8599081a0ebc1ff8d2c868b02bc0d8807300e201bc1a2837906ea10742128423094a321c2a1cc1b1ade3162252c07300de116c22f8cb3183a316c0ac86fb0de215a42bf86b90d6e18e414d8551080e165416182b70dc9101e06380b507cb150c1fa4345815e109405781b1080e116c039834508023c146544345836202bc203845b08ba12941a2841d0846100437886fb0ad20f942ca82c31a021b921f2c6fb0ad21b3c06d807300e201bc2a98cbf182a320c1ac835507c9154e2b483770afe1ae435b86850536154c24486f5092e031405a801b004e140428284fd0dde1be469486e304720f745c28c93048a31a2252c07308021236628837718a5101e203840118a9101e039840708023302203c0db068a01c4037841d084a108c20086f10d9e1bec60b8a9d19090f9620384a4868b1004039806f068a0ddc56d434587ca116c60b815918a90576654845b195502be0d8851100de1d5c3d5876d015e1e941ac85670f3215fc35c868502ba0ddc1ba8345084231b4379434580de10040b286f3068a0f9660a815918a50d1606380b5004a006c1fc8dbf09aa0b0c3d0873b026611945ee848c82bb14443ab87ab015e1e942b3857f0d8216f435c86390eda1b740d880c7016a01c4036834502ca1bcc0ae83e506e619fc57983f91b7e0b0c6ae873a8cff0dcc1ab835300da128c33f804b16123a7457f8b2a961306a406380b500da2cb41fc854b161203846154aff80da3a7469b43e58eae1eac3d285670afe1adc6658dc9094616621a2c511015e1e943b681b100e201b457584a3162a3a7458883731bbd02be0d884010a2206c43b68aff018e02d403680af16160dcc6518b10815f14440d8876d15fe1d5c36e806d015e37241a28b1b075613443d483e5099a1c8a5edc2c30b290d1606380b5194502be3ab81b102ca10a4039806f0aea106c28886f30eda2bfc3d584d10b0a1b042de815d099a1eac3d485850d7e16ec06380b507f20ca41b986dd00da1e841a2821b0a7202bc5724aff88020dd41bb80c7016a01cc03784d107f21e4c60a81650de60564602476d97b606c43b6851100e601c40378aff02ca31dc6058d6f188d2bfe78587a109aa1bcc06380b507f23c3457f87a89e171bcc06380b500e601bc78583f91e1a0de456d4f0d80e601bc60d815918b13c2e3ab87ab09a21e942b384650afe1ae43428ebf0f192f760e6872186261c825edc76d0a2201cc0368b1717aa1e841a1878c97ab01cc03680c7016a13541fc87a916462bfe1ee878c8edb10040d8c51100e600a400d81b10eda2f647848aff17671e341a683dd09aa1ea257fc1b100e601b454d876d17b201bc5c98baf02b22b2e784802900360d3421286ef07ba135437c476d80e606c45ed845b0ed912860398b9f175e062c2508b428edb14440d883d3018e02d41fc84d10f4a1d5c3d585670afe1afc32e837b0e3b0cfc20141b183621db477583770e391db60d8837506ee01bc20e876d08b62f342c68bb101b63b842128071177e01bc5ca86f10d9e1bec54ec359080e102c1aa84a58afe1adc25286b48f6736fc1fa476d883a01bc5ee8b9717aa2ecc370c0c7016a00a400d83f5069a132c2128ede8bf734646c144a182f21b820d8c511036210740368a970eda0bac3a641b180da2a842fd8acb00da01c4549806f15162a5c547845b153e3c241d5837301c616342508359080e102c0d886b5011e022c54e842b151906c60368a970b1a) (q (ReplayFast.packedGroup 6 0x19fc1108175160608dc3628afa880f0b1421e840700da01cc5428b1708c22c8c2d2839f0ec90b160b2806d00e610f42fc80a908c22c8c2d283ad01c6086c57181a9058902a622f80a90b2917e625281b08153163c06380b501520fd2057c019087a0c5c03b85f90b1e118427480af080d17e600c831700ee13a4057859508be1b6420485f88db301bc0368ab30d830dcc55c45f9883a0c5c03b801909d202bc2ca85a50ed5154e0368f09153d151e29f852c8537031c05a858f0f6611820d5c0c7016a01bc0368ab306e61ecc55c40af818a01bc0368063004e02bc5598a8b02ca0b0c33f821b094a05d40c48aa9044208dc53a804b155e1b1455640af8436102421e859108c20edc05a801b1d0206ac11080c500da009c54a8adf14fe05942528543046e02ba0d5c5910b2601b407081350a8a2a645418ae102ca0a6c02181aa8a8b030c03680250a860c4c187867f02e62a445398a8d0352012c0448e688a87107438f44e980ee0c5c00c807300e201bc0368aef15d62aac5498aed081205941b98af3080e129410d841d0362088438f813515d1101e06380b50f6501de06380b500e601c4037807709d20de42038c77177a2ff46438c3b02b21ecc0b2807100e6129410d81b104421b8c62f8b71048e31ca203c4e9007e01dc061807300de101c2a1854508a2117c2a380db0aa62f2c60585950bf219fc187867d036214ec617817916f919fe012801b084a04ca2fcc06f00e6302c06d81750a75154e22f807300de154c6b78b928aa70314012801b004e05942ca82c3094a04cc0d8822102ea08dc6004547818a01cc03180250036009c5d78c4702ca165416184a5026606c4110817516d2310c11b86c5187d15160638ee90a8506160c2842e8a8713a41bc807700de01cc2a1453b82b211066e38078880f13a41bc80770a761104039840717b114ee2748379062e031c05a807307ca1e4a220c58d02ca13a41bc80770032031c05a822107ca163c21e807300de018c60d8ca118b211840ac84290d9e1bcc20284410a751446123809e89d301dc18b801900e632945e884e90a2231440398ca517a205940378c13087a056423085a50dcd14460398cbf02ca01bc609848d08aa056437944e9862e01dc039806f182631440ac83d3194a2f440b2837b0b1a128632e86fb0d7e161209dc2c3060503f622186790bf101de1bb8375062e006406380b500de04ec25080770de23b7c2048d8d182901de00c831706ea0ddc1db80c7016a01c4037807709d230545fd83f50a8e14fc0548c1901fa2d42274c077027613a41bb837500320edc18b80710812056436d82210a22320c33f8c9e8a23031c05a807100c60fd429f8c391cfa315a274c375062e01bc6048b8909d1128600c831706ea0ddc250815302ca13a2250c06f1722102425044e982760ddc1ba83170032031c05a807300de1e4c60483f50a8a152c64a413b86ee0dd418b8019080a04ec250c3b7018e02d4037806317a62e441fa85470a9602a45d68bc516820564044853a8277006421e840506ee0dd41db831700e601bc2508c15083a106c2bc8c0501b6056409d44a1818e02d424ac41d07e50c5e20084a10aa6006406380b500de01b418b8153084a10841f9849515162a3c2748a9e892b01bc1bb8b950a8a322218bc5530b1a00a400d8401069a006425083b7018e02d4038806f00c60c5c24a837709aa0fd45ca8bbf08121b6c3cf86f10f3a161403b86bf1cfa308a24ac5530b1a0c5c214806d0802128400c843d00de2a2c20484950b42144423044958f16031c05a806d07ea1e741ee8a9e862f006c014834d092a12642a9858d00da10042508019087a031c06280b500e601bc20e841b07e615d42bc86d906060c5c26a852d0e462a7c54a8aa30d8214cc3db4723876e01c41bb8bbf17722f1c5ef81a901ba1b9625186df0d691b6600c843d00e601bc014801b08361574200834d0932030c01282cf062205cc21746c180e201b454984a3154519fe06e8c2b0026354218bc319062d16d62da83ea8943006403984a108022f6433f8455175d19fe039806d15360eb40378b930052006c5d78159069a2b2c24c86dd1a4e2eda323c1a903e916f628784a689433bac200807300da0d1422f859508a2030c05a806f004a006c54d8b93175e05647408425094205cc0368073153601bc5c9815901b601c45de80c5004e05d418981a1046e182c6ee8bc08b5f36241bd45538aa60064039806f08022f2c5c783b708122eac0378b8f00da2a5c06380b500c605640b486cf0de214ec20e8d7b1785154e039806d0802154654b8bcb06ee2f322a2c3b700c6102436d853b81ba1a0432a85c1000a01e2288c06d00e22a4c0398a9b0052006c29f834d1546132c251879a89d311542048798894b009400d830f062604ca24fc1ad0d6910360e682bb07fb3a5c2484345818e02d436c83f4858b018c0fa86d51a1909560b98ac2815302d400d8e81015208e62818594836302d400d85ae826b03140368027047e08dc09a8a7b048229f209ac243048e2b72057c24515ed0066057806d068a006422d8b1315b201b409a8221160d04d6070806d00e22bd40398b25018e02d400d83f51b7e14fc7408b2f15120ee407ec4a301121ac200cc345036201b407e801916560dcc2008b1c803306c4057834501fa117400c8373084a) (ReplayFast.packedGroup 6 0x6c2f3834d084a10842fc8ad70bd62c142f280e1150e34a40538313031a10ac59583b708123c4a2fcc0770bf21e343c58409042517e61ed83dd0f321ea41ac84cb0f49179602080f715ae05fc08a85e50bde17fc2e4816d0c262caa2fbc0e10ca904d62f381348bdb022c044808d018a030c0368025004e0a6c53b8a7d046e0c4c0b9429b816a006c740413580ee151403685eb026a057414d80e102a6006407b80630bee09340d385ed05fe1b522fbc29b01c2054c07b80c300da009409b85f30c16067c0ba817702e62b122f6c60b0c0e17cc3408355027117ae110815c8a8b15142f3c4251dd5151e044808f16e5151603b8019007605740a9842504f2036c2a28079007603dc2a34545843603dc2a280db06ee031c0618b6d1ae217042f785c91b061d145c5454581b600ec03c817f0a8909e61ba8377007603dc039807100c6123461e827916d60224069821b186a06a42f38d7106a2394213cc279043630d213cc071187a00ec13c45e781a635c42e085ef0271154e21b855282bb00640878ef902b9152e20e84250de105760ae806d0a962c4403b83ab003201bc55880f7021e05a456786cf01c6179c2f981368bcf018c6a1454b818e02d41f9841d00da01bc0ae8ab100ee006408781690de2102422d8b128a770d1406380b500360fcc1fa8e811c5505760ae80db01ba310406380b50a76152c1fa453b80e601dc1bb879302ba034c5c0801900de303407b807118f600ec10b8c6704f306a405a802900360d34694853b090e08fc2f6861503a9057600c803b00f2057413c801900de17042f7807706ee018c6258da3181909e606380b5068a0fcc2e3860d003201bc228845f08b6165413c8beb034205fc0bb8b4f058a2f8213cc0190b8217bc03b80f704f231342e4c409027109e600c85c10bde018c6d1415d8b8217bc03b837706ea00640378c0901ee09e40ae8c450812360a13cc07706ea01c463a83771952172431a85c10cc2348406380c5016a01cc036802707f23a74298854b1d6632541dc84a304f2352c28c823f1ce632322dac0f70aa7179c2f845478b86344c29dc0b5003636c4053452f848e026a12ac0190277043c201407780e6095462380770442310a052c0b5003634a203bc01900e6095403b80c3004a14bc0ba813b003201dc12a80a50a5f01cc0378bef01ee043c55f80711b3e30ea12ac2550a5e14ec03b801902b600ec039807100de151c6438c1b194203dc691454780ee00640ad80db00760934220453b8a5e01dc06d8019007601cc0378547049a088429d8c0a849b114412645478a5e095403b801900de01cc60d80f702b6036c6be454581ee056c6cb452f803205fc0ba8073016a01bc00d852f014e2d4a297c175003205fc03980b500e2006c29780a716e114be00c807702b635b2274c24d0e1112962e7809a87ab036c29d42c5818600940c3817284ab031c05a83f300ee00640ad80db007609546c0860a84ab114403b801902b6036c0618073004a06840ba80a5027705cc5ae40a988be1652052c1750bd501de039806d003202d400d807715a6029409d8b2304aa03545428e8101510956228806d00e601bc55a8155058904ee228806d00e601bc55a80f702aa04e42f9860b016a006c071813a814b01b4039806f156a006403b8ad301ee055409c85f30c163bac59180e3049a06840ba817f014a2a12126c45504250296071806d00e601bc55a80f702aa04e42fb863519ce018c1268afb014a0f841eb86dd0bbd0936071806d00e601bc55a80f702aa04e42f9860b01860094046865507aa09540d040a5816a006c052823f00e601b41268b0301c209e2203c17f01aa027218bc1150bd2180a03bc06d00e600640378ab500ee05545694077862e01dc00c810f08461bec2b4871d015d0c5e2128076858b01b4039806f156a018c16281a10c1617cc6d142c5818601cc036802502ea09560bb8254833b05fc6e7416580820354612413b834205d40bf80a7150901de775806d00e62c8c00c807715a604ec22a807300da2c34178874c827701cc0368405018e030c2278b24815f15fc6c4837c80ef1014036807300de2ad421487571dd62c8c569815508aa1bca00cc0c7016a02bc1f98077062e01cc0368019161a2c2c1b98b1080330c5c03b8553015e006421e807300de01b403181650b1a10a414d841b0aea15e409d819d164e2c5c59183bb01c6115436e87a517aa143c3d083430b69067618b80770aa605942c68019087a01cc03780af0852106c2ba857902760a6c202807100da0edc36c819d06e611545768b1f09461e920cec07100da018c5798b2d09461e9437b86df033a39f209dc0c7018a14bc29684fb0a7a1c3c09d8594853701cc03681b195a22b5c1b98ad2826b2c041b98b04815f01dc18b801900e601b427480af03622b4c0368ad100da04d41108acc826b01b403782c5154e1024547816508be0edc14d8595043617e409a8e770a890a6e21e859305350b161b9806d15ad06c605780771ded02be2748077062e0064039806d015e2a5c5868b0b076e0dcc1948b11058a101c54080a903620624187867e880f018c04480d50bc50b160368073161a01bc5588409076e031c062865b06ca12742518547162902be2748077062e0064062807300da018c01380af162e2a6c0b282c5150a011420382c3094a)))) (q (q (ReplayFast.packedGroup 6 0x226c21a88ae8e8b10e421b8a3a8e6b1cd421a843711251cee39b89cf087221d239bc435086e21c239aca330872229a34cc6990d2212a2392c725129610e44284725886a10dc4264723929a10e4429472180be016c201471f9cc63b0238ec5150ad616622c1c3590e3a160a33dc67b0d6d1c7635f868d094d1c3e2328567199d1c2623685150d750a662bb82de850f0a64143470588da145427046fb80321d1a37bc057014d1bd607580a68de70cec24246f1877a0e42377c337078a0e42373c1e504b91b962ba84c88d3b0c2c34e46e399fa1612301c60310ed1b8617582d88dbf0c2c70e46dd80321e1a36dc0190ebd1b3614782648c9b1b5432686cc8db31a9c29a460f8516183a36ac56b0a1e1662368c9fb0a1e27d2367c50d0a2a28a22fcc50d0bf11b161488264837b38640de8d588d770d6425346a18a1a074a34ec28b04c919fe1298a2a8cc307b424d464d8d7633ca30ac0190e65184e145831a8c1f07941324603833620022ffc3e10a7106e60dc826d047917e628a896a8bdb09bc29545eb80be34f22f3c0d51b99018e0708062833b03540ce45bd8ad616f2004c0df00111796195864c8b7f022476645ab80d2350a288c0df0d41010e0218510849f164c127455381b237122a5c0f11cdd151606c8de08a87038413e453b87621a720aec3a902b914be1888e3a880f010420345278b463c42292c1071db513a60758e80899713f43aa44a184da334222cc3910666100a205c4a304a90fee045808d1c310f961e5840f1c150f8e13983208703073412543718e7a10d439b43518d0200441ae43458a72396c2c242c59a3201ea14dc15b0076359213cc3c904de13bc294425599d216aa129c50f0a1a289a126c1970f71084e23f803683a715941f141ab8662370a0aec32b07260e1209ac4b71da1031618980c38b4208e2052c525019a149a03bc053010900a62b384651d8a1602013c4a303ed0066037806d026a01dc0138019154e01bc06380b506ee0fcc5f84019804e04d40ae8077003202940ad80db06ee00ec03780c7016a01c4014801b07e6084c5ff834d090e12641108bf7180e06a46b885c30b9e16dc03181d506e22d52052c06d026a01bc052802700ee030c1098ab9049a00a400d8bb28187031c05a8ee6814b0574013806f00da04d403b8019018e02d40618aa7014a0fcc55c40a580da04d4037815d0032093410d8aa904422abc0628a75058a0294552831302ee1c22062c24d003205fc123872109d1030e037810f00760ddc775821b17ee2fc477080db1ae217042e185cf04f23484037807117fe06a40fb835300c62d541628be3011603e473f406382fe14ba013c13502ba01dc00c80270186018c22f80c7016a0f942ca406386ea00ec22d806f00e2018c0628bed17ce2fcc29d8221076e2d345f4808901a6176c34085cf0b6e170403c821b17ca06a4123852f0226074a062c37502b6031405a806f00363a0422c8b50818b056c06d803b08a205fc22040c3804e01bc036813500ee030c054829b0bda29d4037806d026a009c03b815d08b62aec1db8aa70032010406a817f00da01bc0318221155e176c2e7852f04362aa2061c593068a06aa013c13500ee00a400d82131e3601bc09a806d04aa2ae40ae80770032088455780e500e22aac1d580c3004a086c55481a90702165401380c5062605cc5538aa5083a05dc35883590e09031609a825500ee01bc0368ab902ba088455780711556086c55481a90702165401380e50756029453a824706a2150a013c0c500de01b4013808d01122ab453a8253046d0e0607283ab00da01bc0388aab0b4216941c0849d0daa1ad21c0c06d00de01c455580c7018a14b43728abc86a30d6435a425580ee04d40378019021e0ddc5f88ee101b6095213cc221180d095609a806f00ee0ddc0388bff02ba086c6f58bf6842701bc36c837506ee305209ac255026a057400c833f0426163413c81550df6362c0ae858d026a006413c815501ee00ec06d8351070210a21a8c27901b6006401d815d0b1a04d40aa86fb0d9e0cfc07b807700c610742a58edf06a2102c2bf86b90d0a01e426685c10dea16a42358488870310146a4427982ba163409a801900ee084c265833f04f212841c04279803201dc0ae8213099600ec13c83fb08b3107437043fb803201dc0ae81350426132c2c6845907f61b4222cc0f70de611642a985c8899703dc08780c7016a01b40ab8ad70a76088453c8acd1cee0fcc044845b1dca0edc2048d5087c716fc2cc4213826a01dc00c80290036084c0aa824d0de60d3420e86ef1dbe0f7426586f8833b01040ce421380ee0ddc00c806d042629e40368071159202d4014801b069a34a42438499047e2b1c02381a903aa183c69081f4842701dc00c80f702ba0104014801b069a121c044837700e201b4564849904422b1c56681a9048e07543078d211cfe0d4c0fb4135884a108403b801902ba15142f285e70756054c07b806d026a2b5404785eb04260f8c20486548bd7151403b806d018e030c3cc84091dc504d600c807702ba151409a85e50bce00a400d824d0f320d643d285eb07ba0d3426587a88bd701dc00c815d0a8a17942f3824d0f19179e2f3806d15ae31ac0368b290762023c0a980f70bee10142048b2b084a3c5a2f2c1350a8a054c00c80f700ee043c05a806d0052) (q (ReplayFast.packedGroup 6 0x1a5c2dd84ff11562244644c50d0e3e2b441c9853498c3134c38384cd114d1c1e2c9858f0e0e384441e4707915e15943c988510c7a218a24bc875038a125c45387071152134c45785651cca2244385c34311091c1e2c9858f0e0e22b438784d9115d1c1e232856b0a1e38f43428ccf0d4e22bc29b830118011a2e1ee87a08b5f16bc2bf463d8612318213ac8750c7a1ae435f86850b7609d426983010b3e22a426b88a709b222b42878e3d0a6e09cc18e830b191509d634588a709aa22b413a850f099a22a213ac8750d16229c31e86b90c72218c64488511ab2135445682a1115e3a6435b8ccb0d7e16ec38587070ea609d4649c53518be1e9213ac6410a6a1e941d682750482176c1838c518c023142644c30903d23182345c875115e159431e86bf0b761a2c4568c89107a1e4c42882f5192614dc139831a993f0e3c2164c93915e159434588ad107a1e4c42882f50a12143428788ab115211ec27984a110c60a94646c57705b5322643a828b10ea218c642c2eb063531b62868c048d1718f435c868509a2221445484651d7e224231ecc6d115a33cc45784d30602135c45488a7110a1194287863d04e6088c29b86a70d521a1434884890b7a0cfc1a7837506e63acc58883c319b918f667988af09a622a426b88a708ca167c1808c891916321424583090d16214431e8d58991720f40e6885106120c92636c4d918d93226145830b19e622bc642c30118e7167c1924c6d99e622ba0e5c1cb1ab131ae176831a98d30b9467d4c6185ca37a262fc0e5075a3422602c4670d121a4c602848a98b7017c5b24c5781ca364a62ac0651b09314e1d8832f06b9314607c816c838308ec11b81c109e1310e0778c3f88b62c6a2f6c4ef0bd92e360ad8159171930ee23a84f2987315a46804c2f861a3092615c57d0851303e6078eed162530962d18e36984713bc1c84c1d88a614d260cc50903a5305e06d819f1aa601ea3c1c0190f05305672d858098270a842ac4c078c720a842ab855897c31ae419f8be0980b2aa40e2822904b93006139831c97ff3a1411e45b3835216cc323460f8616183a031c04100c500261d5800897fb05545aa4afd86222bf2565c30915952fee2d284608087035c0214bf780ce34b25f9c3a9195d2b9e0338ae697db0de401f807a97cf18742e38079000e07da5f2c15900120ddc6738d83002a00146fe4291811639ea140c2910502033a5f1c04f01092f86342849097bf0c3c71c4bdd861e16525edc1c509212f561508bd3822633fa5e8c869178f10e44ca46c581421b125e2c13f05bd2abe0ad8155155d2f0610382e285bb157c2ad82dc977f11e40ed8bbd83f6070a261c4c30ac12ee61868192962f10b4219844b032e033a141c34b162d07be1318265050608f208cc1ef02312ede1528e4c849308ac1244bb39dea2b3c77d8a968c6f18dc2714bad8692100a5cacc8b1d4e31825b2c09716c92e4658e8ec2971f0f042274b8b8456139a5c4c171085d2e1608786e296e7099c13584f296e3099c11b4a91816e2a425b6c1950295154e022855296d30654083814896cb0ccc01b4b5581ee04e256fc47515bd0466188811896a729f42194b51854a3b0a5a6cd2f05b12c165828c9f06ea3282596c171165a2cbe5418432965b10b4217839102e2338a595c16f085d04660ef8b2102312ca62bb8b1d0ac1046608c82ca964f0cc45904b2589ee147c11b4b23823200da590c2a7055200da58bc31106922c5a58ec2ab16392c7e16a856095bf2b7c2794b1d855a00da58dc3c107e52c662cc856b13f12c5e0978ebd059e0a9c01b4b09825e0b42583c16f03192bfe2bc82ad0ac12bf609082d095f70f746624af9828e38c257bc1050ac12bd615682da95d32d946794adf88ea13fc27b83c90626079412e8541062609742668cdc95bb254c1ed894695b713fc67543fd87fa0ad2559cc1515660ddc6094ad988ce3afa56ac15103191e4e0e6879295a70cc41b64ad188ce1382565c2f51c4d2b262d285071c510f8e1f18a888d77142c35d46d98d0a1b6217cc2f9063d2b1e2ba8561042711f41094aab8ee600da3b6c76d08051e463c88e6085770aec15a810f0aaa2aac2014ac183b2079c01b4abf8c92173255ec585199a3a3a325c5df0c96110a558c16b03192ab609782ca95570cfc2474aa988ce138a30bc5150c2d2a9e0e68eac954704bc0c94a9d886a281254cc5070b292a4e05d844e9523032c1f94a8f85ee14ba544c50d0f492a1e2b58a12950b163c1924a83878e0e42540c7a11cb6340a53fc50d0a6911ce2398e4a94fb0f1c2274a7b80321baa53cc47903b6126a53bc01914eb1de421a8782946f0f1c3d94a2987be0f8449e49f588da142c27147878f0e100a4cdc43512a122de16c857a912f11e40e148938ad2266a429c33d006d213608a8d150341200621a8a488f6f10d452347b386660e423d5c50d0ea51e7609181928aaf155c3ce47a98d7e0f7461147a59cba33ca3d0c50f0a691e7e21f81d28f3b33d420145fd87ba17f23cdc1cd0f3315943c946e38dc60aea3c9ccf3199e1ae42aa8f248f1b1e4c3c64795886a28223c9c437086a225a3c6ca37087222aa3c5c43711e91e1e09184288ee715dc23f85608edb0cfc38f476b86861c7a3b2c05d06991d7e45b843914851d6e23685828eaf15d42b04755867e04ea3a2c7450e9b) (ReplayFast.packedGroup 6 0x393e0cc842e9c770ee41dd83b516862d245d78b449c7305641068a728cef037433b4207840e2cfa101c03d040537a61d4832b070d19de1058b3c841b083459f4519967a11161108b3e85c32d2c29983af01ca1274066840505c22cc40338a83167209b459d8e830cee146426f8597168a11145a44a8380ce003c6a18d510c3637a2007c00d001e3bca170c36705c111161b38e311696101424e808d01721064222842b16622ccc0338e39167a2c6c5418b4709ba14cc0728e909c7309a459c81ad03ee17d47654e3196960ee41dd8b431c53103c5a44e11821215826fec4191691337e1d68cde9bd713bc2194203967e080c59b4de9802607da6f1c06d01da033a6f0c37708b62d1a6efc17502e5150613c85410a7e03ca6eec08d1a85373e69d8e4e9b9b06640a54dc9875601ac07280bb079e0f245a48b45011e2cd422a86811a8619ac6a08dc906e62d040b380769b930eac1f38c531cbe102403b815f166137161208b3a9b7b037c03e42d785ae2cfa24fc08d093d36d66d8821882cf059c59f4db181ca0ddc205421994e6086459f4d178006003c68b4c57967a03941bb840b1672315c6d4c203167d315e59e83770a660eac0728b37007a01f42e5867318ae10d41f64da3841e2cfa6cfc161167d365e1128b3e895f12d42574d93862602840c94d9182461ee26c6cd290315104e209856097af2f5c5854d8b87761a02457c393115d2e8e5d1826287d335841f44d858caa2b9c6c1c01506b9360649088db039a268a6bec0ef17c5357e4c6843910c12a1e2b68a8696b7202421a880a8e4f260c21c885c862f0c5c0b647138122024c0c587130e4e2d6a307c5050c1d2e8e00e802d1745307e188812f1d292e9e04880951abd2e8e14781f0953f00e46c88a9e9733375c27a4b63974e2e625b0cb61183e05ec5d14b5d82f62d8a545cb5d151535ee06080bf012e025474d47bd82f20682393c72704561ef26bac03500660aba6a4c3091d79348e2b4871e9a3b10cc5c6cb8d0859343604a80971b951986282834b0cc10ad618781e104b906be0d481af0569338e07583bd07e92fb606f8bec816303940584ccf854208ac1834c1589fe11ec2794b9f88ce2e7c2c04baf881e33825d2caf7006d2e7e35c86b717371c7c5cbc33f180d0936219824d08592e4e0108dbc96b30f3c1e38e00958701945614ac581ba03840728ad69587019c0358ab4957711540d24ab99a9235c2426c0f7109915062a08278956f10e40214aa585ce37a2274c18b09d20632550c17f02ee2d62205c3b908152a7e069807c953709bc11e4a8d877e0dba545ca8b168518ce3198b3895172ebc0bc8b9e8c672e6c0bc8ba48c4f305429c418188020602304c60d0c6503ee07d813888832bdc09943559d0a08da0c0c35501aa333c0c0845119c61104212841d01122a6c22d83e50c122db45458ac3151a2b12304c4511572010406a81a50c1218042e7809d072e2adc215862715492a6e1aa80d5199e06042288ce30882107404485a508c206ac54d8abb156a01ac1db8d1c9537107421283d49517069462886088f8f0bac716444188a203541aa80410302056c2204355999e109420e818106aa1f1c54580390b4a11841f280d508a2069430486011aca348c5b68d691a1a03d40b64a8d80d60eac68e4a8b81aa333c0c083550b4a11841f28a9b153e0eac035808908a234723e3c5a508c202645dc84510f861f1c5458bb305d62172545c0d516da35a454680f5034a2296304860102d91f1e06a88a486ab0354667818101322ee421283550f8e229601c8451034a36d430547c788b6107455081ab11062a6c2048a8b07ab2db4217435587a6333c2128099177210740c0833f08a235d45b6842308b60f541aa8a8b154210246c588a486ab0f540358b6d01aa02240d2860706aa1f1c0ac8b97076e1a021aac06b01aa02241aa868087ab2db40d58a9b172600e41ea4d7588b610ba6b6c3350699354e24c88aa9a9335d413b4d3d865e0ec41af4d37807201ea697c0b701960fd2696c3830859348e0ac8ee106ee2e4a68ac17319d3007c6744d0d973e2e841bb8a8c971b065c0b94aaf8332053a54acb8d155e2a52684c05f006e0d244554cf585ae0c6a667c225199d338e07b8ce299d300cc1a64cdd869a00d40198cdc999f333c076831a99c705540bf8041109933761578d3a99a3055459f4ccf884a01da327c64f0bad2db60838b6c999b053c0a680b71983007c0424323878a0cdc1914cbf802232ce00b86b48ffb1ff40cd8872987713f461d4caf9daa089a655c5031b51328e080814c994304a416848af87520fa2455c05f03e1229e21e842c912304bc72045998ace14542cc4793885e10cc19d8a828e83143c71e86850e171a9c75b450187ba0d0c24bc5351d5e122213ac87504ea1e4c24b88af09b222b4448858f0b2622a428082730a1e1d0445584fd114e119429b86a70d0a1c2c24447418b1e164c280828b0a621374751450186020c7224bc793115209d428088ad092e13f44558741112120f660087a48e8333cc35c86bf0d2e16ec383cebb072a1e8224bc87504ea125c38382eb10c51c1e453857d0e0d1406281850109f620f445388ab0a2a322c3a0479389a221d413a84970f25322e34b8c6184562aa23c9c8ad09a622bc2b28c6105ea214426688a719e61e4c35c86bf107a))) (q (q (ReplayFast.packedGroup 6 0x3d407f85df19ce2b9a262c20316920a441c48b32897f080c5a4820d05222ccc0838b31006600940158167168e0f0459a80cf01de29cc0ac842b168a023c69c803f007a2d042f58b368713023c10fc42b16890836012802b02ce034473980cf07822d1a101c203040f368c59c420387122cf40078b4304062d2c2518207041a087a103c00f1686041c59880f504ce2cec1038dba843f003c5a182031696128c0838b3108120b12101c389167a09ac07f8203166903fe018808d011e2cec07f8b4484070e2459e826b0406041c598800f1686102407a865502b2334410f8a7287130e2472d441989460b121c4ce5f020e2cc40078b43081200c416284a316960e24046808f16762d1413780fe8713041c598800f1686102407a8e770ca90b167068cbf06c90a4616282911696041c598808b001e2d0c07a80250056059c13582030712033c6f180f114e62cd45a3815907562fda1c4c2911696041c598808b001e2d0c03383a707920f3c1e185e3168a2d245a3865b065e1024261835c858b2cf41628e5f05222d2c6d18b39020e2cc4045800f1686019c01884190bb60c143318b3b047a13742778b45065e0e2220cc00f1686041c59880250056059c1d383ab019e2d1c0778e6f14e50b1614884bf16950a461488b3d1cbe0b12148c41905210b160078b430772022c6d184c716710a460078b430772368c59c84a301161ac4106c00f1686041c59880f5004a00ac0b380d11ce6033c5a383c1077a2d2434d8b44828339dc539400f820e2cc407a8033001e0e9c1e283bf168a2d1c0478e731aa210141b6800f020e2cc41d383bf168e39cc1e28b45011e019c2f08d11093a12f40fc8b38801f396c0078b3d00660da4202836b020e2cc407a840f169204f46738e771cbe12740838b3117ce2ce410684c502162d2c59983bb0521003e0078b4700660da4012802b02ce050407882c51c61003e01983691c5239cc019836b093a0da42028107166203d41d68d510116003c5998b39021608322fac07d000f001c0fa4141820e2cc407a8033028209a41338b3916760da41b58405093a04f4103c5f51a9505060838b3101ea00cc012802b02ce033c6f180d114e62cd40ac8bf701162ccc08586a28213081c59c4107821205045a58107166612fe13784be8283041c599810902822cf420cc267097d05060a08b39020e2ccc084826d097d050672f841916920eec0838b33011619dc08480cd02ce0504260c4151ba10506019814106d110660198419075e0ee45a384c11685106672f81071666022c08480cd0066106433bcb43098f128c358441988320da2260c4191b8504260848107166600c41828b3b1bd608f2101c0250056059c0688e73019e0f0c5a34109804a00ac0b38b4b0212034473980cf168e0f0433b41099696041c5998203167201a404584c10212350c6a084c7080a1c0c5a184a319660d92381c4190ced131e26386778b2e2d22263c109006632e45a182031672128c0838b3301161ac2084c109020e0eec1dc83b516922d0c5a28cf1064513065a58203167201a4083803302ce131c2ad85750aee053c2608677075e0ee45a38dc3168519de5a58b33011600c42ef860d0b2e2d2433b83c70e062d6233bc15302ce113c22881a7166913060838b3300621302263c10716660424018856108f6130611e84bf860a2cea101c2d7040512ce10884b314e5080e08480310402080c5a1820d8982131c2b04203821200c41008107166608345398677040512ce1058c56840712fc1068a7316960ee4035808b0966080c69244b382ce054c0a7857509661582573c1371c722cd2381c4f909fe08da261c3771cb512fe25f84c28bb312dc72242c584d6355212acae706b9059e72d81671b162d1c73982551686368c59c80cb06f22d0466c8e0b07ca1274202841516922cc47318a8282cf362c5a3816707522d141d68b4904aa2ebc5a14167858a29cc0b382c514e6362c5a38e731ca617646d18b39016e01443818b369cff008c04245d99b162d1c73982551686368c59c80cb011e022c5a28b33066e06545988a83080a0da2162cb351b162d1c73985d90116000c0068b33032a2cc40ac82c5026d17666c58b471ce6394c6d185d9167139ce06f8e5a9ca7396c24e82551686032c1b58e1506622d145a0808f007e315212acda31672362c5a38b3501c639cc5398377075609542518b4b1b162d1c7298b31166a038c0ca8b330116368c59c806903322d247398a7306ee337c29880cb019212742964e739b462ce40348d8b168e394c5988b3501c60eac0ca8b330116350c30d815f1ce539ee1b98dd29ca7362c5a383ab1b462ce40348b3501c639ec2048b49032e2ccc729808b1a862fdc30d815302b229cc739cda3167202dc0288e729cfb08946684e7b9b162d1c59a83ab01c62f9472d4e63876e398c5a14e738c8e2cda6c5cd8b1cb5398e1dd83b3169639445a24d8b9b161462728c3370269362e7288e7316622cd406d81951666022c0cc8b49019602dc73181a708a20fe46d18b3900d214c429f85431696362c3164e639ca239cc5988b3501b60654599808b03322d246d18b3900d2181c306868117ce0edc24e8e63168539de0ac8b349ce7368c59c8e6f9ade2cd2734cb3502b22cc2731c3b31cc338545a24e5f81ba396e6cb8a729ca32cd40ac8b31032a) (ReplayFast.packedGroup 6 0xc3418f427d88f611d426d427188ca125a136c4fb099635b427842698aca1db2133c50b0a69087e282849a84330c4470d41678a1a3a920a0c57719e61ae434284cd1346050446d879b12420c442ae8166841b0cfc5ed420789fe305412e85091d6905062bb84cd1346158c4c2820719aa05042d189768283158c2bb84cd134626141038cd50ae2269c0a085a6840f13fc4d2876b131d05062bb8313099a268c67986bf040e05044d24207951209cc63641418aee261467986bf0b761ae432081410a1214d41ee898e82830c4c2ba85770ae2157460a82290852048c54781411241080e56a816882cf04bc16781c508060cfc2484161845205065588e18826f157c2ad82da82130c3471140ff82fe1b1a079c30d064102c60718de4807b0c24634401780b22d92007c0a50a5a0f2427b4007800e081a006c1371a3235c2003c00d1662001c0688d9714e6346c0068b311b2e0502006c00701a2365c53980650162101400680f1168e003c3288017082a2d0c1bb8350802f001c00680f1168e02c41d583ad1bfa2d0a007c00d02121704003800d01e22d1c0588405082a2d0c1d58160801b02c401e800f167202c420281670b82194469080ff01e600340fb801706c103ce6cb80f3000d03fe0b385c1001e2ce405884051b2e29cc1bb8b47001a104407f8b4882cf003c59c80b1080a059c2088b4882cf0edc0b0c00701a2365c5398065058a00345a3837702c1003e00781671b3e0b5c0a441618bba000c09a40ff876e194400380d11b2e29cc032836500221a02058c00f02ce058201ec4151685001e07f8b47007a001c5a185191b462ce46cb8a731cbe02c45a0803f06f2315468b808f093a3982058c00716860cc40588b3b012a03fc5a38007168601cc28c816704060dac067836904de0b82101cd9714e6019428c8e5f000e2d0c1e28b4507962d2473c862d01fe2d1c1e68b4b0a6609f2058c0ff168e00f40038b430a32368c59c8d9714e6397c032808d093e350c24e85c504062d041988ed101622d2a101c03f06f236f207fc0ff168a023c10185191cbe03fc5a2808f1b2e29cc032803d000e2d0c24e8cdb151a2d0401f84151cd23492101c03d0a32368c59c8e5f0d6103fe0038b431c2a12746d180071686146401e8b391cbe33842028a83082a2cc201ec03d1662001c5a180731b2e29cc0b38e3b1696080c5a483ad07662d1c5a28d3501fe2cd2101ce3b1696001c2ec8b42837712dc738403d800e2d0c00781671b3e10540a54007801e059c01e8007080a05866cf814a801b128c0064007800e0edc0b08b48800f001c5a385191b462ce472f8419001905860038b470782365c53981611bc20fca0b0c007168e14646d18b391b2e29cc72f840b001900f60038b47007a00360068b4a807b14646d18b391662001c5a38e5f02ce0ee420c840508122d2422d8b8e800f0d3c28c8da31672365c5398e5f02ce36c401e837707562d2c0b08b3b012a09bc06786d700ca350c62a861b000d05866d18b39035a02341d58d9714e6146472f806515e104d61bb8dbc807b2d0c59c8135166e00f45a58db11cb504d60358e73074e36d45a583c9168a023c26185e10d0234442e085f5043100f61e48b450986023c73983a71b9229cc01e8c5480fb034403e40ad88ea126a006c445167a2cfc0dd820f1672086c0778a73166e00f405c8b351cbe14fc1e1800f02ce163405681351686080c006849d00fa14a426d85c109ba11d431181611c8e2cc459d8d270a82023c5a24135896e336409a852909b60ce427e849a801b163472f800f02ce080c24e83590a52136c23a8161166205646938d71001a17ea0b0c1610296052420b8b1e840706a472f800f02ce07dc69085c11ae2054c0ac8b310296101416240ad801e398c5a480ad1bde2cc20ddc53f07860fd209ec3310269041e27f8264815b2cd45398159020e02b40388d1b1671041e09e8167020e09ac6cc413d801e00b400e802f012e2d141d88b43096e3b4a083cb3514e62cf46b78b39027a116c59a8a7301fe0e9c0b3844f020e15e459981bb060a2cec11e84ed1d860b4c59f413d94e605640568da9166e12e455c8cc91b89041e1d38167089e10ac5a283b1081e2d0a07fc2711ade2ce2007c00f16860a4459980ff076e0ec410f8b4881ff0a445998107166203d4012802b02ce080c5a4826d027a099c5a580ff079e033c1068b471b4203bc59a8b3d14e605642fb420d827a080c5a48267169603fc106826d001e2d0c0838b3101ea2cd45f286551cfa29ca133c00f168609a459c84a304062d2409e820d04da0b1209ec26d04062d241488b33020e2cc407a842b168a023c6a8826d04062d240838b3101ea397c59e826b04ce04f45a58b3b0be2198c25f426d84d22ce41018b49001e2d0c1368e5f041a2cf4135826716962cec2518d4b1a9e12fa136c00f1686041c59882691672019c1368389169603fc6a185c50c3612cc1ac86470bea086459b44b384d21ac459c438984d22ce40078b4309461314358426d84062d241488b33071209a459c81071662019c6a1861b04da2d2c1378d0b167509b60078b43094607e2134c203169212cc1368b3b04e22d2c0468269167a397c0838b3100ce178c33384bf85222ccc0078b43085614ec5a244b3897e003c5a184c709662d2a263c1071662080c5a4820d00ce)) (q (ReplayFast.packedGroup 6 0x2af424b4b8381da02125bbcb6d03192dae10e820296cb2da40c64b2d825e2cb258bc70f1285259e14a8b16803300644b347ff80321ffa538c01914e1251600c89448d630064358428780320a1a2f0c0190bc1084e00c8212958f006456344c580321312144c01905110dae00c836a9667006469a40178032005a594c0191b9d2c8e00c8c5a964300645944b1d8032387a58bc0191b292b0600c8d08850300641404a7780322c5a3d4c01916c91e1600c8b908233006408c478380322c82141c01905051dfe00c8b1c8ef3006456041df8032077a067c019019d00de00c80368d1f1a5c347474999c21322377c6ef08351d1e69784608e670bd4148470186963b1c20140ab81563ae402a84028df702ac75c805701591be62ba84288dd7006464f80368dbb1aec2b046db886a281a35dc0191b5d185617f831a84b313fc2ca400d81ba0032063c01902562c8a05ac7a90afd01be080814a80db38440a5401994ee108c00c402586ea320a00dc46d0d75006636d801b061a02d401285a50b2a1c0400c812f04b20b4200cc701004a1b7400c877f0e65009636d86fb0dba01b436d82970e9209cc01286f90dd63bf41a24025803201b406386db052e2ccc3c187851dba0f7c3bc401b8c2a1c0400d80250e9204cc03747018df61b6a30ac6db00da1c0410b863c863b0ca41a340718b4a0c92036ca770dba0c7436d807100da006430a874705d6089c5b1c1c515d10c7636d85a506120bd418e46fb85d61bea5b0c5a5061a0c925abc37518b12d2e2828cd494f7078410c4a75862609723a4c01914e91c0638084390e910bde2d082f68eff01bc0878019083a30e43bf4a75884a29d2037c06f00da05a45d98a7a85ef140c5ee42e985fe22b417b8427084a1d1417f88ad05ee10841848cfb05d215a46af42e985d20bfc45682f7084a07145a4c7350afe2f84201426f89e213dc137835485ef0c2409482f719f610842fbc18d032605442fb44e189c214d25a3c22b14ad2d0e5a18b62968b2d140bd817917612d16003817716d52d0e5b0817f02ee2d5a5a0cb41170203945bb4b4181ae036464c42559b0a004412a409f87520e5c1f38d61013d12962528652967f0ebc29983ec90eb11d443a8698967b160435c8697124a090427143998d0a1a5c76083991d752cee23a8b2a845b10d421c8274835b06b41164a3989fe120c11984f2915b0c3c754425984b2064a44cc8ad113210dc51c4b398792308a502ca6d1c0a37da4fac08b0d01221e05b80cb07f113861c984e08fb7340c70989f48faf01b40278ba48fab281421c88868bfb1f743ed87d70bfa1f52218c38d088e10c259bc391085901e601d80db02b601e259ac21d05a12cce07883f896631b4c6988c52965b0b9c7204b2b83ca087a593c1c51ab12c96189830b10fd2c7e11984831779020e04182268c5f010c3178d2a96333a1412d4af1886a2252573c09104b521d62918e008fff075c0f180368c13038413b8609034d1cde20e8ae70ffe0c2c18987368fff15941858313061e21d449882a108422f4c3ff4ae7883e0c4c3a248ad886a10e44564ad599d2100a44dc9550226226a55ccce91a392ade5ea8870956306a430f81f495571044547cdfb085d2a362ae8bfe950710846708369079610b2539c467173529c608b8127006d25b6018896c8d8b0c3436246d387621b4a537c3931bd108e62d1823894db0eac73d499b82c62f8a4bbc0d31a6d0a4e1498caa8bdb0f242f647538ea62c624b7c4fb164907be28181ee8b0715a42c143a7874e2fca4b6c01f16591dce155877292d30cc420140fd81fa2d524b3c05b19851ef606a87bc92c30164199834c92a33c3c65844bf8ab6157c25f4945825a046c10949378dde10b2381c50319a917ae18685ea892f125c4cd8960892f125c38149259cba1602295c3cf0a55125e49284968edb0bac148449792a21db424b4925926e09cc6428924892f25b424b89448ed70dcc3b5485387060e923cec1ff0dc11e2e2328ebe8edb108c4b78cf30d721a1426a84d112ce25144b484651d7e25423b5c465094d1c0e211896e8dcf1414185828b0dcd1bd62b38029067e340c36fc6b9180e1ada36ccc911706090c64d46d78dae29bc28a8a708daf14342878a6c8d9b313c60881591629187e30c85cf156e187a358cb17071a033c351c44d16551a6e28686d91d811a6627b84f104de14b2138c50f04e119de6ba8df28ccf108c32ac8f5086a23c2327cc3717f2056457546238f1620e22fdc58b0b2917de6cd8168815b13f405645f5808a0d1c327809c8573073415c42bb839a1a1431c82ba85130a242d180f28be310445b645eb852a0c922f0c12d0802214a2eec30d0f3915062088aae87fb0a841fe42f98b3e0c2417c407380e62c9a04cc09904862e5229dcdf306d1147e2868aa88a3b0ecc1c24135826a0eac7814519831e01540c644ed845627d2263c4ff0dbd13161528bb7155508e618582388987015437a44bf9be60db225cc5a11c6d12ce60c84c8893f25dc21a8972892f0f741a2444588922caa20cc1631af9105e17d8afc879b0f7c29a42b98d0a18e415c848a8713140c0f186cc86d7147c28e42e9861238d2166c3090c7a016c6344125854a0ba409282cc86c30c4c0c64351861e078455242e18066008c09942d7905610d440f42c58e0a11b434c42918b4a) (ReplayFast.packedGroup 6 0x264a17bc20d0566267c2bf86bf0d1a197435c86970d0a15f4097828308060cfc51e8e59135a3b044ce876b198a0bdc46e8991072a2e2a4d6c6b90d0a2b244d64a3d93563b044d94869829e2abc2c88746850707a414148679c5610a242ec25d04ca3324657420d8566083442e899f0afe1afc3468bc70872260c4c68993003613546a8485d85662184433886910ba11b451e4ac98f16265251ec5150b050bde17b842893cf28f443c476b935e26ac4d6801b1339099e7608ad9132e099c4c946038c06279a133c50b0ed6099a55dc0e5167d2a160718aba856b0c2415a4283850635da4b6c03312d916ce03485b2858b1454162413586ee04d204cc273013115660708680825713fc56f401b8ade006a08cc1190255155e342879b08ce3b0446c833f0a4715a460342b389a213342be873312fa148c54282b3135e26742b489910a1a02d2159c5850d7218e434286b708ce3b047478ad9067e0acc2ab85590ad22632542ce990a47049448c4341868211a424442e99d32125a15ac2f51a620ba2141cc1f0505049609282b505f60c3c0f08ca0857f10e443442b5824a0afc145852305ea0c3c0988b9b03722a1415a4a7b8aea157c615878284ff0994131827f04790afe09282bf06a207845848ac914f52e6e5ef81e1044e3b540428eab01722a3253dc12506a20afc0f08b09099a08362be820d0e650afe09284cd06a2078410782bf0aea1074431812f0432157c5cd842d087a103c25949a1849a0e4406587b9197d0afe09284cd06a2134410782bf0afa1ccc53d820c857f15f4399855d0abe0afc19f89a10a1213241f289369593107443149a18b0a1ae434289a113723b044bc49a18aca02d44ca8ec11321217e0658ca6857f0afc2014125899a049240ac3490f051c4e21c8814841b21941068417887225ca106c86110d2217c1a18d22824b13441068ac917a204a43898124841b2b245e88d95084a26844d7857f0d721a146cc886b082e08346bb4d99886e269a6cac4211593365c6ca8d990afa2b242144d9997a225fa584c31116112f465e88d97854a15dc17381ff05b530ae1b384c8958f3a345634c01854a15dc17381ff05be0514726877897a32f441748d9697a330ac6cb830905ea16941488bd118022a226cbcd9712f930ae6ca8c2a9b2f33cc35c86970a1a25e463088d29b2b107421085751b2a218c1888c1f025e031c168847d06ce06345b4841b087a08142594d958afa0bd42d3886306222a626c5c1e700ba0b42412cc550ef20b42385c50d0e151f2e41284370f9532e605b8cb89a6b163c2c8825c984334d44d34b9d886e20a2038c30b051601c24d0c56913412d7618980a307112a862368b9c8c6718cc5508b5d1841267e2b3899e9b0b35743914d718f720b2a695c43d08c1031e09581e703b2031a095c3111be20b440958782818f0c4406387830595218e69588629adb2a4c216486390be10d4431487793a210e443b499f8ad2267a6b5c349006d17de17f85f69ac31eac63484e49abf275c21c887c9aab03a43224d51932e353e21c886a9a97254c21c88569a6f0d241538c549a6b10d44cb4d3183d232822fbc30d0842048c2fb46f781d61bda695c4371a5534b621684330ac211346fc4d2b8872263a40cc8190f95268e4d184351321206621c88189a4f295c21b88b290cb219421c89909a4b24c421a892c9a4304046e6429d81760a7202bc05700b6064a68dc43512c5346621287869a2f08a43734d158b4a334a552c1e9154934261758b6185162d82681c50519d533c60f581db006d336e634870499a302e46b54aff88921182578c47515fd0bb6176814305b122a657888a896a30d2c58e41df83be11dc5a8485590aa10e44a74a3d8872274a51ac8b1087228f2454ca351151330e742825c903710d440d4a2f886a28ba51ac43914692bc621b8af0997f10bc1e3824c99730c340b78cb38a3232ae6948e8a8383070427a4ca7880634542174a93816e2a4a64fc04f0805326e02a826499231cdc1314c5582623152641c44f032e10ca0accc0d02b22c4208fc11f02d131b6063819298d310f46964c5b9832279a62bc2e51121315608e8036898b0a5418d41258aee07fc1788bc5024a13125e2c2ad17891bc6223842d17f60e2c1c686f0821b05c40864c23823600da60cc43513a104960f381249117282421c888a8f2b1e5450f43cd8a1a0f32038c2ff00e12f6e41c843911e121360aa884c94070a5c32247f5871e13c2399c98b0e4f1ccc393891b10ba3a645018113084a1fd2399c72712e2261c48d879b11aa0a2c3228bda8e4f1ccc3934c1583221d26201896108651cce4b8873317b51a1e1458caf0d3919162d280f28a470bd445645218a42148c06746438e923802247c4670c861914343862b0d26123c1c0839b09cd2fde21c8a008deb119437a47c38f8610e4404488d97ee2232174c12905d1280e42e8437130922162118881910210e421b8a029103221421a8880851b09fc14680ce97ef10e4505488f941a10e44474bf390de10e44de4be78326016412b4aa785422a9a5f2cbe516ff2dfc1cb839316f52dfe653839f16fd2f965c08cb7073632a25f0c1cd07f92f6e4c2843513052f4e4de843513812ef6505843514411b6e36d8a1c976f283421a8a22974b250421a893c97370c4c201896103252e5654e8a1a9723))))) (q (q (q (ReplayFast.packedGroup 6 0x35dc19a8ab51d9e37d40c9458388fe01442b8c28309b511fe23e811900a20d9c214812f16122d9420d843d040a0e2e259898084030ccc6bb405180a2109410042cb998e2042164c0ad09fa1ea4137420180a2080421387448583226468e838b08b108060288129194207a40e28565169102060cd89ea80a30b2c0288ed5017203b40408bdf03c2157418440818596020410e82c88103080421181190ae20b2c59a82cb00a202e408c855d06aa02cc040878305520a9c05b85830402108c160847f12a212ea23fc42f08ba16544c48506867310e43e742cb9d1a0b2c1008119084612ec4568a4917bd0b2e19c82d10596100c0ec81e7055211fa19cc20108460ce408c82010ae312e425dc01b13010ce610084010262108c08c833903d202b41648783049a0cdc2b8845b1a5e160c217433984021074200811d08461ccc37c82c10ef229e446c87290672158425d857a94f3047437c882591321de237cc20108461ccc200813105921e0c524824d066e141c2c3c0a90e5108361ba8c4684033a3410088ad17be0a9c62a81e10aba2b2c08c840112e2083439483370499083610683f08ae3006c39489ca8403080453c84d902320a7600d8744840308040ec81e70f8a00cc14e840308ff1ea468e429d840207a453c829d06ce136c2c38a9886cf15c437c429d84020b040ec81e706761f12100c2c914f20b44098811900360804028829d09ae1d1214ec0b71bf2392414e80b709b6107c3b5429d95be084453d4201859229e41538ebd104a046400d8201099a135c05284290dae2aac36687f2840304644b882d105921004153829d044e0d9c26d8201083e02e406683f906de1ca21b3c47f13550a7608c840107e21ca41b384db083e0dbc066829c86cf1004394836715bf134c214420d83c213441064acb80a23b5407680b906111d6e3ad8ace959310044da496f89f625bc2784ab58f5225bc1364a7994f207640f387c5113300cc44c4ab393e20f744e84a7985920b44524c2a71312315251ec4d9085126ae1f8872893130e3c126491f846e003a44cc38f1a39085e10b831a8ef7120427c476b96a610ba19dc561067609323a8c38d08951b3e5228439117912f6351891f14ed0bd63c6889915121d1208cc2f502310c2612d826509fe2ffa08cc11904460c6a17cc09701222f943bd42b583c22c2208cc2f905ea046451e8e8d05f20bd415a83091aee362c1a68333050a0a5453b42f985f2107415a447f897a089a17cc2b5083e0be41848aa51596136c31e803d056a300404b824c889b26244d5898285f30be451e821708fe113470a876a889b0bd451e847f15960ad414a82851d1a0c2410b84db05a233bc3a881310aba157c3c1833d07162aac067844d083511fe74682f5056a0c24367836708fe1d5c15482a710491b3e51e821706120bd456583f105a2100426686ce947b0bd418d4a338aea084c26449b58e52220249bc40f126d20a61bc83771939207623d8756902328b450683df14450ad617a82b49013204440483df1015205e40e882907ba205a4d9c38f0679248e6708922935b338473884ca93570f7c4c2491f8716033a3b5cd491a390ad63b582b490bb247c57546c19566217436046cf8e521cca360c6c115690ad615a82f9085119fe367867e8f8b1e0c3e2481d87b60f8440e499d89fe1a724bec7271025254605687a91b95248e73884f8923f31dc1bb8c7a801f003c279488399c212dc26544f589e613d404b86ba8eb71d6c625424598ba2dbc1228c6e804b0094441453b897614ea46cc5070151230e5718ae506e62b82441caf315da0dcc5774025804a0de41bb8c80804b0094643487396020dcc58141a781b6069a42ec37906ea306a028c051010a04c4168476b8b4a0c2418f472992a21dac3948b1089bf32f465b84df191d216e0d4861f03ed1f261ee83e1131d11fe2af847d08fe1f1662a82ca8f830f6c524478587e232f23b5cf0506e62c2a3adc37918891d4624c8d3719dd1cb658e87848e570d2c710467b8cf6160238ecbf30e3a10e4439870910f11c764e689bd0e12274a36fc5650a1a2cf2219c3ff066610ca35ac70518d21c722b4c5690eb5092e0e2824a8037006c24f46b3838a1e622ffc7110d6916b604a809104c5160e6fc8d708aaf140c04a80911746098228bc2fb1c6512ae11487da8037109400d441784e617fa1ffcb2f085d0e565fb8882823335dc60f834902310df6096811b16390d0620b885a85ef08ac28a8aa88037127c20e801a8567143454487ab0547317c29a4135865204d2133c3e114650836147850310b9054605080ce829f053c0a88ca3016e36320fac7e9039f10d43f341c78f9210d43e241af8f8210e43f3401b92e20834159899f0afe1afc34682f7072a25f40d78975003613544bf41af933e15fc13381c708da267c2bf86bf0d1a073c1ac84ab00d2197435c86390d6e160c28b81af03ea186c2ab875105460cfc662837d01be350a151c6df0afd073e4ce879b11b1071e23686bf0d1a1ae4342891f0e5a1cac49188c306b23a3c1a081c7039e12ac0fa86190b5a0ffc15186b284cf15f44cf857f0d7e16ec34686b90d0a099c062842884cf267c133876a872b0acc4cf857f0d721a141ca89b3133e15fc35f85bb09aa26d40b3899291bb14140f2821f080629e423b812d18450e564d989ab15b2) (q (ReplayFast.packedGroup 6 0x5d42be82bf0852054c68b831685fb30841a8858505fa0c3424f42fd8d721afc31c86410b7635646ae810f031a05ac70c82291876142429b853504820bf218bce991ab2386402380f9062d0d4648e843512410bf646b83dd11a90b9e05684d5001e13f468a897f067e13342c286bf0cba10744b9897b12e22bec4ba42d187c6125a164c403177235546fa421f843e0b161be8402857f1a8c36283130ea21ac4140823104b90aa60768264849b0f74514894083e70b844d0400f8682003c6818862801f1354431800f132e353c007c4cd001e107467986bf0b7609340f982a90cfe0e7429a42a98aca099e05a850d057d093620e89951306264c2858569131907ce67986bf0b76197435c86970aca060621c818111161c1c4444181816a0f74286837b11720d64450400f90c6107426a84cd030215f42bd84fd08ea15840f380c906aa003a0f3cdf90ed506062be8341015a1354266857b09fa11d4137838d070615842d285950696083c37d81e7187633247428355084a0b245b880b910d201dc57b810b07ea2b0c217843d133e15fc35f85bb0cba1ae433483411aa2074c0f9824d0302143c44a424d8a1e22220c0c33f07ba14e41bd83a5077206043618c3483e73c845a18a8b0c662de40d484a3077217fa0f3c4cd0afa13542bd84fd08ea09bc1c685610a1214b40648df9099610ba013c1a90c3e009a095c233025506b66858d4d0359076623d864280e710dc21a883a806b01cc6cb8034823b2c144148872806b0aa408e8b2d006904a60598084824b290c21a8a5a82430f74133411d855200d40908573054a047417380350ae60a943b8820505be15846fd8792823b0aa409280351d1a04a444c811d0ef21232090c121055200d41528129024a145c168412183b20934154811d03ce00d415282e70ac60e0c090811908fa07cc162843913b10b1645e82c51181079e7468035104a12320ecc2a9006a1dc40928458829b07ec0fe891e824b0aa401a8351024a33ec3b8859303b2079c20182fd02990cee4d980368623120478342e786762682163cee11de10486090835100e507a654a8ba9159a055c5f44131902e2022090c12103d201cc1738131154a164c163849b0ee20a946f8847713410b1e09081e900e60b9c200877082630484039812583d20b9c3b8812903d20b9c686848c82430494268813100e60aa4163841d0af2224415287350f1a159473381c50ee2047409087930ac10b1e08c82a900e604c444885650afe1afc34686b90d0a21dc2b2871d1116275421c878b117104c609881d903ce01cc154847f09420c4409284fb0afa0bf420182c710cd12861528ce488ff081409843118262079c0ec81250252100c17ec34d19d21ea423f413180e60aa43b882a505fa04c408e8ec31d1a1aea17ec31100e60aa43b8811d05fa12363b8811d054a37c444c8c5503f611f65a682d903322a3a188c2a9062201ca1c5c4f5012a1aec3fa8036862304a43b840838106033a17ec0bd1af6052c16e412580e60a941618577024a11ec2b042cf867e3c8a161c57d09b50ad61e7869885530b9c03942a7973a1f3214ec7d9086e1efa039c07309aa0464039829d006a0bf44c0801b09f625e4268897b00520cfc71582c308050a7608c849e8103201c040887e836306c4246837916ad01ce08c803505fa01cc25d428388ea070c4a84073823200d417e8073099a0ad41418d0d08ea128423e873a8433060c6d54073806a0bf403984da841f38546d984f083c312fc491407380e600d408c82fd097501ce10c852f00e60784188820f059e13fc5ee82a9054e00d474a822104ca028c22e86ea841f04bc297407389f208642978311006a0bf408c821b041e04bc74a82cf0aba157c20e829d032601646fa80731c92132214ec31105520a9c2af855d1d2a0a740c980590dd610f41c544f99aee14ba14ec47b096e3384705864309f2033414e452f82320d0217dc8c10872291a15ec82f0a1a20c214ec4ff06a9086601a82fd09b600d417d82fd0232086415e83110852207414e441b818e2ae210cc0350436083c08c82fd05f6218c097842916ca260410c855f0aba35dc5c98c1f08361b9453d833100b231b220dc509027a106c265c43d03a512861a5881488fb158420e857a88b307a4168c2d11572100a168c0c7080508365b48541085d00d601a811906220d020a6c34d19d21ea424086f8824337ec5c6842b0ddd031e51b885f08b10146567820d188900d60288aad006a0144063812116d62bf2063c0350232031c168821d05520534101cbb30fe5031e0978050806b10740288035018d080652f8435148900d602880350406046426c8981003613ec240820109e100d602887cf006a080c028847d0ae2135c097858b115a2a6223ec4d308fa14bc1028b08806b008c019802f006a080c240881109e21dec27f823701920334375844f083e080c240881109e213fc3bd84a100a2132c26d852f804600cc01784c914661574297842890230804028420380a2080c063ce89018d080e02882030f9f0cc46bb42b583d202b2101c20309b20ad237cc699019a247a15ac051056a080c269858300a21be46fa8aa28df335dc0284583817202ec29643359b36064a101c051066a2bf410e81210842080a23fc48112dd0cd60288e89018e0ad423f8583004600cc01a8051025e) (ReplayFast.packedGroup 6 0x1f545ea883f113a0d6438488b303d20dbc2188c64841f083c11d84d104ce1e6c5ed841b0dea240220dccf30d721a143cd84390f162102107c23b0c7a0bac14b841d04ce13440558cf30d721a14107844910aa00a4387833f08060b841b6841b127a0d64218cb7d048e325a20dc4390f16212a133c2eb0a4d08ee0c0886504760604218845906162b6c20d87270aca169413383e3132911663cd88d7087220d2218c0350862247219ac295050a033c1fa8334886310e4423441b806a10c456d85650afe1ae434289b91d82106c4cb44318aca352c71282bb11bd106e1a1872687a3021403b8c9e847708e4268823a86fb00bc25e42e988420ba2141c4fd05050cd62d28afe862f046c2f042f9806a36da178c0e319bd0ba62138d1885930734247429b9d3e1baa141c0cd10e908ee11d81810e6a08ec01a828300e508ee11d850903a610f42be85a3083a10bc216857b09d6158429f810b08b101ce03988da85071e6c392423b852e168c01a81810476185414d828306410a6e06485650afa1074190857b0b261c9c1aa822f0afe13cc35c84630d0a18e414d810f1b0a12241a1848b11ae073448e429b88060cfc24488648507164c548854c8477060411d82830aca00d439a829b08ca22a214dc57f0d721a14244833f0806043c6808724850700d414184b9045d0a0e14b85a30b26153422d842f0cfa329a11dc2970c2908be0f9841b0749087e28684e0841f20cc21c88c8838735d47644181899a003a0a1c72905f104ae7468b20815f1ea4216400f806a04ac0c08143015e15f40078137085225b4746872b163a161435c86391d860afc14f8403021e0adc69241438afa04dc0c080af09aa169c5a58e8d015e0604095800f02462eb44b6872b07fe00dc3bf816f0862033411d837c825715f4057800f05ea10a4007857d0302135417880af026e0bd42b285810d721904056834b1a1a0d243bf85a7169611d427e814d006a0b6409f814305061dac114816b1c323492057c13709aa003c0578181084a04ac28283130386087c20e85650b021adc66586b90d2e1904569834b06921dfc052803512da3bfc2228433006e05ac0fd8897045208bc164822104ca028406780a908ba0f441c1820f1ac2386424b420f8aca160435c869713f61c144fb41c3805a024413f412b815e135409b8035083a070c2b285810d6e332c35f85bb0d721a5c201810f041e04ac17486b502ce2712107c5650b021adc66586b90d2e083c35a82e8841f294c61c896a8387159426a80af026e00d41a4834b001e06042c086b90c8225b474683ff163a00dc3bf816b03f6070c114823b019a1ecc216843d041e1adc66586b90d2e358436881d2841f074c4fd8617199e17e204fc0d9013d04ae4e986b513a902be0568d0d03020d2c1a480af169604ac01b845d171107a6223838d085902be0c0847509aa02b427e80af0062046c48f8171017237d40c540af830211d426a80ad026e13f400782f5084a00d40a68d0d06920d2c3bf8283045211145a682250442052c2008565041e0cfc56185810d7e197435c86410c7205d4057833507f6386474c831702d603e40f4842f02da10f430281d30a2613a456285de815f27244f1893913ee20141ac8c39015e0a6c0ab8bee866b24bc19a892a8893252421c884e85eb34340568af1057d06062248181083a159409b82f50b0a1afc346871d13a9113666d8598830310742b282f509aa161435c86970d7e16ec346865d087211340c0839d150214d428688b8889b22fc44688a30e1222ea17ac2f5089304dc39d42f5801e11d468680ad06920d2c3bf8ec30aca04dc26a833f006a109417a87f912562f5443742f585ea160435f865d08920cd455b87fa88930bd42c086bf0cba0cd42248afb10062f5443c444990fa2f5440242f58b021afc2dd82f517e50cd649c892d15f624d217ac9e313be1a2c4e642c983722a3411e803116990afe1a583490e59079e0f38560826f0afc145857d026e0bd415f82c9001e0a54142896d0e5634a42ee84290e563a3419a44318842048c5d6844c85eb04dc3b6800e85a30c346594137859210c415f82730afa0bd4164800f05a2169415f8137086637ec224445995fe05ca226c44f166d112610582d8826f0c7c2c9849b041604da218c297057d0e960f9840286fb07ec44b4335897a1cb217ec16306690b46175800e82d30bac1138cf502d10b260078475015a0d24686834b0efe3b0c16484fd0afa11cc26a82eb05a20df465c814d05fa1dac14a81711bea17745a6437d88ea0d24686834b0efe3b0c3738233006e046c0b88d0508510bf62be800f09fa3434056847505920d2c1a4877f08e6135416882eb1d8605341138d9b05cf177421442d185d63b0c642820b05a20bb421442d18ed637ec16c42c9801e13f426684d51a1a33ac68a8475029a0afc5b982950dc237ec21784310892033a15fcc85001f00d415f800f00360c3426a82c91a0614141a88c211d1a087c219858502d61ae43208e190452097413983450f921132164c035057e003c164835100360c342c286b90c7219046ae810f031a05ac1688435132a333c46b42d1934a333c46d42c9857e003c26a80350036169418682e705920b42173c92705933a6408782c8857f003c27e803505ce135417e8cd50afa169c1a885850d7218e432084fd1a1a))) (q (q (ReplayFast.packedGroup 6 0x1e6c35f88f305d616ec18583991c4e285a1ccc64d0a1e324a151c2a1043e284c29784d9142e3bbc0e6830111e60e64151452f843e284c18588f30a3707346ac863b0d1238f21ccc21f1426167c385839914010a8e2638a14843f134c10f4293806a24fa10fc293142e154411f821f0a121e043be8a190aca1e940e985810d7e16ec15142938aa21334508821f0a12146c50a853f143215942978581038a1ae434b8aa904520a4c4df453f8a7e28022a8c8f3006a24fc2668a110f36134c50c453f886a108c507421f89a6286401a893f043e23cc266879b142114de0e28180843f087c27f84cd09a6286410f872703b315dc0ff81d8843f134c50c821f0a5e1334508452f957a285210fc4d3143228540e281811422119c2b28cf30d721afc38f86970b76134450b821f140107b648d81cd11a904a600e812883bb07b40ee803685bb156c2af8bc105b914b630d86468a2f1e645c844f38572006a25ec4d50e4206ce0d9803503e10a0e6e582831cd510261d483930d3d0f0e0728d9d1a0d0c562f7865108120edc6c185c8861300fc03d8bed01b630f2165c7fd10410ad6118826283f702e46ec415797622b5c0ab8bf0830f0dbc1b680bb1cfd026624f836c801b14bc51e809903fa07fc2148211041608140c3800d062605d41f8857303f604b408d803705960e9425e8309056a060c05284330e5219fc58a8c4f0d9a32b401f8d64801b0c4c1f88b770b1609641d280a517660034098867f1979061e102820b04220fc40ff831505c20db40c34315874a0b2c006888083cf056c626400d87e215445d98131162232646338c0d01ee00320f0c90d086a240a0c3c765136902ae1e1852c813307fc26d8205041608440fe81fb046e0fc405581e10a0e02941d2809908021ca42c586670cfe16540c486d881330e9405284030b1610cc2ca8187031602645b68bb283c307f40fd823703fe078414c84bd19d205342c98401032637d400b8d6c815707fc26d8335062a02ac28385fa81570fc40fe81fb046e07fc26d8573040a082c10881e10596079c05580cb0a5a02645648bb281330fc409884f3193202645c04335845e0cd410bc4cd001e0bac10b433585d608bc28b8291045e0bac28b8d0309aa0cd228bc4d7085111861078744845f145c2d282eb0a6e0c6c14b853f0aee07fc117879d15ea1184697814a8a8331dc1db8c7c8a7f0bac18d829709b514de211851785d6145c297c2cb05b1145e175820b0635142e5a28c27168a2d7c5d04417882e0c6a17ac4210a0a079434381fd03f61b9c0f282f5047913e63ff825a89eb286c1ac8a5489e717f43e9449b843a126a1d2ce43064610b219ac4cd09ae109419a83a50dae10cc0b584f50872230445e885909e6211227ac955148a241452384f385422a8219ac1e9066a0c6a275c4fd1a2913863d084530da9132e34784e2897f15e427e847505ea2bc4137838f19e10b165a882c4897b0b2c16e41c1871a070215ac4ff071e0ad414d44a188ce1434280449f85c225a20f3c1e70ed61ee40b9801f0621123e15a842c827f0aac09f448d8f6e298219dc80114c50b2e5b68e4f0ed50a66201812d02361aec19d41d7855a040414c41278596298c3e08a2c822f045c0938a710ffe1dfc58f413f83ae2c7a086c13f02190a660ff8298859308ac1648cce846708cc14d447f8a1213fc0ec447d8246364a224c09515cd0b6e15581fb05b5089e12e81b9044d0ad615a84f0857300d415c429b97120a6a20dc5a30e050d462f28ad0864b0a2c168c30d05fe0c9215cc47d08920b4421a8995057211f467986b90d7e16ec1688351086a18e4243872708360f8429a850909fe264c7008ae91aba0714087899d12c2100a23ec2d1086a24721a8c351132e10d4168c2d1131e0d4416882b9134e11f44d28cf30d7e16ec35c86690d0a15941a08175090e13fc39383431d7e0f747528e6508c6189c28486c710a613c223eccf30d7e16ec35c86970aca322215cc2b905a30b44145847c85a30d4424382d10a0e34541a042d186823a4c2d2835108fa0a5414282d108fe07a4067447f832e1d1a23ec64506810d4611c847d057333cc35c863906a2356424383511b0210d415c447d94060d0601a843106822472239c40300b636e40994459972622aa1a0c439068110c6359820e8683083c0e28cf30d721a1424883430f32212a107c20f030221dc01a820f0e76083c1a08431125a3a6408984250ff510c61078870868300d41078341086210e443d84498aca2e7a218c341092e1c94134842503e50d061078341086213fc21c873b10921bd443c857703fe107467986bf09a22fcc0ec85bb1abe14247524431841e10e4424879b106d0d061078340883733cc35f85bb0d1a119401487a106e616f215cc79b11ad08b601a8724841f083c0c087350836083c67986b9045a0ae41458c8510c50ae63428431086e0ae441d44318d0a23f415cc2b90eaa3c7a20dc035041e1c92161c3dd1d7e08ee2bb81ff0a121b241bd420f884a083a117c2eb03fe1e7457a8dcc841f083c161823b0c7a07fc2bb8181083a083c175857d045e226423d81e906d2106c2598227087a0a541fa8bfa85870604161441b8aee3a3411788990ee609f459087d700a6100a107c425030208ec31e826705d60a5c20e820f0e4613442b280ab19e61afc3468819146a) (ReplayFast.packedGroup 6 0x4463f853305e1004663e8c79011e30dc0738aeb00d601f463d80430a220bc424e85310b05000e0748c7100d601f463d83ad0086034400183ed157614c463f81bb18de37740088d41013d06ee59c8279096a3b22008c0e918e201ac06880bb00220ca42ed8c750c4a0164078409f808601f463d80e918e22aec63f83ad01a20fb429880e715d61a5424e8582800730dc0738aeb00d601f463d83ad00860344337866b1a8202c400189f50022054c3278c2906ba10145b6400b80fa31ec63e83ad00022dbc07380e918e2002c5758065186e01f463d83ad00860344335800313ea054c3278c29082a2db2001c0650cde19ac2e280b1000601ea005c04300fa31ec06883ed157614c463f84b70b05000603e8c7b18fa0eb402180d1017602240008bf900ce1a042f1866b0cf20f9c1cf8c75088610147054001986e022403e8c7b18fa0eb402180b90376101412f864901620194000800b15d603b46388ce118f20e5c04f8387047e091c12184dd18ba385c637425f808601f463d80d1017619ac1f3839f1c1631d20ddcc7d011201f463d83ad01a2192c02184150ef904f60338bf881df06ac63c404381de01f463d80bb072204f40dd84b7082a103c12f8e1517f231f407680e716fe151c0338c7116de30dc02180b10b990e4663f839118fe165c63e439180fa31ec1d780ef01a202ec05b83e5175e103c63a8c7906d20de4047839300662bac07680e71db231c45b78bf90086019c6a240ef80fa31ec068885d18ee03b4073806b07560dcc6388b6f186e31d40448d4501dd0bf60768c7100d601f463d83ab186e039c5b780ef0b9a03b46388c3701ce0bf45b7431f985210ac63e40f186662ce41c8834d18de137424c8e4718b903be0298043072e31e419980ef0509010e021821d18b903be1a680630932317203ec0eb01de2dbc575807d01e2376a0d5c179077103c60d58c7f01e20e5463c831f0bb231f21cac1ab18fe3944078431f81a203bc57585c100ca39e2078cc770b8e183403e80ef15d6019461b80eb16de03c463880d1063e0ec42a0839518f10ee62158c28872b10ac6f38c28863f170417ec0890ab101f60778aeb00ca03ac5b78039011230dc0788c71016e054c327815b177601bc20a84110a820bf403e85590b810bf60778aeb186e193c05b815302b62eec0378415052f100475841ab81de2bac0758b6f007230dc06881ab063e31f414b8eb105fa01ec1b1c1530c9e056c2088d2117750bf614b8c77077203bc575806501d62dbc04480d10d550a5e18f8c7d035631d40778aeb00ca03ac5b78039186e103c17e8ce118f20ed41cd86ad18520a5c6ed431f835603c4638850901de2bac03280eb16de00e404480d1016e0eec2df8d410b8a0bd47588d3905fb03bc05d80b702a6130432742f595d630dc4bb81530c9e056c5dd806f080a10541b18c76852f17040788c7101de2bac03280eb16de022461b8559076a0a562158c78835706ac63b83b901e231c40778aeb00ca03ac5b78c370b7e171403c828588022eea0d5c0ef15d603ac5b78039011203440d583e5082a31f432783bb1a71097e5758c7b10ba0de466c8c74846b30dc575864f02b6097c5dd42338a1a30743d5421589fe0c4c1328d8f014608ca105c77f19c908266f28d86840327e44db8201084a08043678c570f760a8a0e0c4cd014905a6195839b0a3a2afc04e414d81960fcc0628d2e823f10d43f441178a0629d2086c955086a259203fc28b00fe0c3417e407f822e0bfc14b829500fe0434394828b1bea177203fc2ff052a0a5c03f810d87820a441fb407f821a01fc17f8223159d043603f82ff021a088c58681179d26047a086c11700fe043417f815302ea0a541428297029a066469e86570cb218346888d0f02d106661118b150946082c57541699622082410a8c7b1dae319a0a6ce3f079e0c3418f852b0b1e37542908dd7032e3a2c28c8e74823f0bfc14582950796047c4b3411780fe043417f8b0e80ff0bfc0a98175022e01fc2e3860d033e0bfc0868c4902a60bfc0a6811700fe170c2e7817502d2395c0cc81c1079e259c0488b6683830bfc627419982ea054c17f814d022e01fc2e185cf02d2395c0cc8c4716ce0f2c048896683330bfc205820b186d05a617f8c4a829b01d417f828b052a047e0cb8199023e32aa08bc0db01be312a086c30d05160a5404b83c712ce065c6594083806a3434041810d0669020e04182eb05e904360418b3b0c1e016409f8d0d1ad60ab401980830c1e0a2c0f28d0d022e04346d2816881070e5427e84751a1a0bac26a84cd029a12fc17681db05562efc11a808309fa0aac5df8475046a123c0e0408392ce020a247c5ed091d12fe17584d5099a13f423a891f16e60c6a1cac0351a1a0cd468684be86c7374c1b18cad094631d2017c035084a00bc151c41d066900be2128035003a00ac0178e931a1a04cc7834293854628b44e481190526272408c8947054628b467986b90c722c9c151818114590a8e2118bbc8527251c1498a0b144a1e6c47d843513922b6c51042938aca160435c86b7144a251c5398a2a843f0a4c1518a1109aa0a8c50884d7072a285c50c821f142633cc35b8ccb0d7e16ec2878a87137e249427082730c8a283a29fc22b0c6e3572297c1e503010a8e10f8487150e284c3c0877d137e0a8c50c87330b02)) (q (ReplayFast.packedGroup 6 0x2bac2a28c7b186e06842f3860b0b8a25dc75883bf07ea152c0328c70817725dc0698d62813700041cf8dab16dd01f60988c7a80db01b463d809b00da31ec2008c750176000c065842102c62bac01f8bed0b86184418e834718ee0cac03e40cb80da31ec2008c750176000c0008be315d600fc5f685c10b8617bc308831d068e31dc00a832b18f23384202841502722fe205dc00106f202c64cd8aea813710041ce8c7480db00040368b1b085901b600083bd07e5019611f8243048e31bc25e8c5c8007000c61b404399ae106420140399b7e0fc2002c0d907d20272001c00317f2054c0aa80051775000e0018aeb02a600e40218c7b000201dc63a8b6d080a149410e822318ee3b5462e8c7116de091c502404380062bac0a9821d1afa3b541118c5d17762dbc07f8c708073000c5758153000233046b4842e800b000c575804f00020212001c15300ea056c3278bbb0202000c00284151bda052c64680cb06dd001603a80f1085e01d40788541000631f40ad8bbb0c9e040406d81530002065410c8b6f1bbe2db42028b69032a31dc08080750072001463c80650802010c63a8c5307363c02032c4050af2024c63b8065036e016c0ef8b2905f231d4758823f094a374a002cb6d16d215e40ca809302023b2400c800500cb37c40b9400581122db420280650802010c63a85b91ba5000e03a80f118fa056c5dd864f0202036c0328153000215742af800316de022401c800505560a942008c75008602c463b854100da02ec61480931bf606545b6842d02ea0df459984050136006463d8245140902ee06d8179017501b6064806d1a8610146a08dd2817700e4032809b060a31ba04dc089046e08fc6a2809a816310545b68c2902f205a403ecce118f1010e2008c75007201d47588379082a338463d8dc318f20b840ba8168800b000c5b7807501e2056c5dd864f0202054c6518ded080a31dc2a08297013e0ca454f835c800701d4078815b1776193c06d806500060654217400380aa02442af855d01e2193c0a9823500da082c20284151a7e0c9c63b8541185210040458eb10b720d72000c005085e00040ba8003016e37e2000cc37000a31f403e8c7b00862dbc542800518fa01f463d845501120eb4068860700021a040358c76808701f463d800518fa0eb402180e701d22bac6388c3700ca2a1412f8606800b010c61b80ef18ea00145758255007e305c0858b6f186e02c4614817717760154001810501de31d400282550176010c03e8aeb0612170432480ed18f602cc0ae8c79066e1e0c5418132816303bc63a804300fa001412a8aeb061217043248c7b085602c2085c0ef18ea010c03e800504aa2bac18485c10c9230dc63d81ab016100160768c37000602dc0738b6f000a05e46fc8c2881db03bc63a804300fa31ec08580ed01ce2dbc1cf831b1379042e0ba80ef18ea30dc0218aeb04aa00fc60b400581de31d40018005186e157c2ae807d18f6034405b80ed01ce31c45b78045073e154c09a85d30baa183431a81a5033e09ec0a983d900da04f435e40ef986e010c03e8c7b01a203bc57580ed01ce31c45b783e518ee01ac1d5810b08022eec02081350136097c2e6410b82fe0a12077cc3700ea0954032800300fa31ec06883e518ee0eac0dd80ef0b8a377463781bf02da023c0458c791852042c00b416d80ea30dc1f28c77037603a4638807d18f60eac12a80650ab217040b64255800a000c2af855d016e054c036864e826b000c2ae80b9047e090c12a40b182ba31e2002c135000a103c63b4005816231d40738b6f008a01f463d839f080a29b432986630b9e001209ac405016231d403e8c7b15d6103c63b803f026902c603e8c7b01620eac1f28c7684ab0d54637416d95d603be0218d7281631014207841117f202c463b804301a20952058cc3702aa0a12002c0e716de03bc61b4003800602c463b827916de05b463a807d18f60e7c1948043052a30a42158c7916621014002429580fa31ec1cf8c37008603440bc85f482db0a5405882fd18ed001661b807d18f60eac02180d1152611441f3866d0c02198c2e780ef0da6001463c842b035605b461442f1880a29b214ac00304f202c463b8c3703772dbc575807d18f60eac02180d1037603c4305866f05e20f9c3de8397052a30a2178c07d08ae31ea077c0d1013a1b4c07742798006010c0738aeb186e03c46b985c1016230dc0748c7100fa31ec63b83ab00d6010c12fc55906361d8205dc0e918e2039c575807d18f631dc1d5806b0086034405d80b9007e37fc03d849d0b82172c2e286490ce6097c298853318fe14a426e8ddd14de31bc2778c7884bf01f463d8c3701d231c41d5806b008603444578c79085630a4045855881e330dc1b18aea8163000c05d840f0a76390a001c00300fa31ec008cc7d0017115461b400398fa002c63b800316de30dc008808900d601f463d83ad0086034405d80b11a86176c33581bb0c4a0f9c5758397073e03b463c8c7518e2014c07841bb80ea010c03e8c7b016e35042e2897702a6193c0ad8bbb00de1014536809f880231d2008cc7f002231c4076806b15d630dc044807d18f60eb402180d1016e02c46a185c11a8225dc0ad8bbb08020bd2008c08900d601f463d80430a660bc461b4003801631dc0358c7d008601f463d80e918e230dc0018c79011e) (ReplayFast.packedGroup 6 0xe6c1da8d468197004c24b873f056502ee5c28402816316345e640a78a1e1e9204fc42505c10276185825881370714107407d806a01e203dc435105501e60fa84230fe201ec3f5807d00f21fba03ec7e7086a1fa426a87eb00f6108c3f8407b8afa01ec3f1807d04721fba03ec7e1039e1fa43f1802f0afa125c3f185a500f6143418582eb107901ee3f887d119e61ae4342869700f6125c2338e8f0dbe1fbc26882f70fd901ee3f887e305721f9c21a802f0fd101e60d787e50b0a1afc2dd87e70fc601e40b3849680f313ac08f40758ad6145423684cb094d01b62f8842c809b0a6c27684968027254c0098d1a807f1c7c24b4015805e125a009c9270e86109420e83351271004602a8103030604ca005c5670cf612a2004c35b08de129a002c02d012a007404b81f109fe13da001cb69155e10ba000cc370012229c63e800918f2004c63b806b076200040018c7b10ba0dcc63a8223043a31c462e800918f2023c04d83e10a8615643164003809a31f2000cc7d002631dc001803f17760004575803b01b601ec2e0800918f20ec4035808f0d01000600a8001009a00145b7800b009a00145b78c7b002a002463c801318ee0ec4035808f00da30a40cb8075079e31fc0088533078501d604880e300ea002463c832f076201ac04780030002033c2ed85e30bbe347c331865b0c1a0e141af80cb07be06641e18c7080db0004029803f02d6381c1b08d28800b00fc5dd817f000901360008c3e802b000400a83c1009a0fca00ac00918f2004c63b83b118ea013400a806b011e31ec07185da809b31d40048c79002631dc1d8803f1776000c228845b18f6038c1c9806d07ce2bac33686710b9e18342038b6f1b4a05d40d04015801231e40008015163631ea00ac66302b9004e01f83e508050026004803f080500461118c70801300fc5dd801116de0024002817f186d00260088b6f0012338400a401180b200040538df512c22d2c0088c7b077a117c1f94011800237d402c80a706662584243803f17760044575803b02ea01e46708c77047e025c001837701be01ec2e18d130b6e045407a801303ba075462e4011800237d403c8ce100ee258461b8425084e133426a81e5009a003c0938c7a801705d4703400598f6036401f8bbb0082000c0028aeb001631e472a8e5680170014575800b18f600fc5dd804100060024670885d013d00160058c7b01b200fc5dd8003000201dc61b815f17f2004463b83ab00fa31e40028041109900160028c7b08aa31f42158c29013a0f6c1ef8292813b019c01f8bbb00821ab203ec39708ae0672008c00b186e31ec01f8bbb00060f9403e8c7d19c2115463c83970339002e63d803f177601040018c750a8a154c57585d11a8217a408a803f177603dc07c8bf91852057c2928b6d05e231da002c53118f6036401f8bbb008200040058011080a01f463b800518ea01dc0048c3702be31e45fc839717fa380c04e40058756001203ec03f17760104001841517f216d403e40118a6231ec06c803f177601040588c7719c231e41cb83a9013a17342eb86490ce60fac05d83e5002102ee6708c7918f6057463a40b18a6231ec01f8bbb00820eac0588c75000b0e7c1b98004816331ec005803f1776000c0008077186e057c5fc80f7016231e41cb81648163002c02983331a65002e63d803f177601040018aeb0016027e1d080ba801731ec0018aeb0a8a31d429880d910ba002c1988c79074e395c1cb85d10bae17cc33983eb08a201f456984cf06622a0c214407d807e2eec0018405082a2d545fc4079800610744b0842109aa338c03e40098016002463d8015809a30da004c001001201e4575400981b2027c63b83ab007e2eec0208405000601ec2e0865106ba00540048bf9082231f461b803f177605fc22a80d28013000c0048ce701f6172418f409f87a6000442e8079884201da005cbaf18fa0f1467080010016125463d400b880a00fc5dd8003075a10545fc800b01f9013663b83bd000201e45758c4307ea0fcc63e80b116de013469480c51b4901e604f8c77007e2eec001807501b601e42e085c70c1a03540ba817f16de38242158eb118fa0c546fd8bf880f300fc03c8bba813f00fc5dd8c2901f205dc452809f15d6036c01f8bbb185205dc06ac3bd000600040d0845107e5027e61483bd007e00041f9809f16de013427480a68197000c1358c7101c2067a058c451186e02241db806b007e2eec00180d502fe347a04fc03f1776114400180f902f630dc45287bc813700fc5dd8003000203fc3048b6f047e37d2036cbed1afe1022032c035026500fe04f800100da266c575806516de000c04d8c7b08b631f401f8c7907660cac1cd80cb01621992065c38518f102c62e28dda807f01b4065803e813700fc000899b15d6026c1d683a918fa2ebc63c4065800201946d5403f813e01b461b800113362bac06d8c7708a2000c1ba803f00f6171c30681a68137019403684510006026c5f68d7f0d3d01960368451000600040ba8c37080231d40328c7b01c6068430585c517da02c2032c40118ea01945b78c37031201b40ba84510006000420c8aeb007e036c0d0860b0b8a01ec7588dbf1cd9034e06980031b8e25da032c065013d032e20e8ce080cb019406c80d318f61064575406580da00044cd8045067e05d422880030002)))) (q (q (ReplayFast.packedGroup 6 0x13542d3402580223b0c23c8505000a1cdc0f280250696100c02a827e804b004476184770e6e14140f285ad0e5a0514210815f000a0b7428281e5044d00462af80371656107c0028937054a00dc20e829f000a08fc00882d505a60bac11082250436016c281840307e2043c02e802501f6031a012c1b1023a00943238ced1b4d017607a81b10d82230c6b7802480b70b542bc82d3006e107415582a50abe0a7c002873704ba2ffc54d81fb0dca136c2a6813b02c500462108037083a0ab415582a50abe00142bc87370022140c147852700b63b541138ed50e6e155c0e287ff067a01740fd80d480b70a3c28181ef04c2071410e8bff03f60172008c037083a0aac2af80050af20fc426d81ff09922a6c008805b08060aac002855f0af2136c0ff84c91536108401b82ad054a1cdc0998e89062e0f24351828d0636096c0e2821d00bb1ca407a405b884200dc15682a5000a007401181e309f2088c030812d03e5004601b82a50842100c008805a806f1004156805f01220afc01b84d9051e140c20e805d055610843d4833f0abe0a7c2bc87371a5a1a8c3a4844b0b2a0284036816b019e13440fe82d9043634d411481770402049479186830c7e0c1a0bbc5850d721904183403780ba0aac15687a90abe15e4696805f0142017415582ad012200dc00282bf083a0cc419f855f0af2107c057837d087a07f426d81770966049a0bbc4c90a1205dc0e9812482ef12cc0b6c33b02d210d434d8a46818f283421a816880bf1cdc02e840103260aac15687a90abe15e4696405d855a0aac2af80050e6e198420e805d00be01640f7841f07e2064c063820f171a049c285874c82d3298451d8a631446128452d40f581a6145c4e5405b85b21044217400581ea0aac156805b000a025c0b2c38f006d058e2d3853102c6272c07dc58519fa03ea0b1c1b1004a1b0408e85431ade18c429688c281f70adc4954005800a100402d80f505560ab427f855f09ee025401b833d081e10b202dc00500b6015427f8737083a165420f80fa800b03d415682ab0abe13fc2bc8737083a00140778d2d083e100c2ca8721002e03ee1c4899d0b4d03be00e873701461c846c980fb0d61001607a82ad0556157c27f8737000a16b420187a909ee08c40778d9314ed03be07a82ab055a1cdc27f80050b5a03bc01b415f9daa0aa4042400581ea157c01a815f1a1a00120afc0f505560ab401b855f02be03bc27f8737080606443d4825109ed057e07a82ad0556024c01b815f032e25a457c415f81ea0aac156855f09fe1cdc0b9829b085613dc128819281eb058c0af8ec30806017c07a416382be3b0c24084751e0e057c76184030e6e13fc20f805902ca09920afcec30902120c01a857902c6057c20f8165851e09f20afc737174e29c436e812d02bd058e0a285791aae38ba0afc4ff174e0b8400c8c9b0265057626b8a4a829b10d4480414b806a255a09ec49f06d104e61108728826f00d400940ad843602b209ac2b7092d047e21a803e822b3a3c24b410b86260962082c035060503fe1798035083e003203ec07d052603fc26a80d281ff03fc08287d30ff2046403c879b102504163fc807d052603fc4098267057103f626c829280fb01f407f8813020a034c67986bf0b7603f4407879b0fa613fc4be86ed0dd21e640e287f907320bac34381ff1019041607f88130a6e03fc574881281fb03f407fc42316b503f603e80fd052613543e1881301a633cc3cd86bf0fa60c4c281828f09a2301428a880c81fb1f0c4098cf315121afc35b82730b76332c119880b0c8a1fe2070ccf30a1a2a2435f843703a610e42dd80e10a6900262b7800881f713fc15a40f588ea0c42077c033058103b606980e309ae03b407480ee81e314dc6ac40ef8f120ac421282a3139503b65db80ed09aa14bc2668cf30d7e16ec35c8697052619fc0e9853508a6287450f84ed11e903b607480831395038e06980e3131603a65b1818081c7260c21a84231309038607283ad0411035637b80eb029a2cca069cb95083a261c4e18a9d14361094117403f807e2594498804d0a5e035c4ae403f807e13644b1403f926201340698965007e0ae44ae81e5026d00fe4b28531126203544af84cd007e257206ac04d093a159c07040d381a6125c02684c71261034e498804d01a6257406a8965099a1b9c255895e81ab034c26b895c809b01344b284d71282038c4af895d08ca03544b1850f0a02252a071c04d09a6259206ac04d09b22592026c0d512be159c46580e312c61c942c0864d0d7224c434b80d712ba10f40c081eb03b6013206bc0d70571038e06a895f0ace160435c868509aa25744a0878b1295035649084cd12ba15f426880d5126103862c086b719961afc2dd8963047e1ce439e895f0daa143c4928c5f0f41037e041849681af15f401fc0d51296037c4b2856501ae00fa06fc5a309f610e4669885081ab25944b1848701aa257c67986b90d0a252c21c82eb03fe000406b848908d607dc30e86210c1a196c06f822f02a6068c1f8824d1895037e67986b90d0a258c244846912961afc2dd8565080a25041268ea50b5e144c1b240d78686250206ac95d12ca258c06a894b073a2a0206ac02912c9034e4a5850d08ce14044a04049839a119c150822b1ab206f43c8863b009218ac34983810492138c27380d702f6) (q (ReplayFast.packedGroup 6 0xb5c40f8339100e169400f8b4b19721bc440386fd12ce03ca00fc82d100e207c00f882f006a01e437e86f1088a00f40b582c90fbe0a04322403d900e0c342d28595007a04b40c782570c8900f6416803d100e007c4178467103e08e441882bd0a0201f201ec807061a06340b5801f105e20b440f803500f20b243ef4039802a012200fc81f100e01ec01787f6802b007c2c280390d72190402a805700b600d4320823900a61a5c3208629003e022404682b91c1e00f401583810029016e1fd813680af00d435c864107f6135400940558072015435c805700b6007c15c805d0f622b6c3d184350f1d017600f852f00ad016e34b808f011a139202bc71900b600d400f82b90d7218a4044808d0e7e092c0c0801e80ab007c35c869700720154707805700561e6c01a801480af1ae401c80550c8200f435c864107f61ae4320869700aa383c342805700ba1ae4342805500ae2b6c1b8405f800a08ba02ec3fb092d015e152863d038a38f4245871108c6392a01ec4870116022404683fb0e2e0b34172863d007a06cc5ba8c2d1a7e060c33a4055806a1ae402a805701be016e35c864107f5015e00f808d0fb6133438840558c8200d4029c3fb0e7d00e602986b90c8200d401c40538b0a007a01cc3fb0e5d007e01c801f0ee900e600f84230ede10d43b3401f803e108c02980390e29014e00f829105d61d7200fc01f006a014c3a78053086a1d2a029c427083e021c19a4051884e0cd200fc01f0f5900e621c8796803f10d43cb4011807210d4243857d057201441a0801f0f0e0cfc01489e90072121c2be82b900a20d0400f8787172633a439988930b021ae43428ebf08c60504008856080a300ac15c88e7086a00e601588d7068213cc15c8313021613fc2be803901461c8413285490b4d00e61a0857d0572121c00f84f306263a243c3898f172633a427f87a90d7613c4284879f139900de01a892e8067015c14d4031851a0852015c03105721e6c67986bf0d6e16ec665802b18ae035c01982eb09c238b4009403380620ae4175802b0f36315c06b8cf30d7e16ec21a894f09a2004c20b8ba4806300d43cd8d2480571e6c11640259aba00fa010c095012e02fc0608b98803f001401b801f0032001420e84210049007e0108b67003e101411f8031189600cc6238a05005500ce62580d9011200cc6228df70b9a10542078beb189a019c6f2403386621d92018c737083a00e2015c4011889007e0108019000a1cdc20e8421020a00945d58b6700a2312468e8025020a00c4015801f006633a43e28c45073626441a0889b103d01460028019083a1084082820d08062b545c987a91646014c1078054804300646d280050042130c028842108021074012875b0e650146002803680430014010803788420412010c41d003200142108da500420094399875b00a203ac6e040219b4a33a470380b70292080a00cc0210e6e00640c640218e6e008401b858f05160c8201bc0190e6e1464097811b00b60174145803680bb3a34109405b8836100420f8e8d00bd00de00287370aea1d5c15781b51985008620e8737083e001425d82590b4e1354399898112f213444bd8cf308ca1ae43428ebf12e5006620f8021025e060c08d812d01261084002803700b600642ba821300ba2e0c3ab82af036a3a1464885050e66337403089370e51017600c8093004204b408d82130aea04bc0c180050eae0abc0da8b1880330064049805d00bd018620e801907e1017e46e84da80bb1004010405b88420014082802103060a2c39b83210b1e086c34e4037803200840c1873709fe096420e85a7006e0c646ad40378e6e096400c86130b4d00661478021023608e42818183025a001439b801919aa166c01b84bb0126059201bc0210a0604b408d80930472001466a80370d7614f427840378b3612ea010c03704720082011c08501ce064a010c40300420d2401180370232107c20e800509b610841b38cdc8043100c20f841d08420014010834d09aa07941f8850516d21cdc0c0815f024e0b5c02cc2c702ad0086210800516d200dc145811908060cfc20f841d02d61cdc11f8021014603bc390834b00a607bc12d893704522b0c02c84f30b0a1ae435f86b70c8216ec6658e19019501660938169086a05b45214037800a1cdc01b841f00361084082841d16d2064c76a805597660b5a01bc41f0806107439b82590b4e135401b8023066614f41364037880603bc1a6402581020d0430140199ace0992008c035055d001601b821b0af200140088025006e006476181b70de6081416f84110859006601b81e3002239342bc80370842009439b834d0806015400c8e8900c901560088e4d000a040c1ff4037884200dc201801100aa3934012834d00b21cdc20e841f0326118202ac737002200dc012841f000a136c281828f04ba15e47618e85090a34ec2014037804a107c01b850309b607fc02a8025006e0044726841d083e1d9402d8ec30a0612bc02e804f044a04a40eb8a3280bb0fc402e81390442050c4a2888080bb11244a2846080ab009401b841f00a9016e0088025006e107c25880558a06136a01bc011006e15e41718011006e3b0c00287370b2a06e416e8d34806f051c0a28025002200142bc8aab025a10442b08ac7085a10bc3798d3f1d0a3242012c41d0e6e009420f8eff05d6) (ReplayFast.packedGroup 6 0x4944d889f31a1227cc68a89f3016e029c53540b78a6200bc28340a799721ed40538bfb088e0a22053c7b507de0a2203ec749031500de01b89cd084610d44ed403793ca00dc007c00f13b900de2c286b90c7200d4078892e801f15f401b89e50f36161447286b9006a24bc31c848713ca1bd46ae800f021e13444f189cd0aca00540088269016a15dc0ff847f13c101b6191842d0796320a01cc0390a7d00f648989170016244200dc01b043a029a00dc03d10c6029c00881eb003600f401a857d0932124c266841d0af601b200dc0a700221264212807d07e202fc21080110036029c00a80b704361ca205fc42100fa0fc4008801505fe1ca426683a4807b00f417480110932029a01ec011014e126401e40bd9a1a2b0408d8171031900f603e8011007a02f427583f108ea029c01a80150806086c05f40bd802200f423a80a700fa00d42be8015020a02f41f88499080602fe08d821d0e5202dc20981b5055d02f600880a70932004405381db0022107401e80b70afa041405e84751a1a029c01a87210806053c08d8317099a081467888b7038502f62978010807b00d400d80bd017e125c2c286bf0b7601f401a8a8914fe09cc322803c817f0044053801b061a0714371810f1d2a2eb44b68cf0817b01f401a80a7038a2ba400940b7910626b2053c181002101f626a8011806a00540538341002233cc35c807d088a006c0f48e8d0d0a25cc48c83430576124446981c509fe042c189828d1a6a09941188150814f01f44bc40a18e420be203ec0b7014e02842d28119017a1bc4222807c817b083c22c84728143029c2fb80a0814f029c05bc2b91345029e050828b0c89028615c8864813b0fc465d409b8e52005204ac50d092d023e635805e811b0d0c00a408b87ba0052036c44108050186680843b0222018202bc20f038a1cd43cc872480ab2954015890a80a316146c4837e802b015400a404b806a0cd200ac01509a61b6c02b80150cce01440368cd5009501b600a859f0b3a2f4a02bc0570a3603b202bc03500ad0146028805517a50146045805109fe282400a84350846287a02bc93d023e0156211801480a30054269806d00aa034c2c9805100ae0a4c00a83010232163c0f6874081170054180808b00aa034a045c0510232246c0458aa711a9022e2c78e8680db281c21a84231439015e26c801480ab135c00a405381ca1b2a028c051002a012c20f85050b1e0c941174051802a046420f80530e360142029c01509a60bbc26b80d300a6015412981190b26163c02b8741039a125c645870a80af005426b80d309a604640298a27154e250a02ac0fd0029014e00a84fd005e3a3421380fe8097221400a403d807a00fa00ac08b00aa00d4036801501a613cc2c286b90d0a015c08a84971d82012c2c286b90d0a1afc2dd8697011a014c14940578116015400a80d309e6161435f85bb0d721a5c342806d0f32074402980570526271c046cec10a1a0d4453f405d9d82119c5cb40158116015403680e909aa0a4c01a8731092e017400a884a80bb00d424b84d5052601742d2830d07c501b603680d30116161435c863901e200d45d2406d8116015427980350f2a2e94036829309a21bd436d406d8116161435c86851d820cfc2338035174a1afc2dd86b7005601b40028523043d01b647a83cd11e10156045806d01a6015401a808d00562e943cc81c5011e169c107810b0ca9023e39382eb01a60a4c01a85850d722e943cc81c5039200ac320863909ba002c10786db02ea35740ff8001035a07dc70c8c510c310236045806d0e4e00bc01a808d125500c627f81e919aa111422e8030811b022c03680d300aa1e6c04688e10526034c0058799038a161435f85bb0d72190431c8313138a3574103810f02c10236045806d10de00d421c893d0862034a02ac06d01161c9c0368055011a023c43784371381023e047808a811b168c04e808b00da0234017862300ab0254045806d09a2023c0468049006a034c02a808a812b022c03680d309a2023401a809500ab01544634095824600d427d831308fa155c2018b9319d22c1c1b58b5d0715023e02980d2811b034c029802a80db022c01a806d01d2020c495406d806a121c036408b9396223c5db876d131502260f58180810f13f424d4085886e00fa040c5850d7218e404d8d5880ff01fc168407d81e63a344b3407b817a030422740719ab200fa036c0e31235003e4ef806d0846052c100800f14a20ae42c286b9145e293415d890705d601c42b28b6110462f5444f400f840200d4007895680db28bc5264065860238b2007c5850d7218e46ac81c5001d002e28784650b0a002c053870f0d7e191c34685bb0c3616f43d083ab01ca019200ac01501c1019e00a85b280cb00542d54061802a16a202dc0150b61015e02982930f3615f424385a5005e0bac26d81ff000201a402d86b300ad016e00a88f90a1a20f4070830d1071015e5b0820e80a7015c0298061039a00bc02d85a1041e042c470406180ae00bc02ec0351255015e2688cf30d6e332c35c8697006a015c24b86b51285015e029805b0b420734107870300ab1bd447b40538f3200d467986b900a6015c268805480b700d40e2851709a2071401a80550f32015e01a88c715b624aa02ac79b162d014e34286391ab20452024c005085100f65148adc803f))) (q (q (ReplayFast.packedGroup 6 0x4c00584b909fe008400d813f021600c422e80328017004c0088313005200ac26880150b22164c2c286bf0cba003c00583591d1a11140f4802f050e0cfc01683d306f500be2c885931d1a11140f48287005e00b2005c01d001627b2007c01d001d00be201845b030900b626885850d6e332c00e857d0a9a14246958752805700ac00e8035001624ca015c01d0b0a1ae400586bf0b76190431c80151d3235640878ab313e223a4023807c80530c4c2c98011030211d426a84cd0112076c127891f135a02e4694818103b600446868029053210ac67c40138022004c2c98313004a060423a84d5099a02240ed891f01920334227829a80270044012801d0afa135427e8dac802300ac009896d0b0a1ae431c801d006a15f40168019051e2d740628787172610cc057816f089e033411e8117038a0044038402d8026007401a800b1266004c2c286b90c823a6408780b702d6007400589ef199e23a2015c013001600744f885850d7e16ec00a801d001627440b389ee802725b474680350a5e060426a81c503b62b0405d85850d7e16ec00a80350026125c0b3801d006a24b2012c01d0016316a00ec00b00560074016830d005e00f4612804914b2161435c8639006a0094087800b121201340388641031a05ac70c8241068a048400a4049805a0c3401e8c25001600ac01a802f0b0a1afc2dd86b90c8218e421a8a4111fe25346ac8d5d021e014c0c680478a7205ac1208e18807b00f43e3801a807b002c015802f003600742c286b719961afc2dd86b90d2e0bac01e81ff0002011c21a8a3f001600bc21a8a410b0a1adc66586bf0b7608ca023c5850d72190431c8035001601c4026802514b2242452b86df008e333c2388094807b002c01e8a591212295c2768054807b002c01e8a6509c229a201ec00b04661134533402f842e006a016c02b003a006c2c286b9001600b401780350c8218e40058437009a0094078817d1a4e333c484402d805a13542c286b9007a00b400e86b719961a5c0058d27089a1344458403d80360074005802e805b007400d800b005a00be0418734805b00b400e85850d6e332c35f85bb005600d402680130466125a016c02b0b0a1ae400e86410c72002c07882a11aba349c016843702fa24245a38306805b00742c286b719961afc2dd800b04ea08cc45a401d803600d4212841d066a3a4c20e842500360bac01580351c5a0cd41078035005a007405980c1025207c41fa813d0932050a015c01b00560a2c635402b8a5e017a014c0890536076c0c04017925a10e442440119832002e0058487002200f4746802f041e00d4015800b0052005c21a80311261005e00a80290b0a1ae4342802b1d7e15542a78463001604fc017820f09fe1904189848719fe043c2018ce9182a05ac70c822904c6005c27b4029801600bc10783130052028c0968192805300a4201810f002a161435c86390d0a00d40158ebf15b2155409a4029805e083c2c286b90d0a00ac243833f1d8200a42448463009210940918b93069a33a44b4843514ba02bc2bb81ff087a12ca024c00b0afa01242c286b90d0a0cfc244855508c600d47608497001600bc10786391d1a121c2be8b93069a33a419882b7021e111405780c5087a111c6c980cf03fa136c2bb84b2805f00ac0e285850d721a1405f402b8016121c028802f041e07141a085850d721a14248833f0916118c38784870e42100c01a85850d7218e410781c500ae00ac04f812a805f16140178425006a11442b286b90d0a1adc0ba8763125a1fec3cc81d103920354030402f8d721a5c00583130afa00bc29885a704b2032c4ea402f801600bc189801900ba140c268841b0ed227344e98cf30d721adc3428ccb1c56273c21f879f0b3214244ea8a3900da0b3c14c405d8016121c4eb8051857200f6145808e805f00bc0408136805f002c11c8503041e07144388ae9125a0c3c7158437139d00ae6ac894e801702d415c87c70b0a1ae434286b7006a002c009856500ba00ac05a800b0572245c01781e08017002c05a82b90b0a1ae431c8d5903a200ac6ae805105d6190434286b7090e159406a80d3018e00f2069c5850d721a5c065c50d0d4231a45684051801602d415c802b0b0a1adc35c84dd005e1bd4028856505d6190431c86851ab2357406a81d100a6242c063c1ff000206b470c809581f2019a029c3e10029014605a82b90b0a1afc2dd85350a1200ac29c802f090e01440a6805480a302d415c82eb0056161435f865d0aee07fc23d8001099207e41a780150c3618c413b80dd06fd002e05a82b905d600d401585850d7e16ec00588cd0aee07fc0008053092e11ec04a85350a72142426481f9069e186c00a863104ee03740284095806a00bc02683df1191014e2c286bf0b761ae434b8a7f0a3e014c544402b816a0ae42c286b900560aec06380cb006a00bc04a40cb8b0a1ae415d8136818f02d401a82b90b0a1ae415d802b0d2e00bc6308496816b02d4069879b019502d647180d3006a231446985850d721afc32e868511da1bd404688eb0aca122400a80c701690356234832d1825034e069879b09a21bd447540d3806a13444968935011a00a2065c0350022161435c80130d7e19743428565001600544968935016a023416140c787ba08ea05fc08d092100462438010816f10cc20140a78ebe) (ReplayFast.packedGroup 6 0xb6c26c8d53004a007c010807917c21f2a00fc023003e0a9a012c009000a00642698ad30802109c5e68bcb0096028c0948a96804722d45f088568043002426b80050032134c5698401067e004c08c8423002e0084011805304e9008e00484d7003210040098427000a02c4633804b0226073438640178012006420080130232109c2118005007e014c012804b16da005c37f401d8012135c004801d00ca0464002801909a62b4c19f80130846008c4d3802910ae25ac4ac819b00c2311a014c9af081a044c4354025801202dc0584023801200742c48119000a00642698ad308020cfc0098423004209d40298cb10142319c48a806110c100860428113179a2f2c206805309ea015a00fc1130109007600484270026001400c84d315a6100421184d90262071c00e801f00c21c4a00fc81b104d00765ec8b8702fe316200cc009084e163400c84c507a1006e26b80088033002421184d907e20024269858d0026046421380050132026a009c0090b3e163421385eb07a2004a00accad197a02b465a40138012136421183f10012005400280130b1a134c2c48119013619dc1b640158012109c0028e930095004e004830d1c3a00242c6830d08022f9c63980088023134c004400b89b20026009801500521354005804d00623a340458425003e00540048b4b0626141400280a908ba2e2421782c516da1c04595840100460162004c035001600c400a84d5001600740028037002a0024008822b012a018403a4009801610d4028801d084a007c02680150116001401b856d005a017400d80bb0102143c03085350d4e1aa431c86911aba35640e584ad0012044403340158026002c0108029011e00c40028019011a0314026808b0d3609c400a80110102197c27f86af004a14d428481d88053002c014402b81ee35e200cc00b0052002c002801b0032020403080368037002c0124019803200840058013011e00c40058005006e15b40ba8071009a022c046869b0d4a0044284801a80330084009843d0626002c00c8175011e10b421780710706025c0b78031009a02341fe87a7038a00441c6828d020e363c11880908043008400c808f039a002c1fe808d00610086005801c803713fc0ec4019801600d4016400b8032002a007cbcf00de303a005c0130016006c2fb806c8017002c266800f0026021c03e80050f0e0cfc005808f0d36004427f802112c20b9a010c005085a2d64641401b9d1a006c01080050b1e012c19280128043003c043800f003600d4002800b099a023c175802b0096008402a8039007d00860028021007200ca010c021039a0ff4046802e8073003c029843f0b1e004c03f809c8057001405980c11d42017c03d83f900a632ea00dc00f00fa0bac0058577001e00141f8801b085a02f46418b59079e00445ff84de8037002c175801b0aee001404b808903fe0bb45e2802b14fa10ba015cd9102e6100c4b085dc80371334005400f80261f1c0248c2f006a13540478011001e2a9c08f400f8472011a005c019001e08e4023801b011e00d401e800f0102004423687c70a2a002c01c802a80371354007c0830032003c002805f0096006a041c00f000a3a3421a804b009101b60028428801f006401e806d014a0bfc007403d807a13f405f403d807a030c04184da8187030c063828b0bee004a063c6150187001400c8428817f13ec26d40bd819233da044c005009500f60848012800b107420f8005009210d400d4017970230c40bd8bcc800b107c00b80050106005c175800509aa10740e084cd00da003a00bc41d0051001601a841f000a023c00b810f007a1074018808d086a0084206803e807b023c2bc8005083a02241758e2d07e201f465480a1011a00f463340898802005e20f841d000a023c2018035067e022400b802107fa10d401e4089883a00d4044808f039a023c201833f07f902ee2bb847b09fa1c04137838f1641024604881508033108c00c8645002500662118221003102e65c08c99048e319a05bcc0d02aa312a019c435006500561bd8014816b0d4c00a40af86ae0052056c3730029029e1eb801481470ddc00a409f86f20052030c3590029015e0ae805680330a44009c013087200c401a80191d1a027c05180608033004c21c8048802700d40098e8d013e018400c80a3884a0cd204fc41d00c1011e0108435008d01c603880c2807b00f40e68046805300c421a8050802300440144095899a0202005c00b0eb1023e00580a6803f002c00f408980160432043c00b06750206005820080fb002c093407180162c92036c00b0dad0186005874480bf002c3d7405d80161dda02bc00b149d0156005895a80a3002c4f5404d801627fa024c00b1331011e0058904807b002c4aa4033801628c2018c00b13b100be0058a3a805b002c49d402b801624a2014c00b13f9009600589808043002c487401d801623ba00dc00b13510066005887e802f002c4684013801621b2008c00b137600443b6800b05f50046005848c801f002c09387848017161435c86390016083c0e28d590016007401a80168017002c007841d0049003e00580190022006c00a81811a1a2bc423a84d5057e0a0c67880ad010e107419b89aa8017004400a80350026002c007852f030211d427e84cd03b602f44d680ad010e161a007c0110026002c25c802b0022)) (q (ReplayFast.packedGroup 4 0x3e00580050022006400b888719a202ac5c786cd0b2e003a00ec00b00320fc40988012800f3b54003821d044608445da8bc315620002004c58d0011004e00484270012004c00880211962108c002801d1896007c0ba82cb00c2279a00fc0231622312c06d801f179a00ec00e8025186203e46bc4025803a0014625801f00462c4406d8bcd00762db40158c0c804700240088021196201ac2118005003e2f340948ed5043a088c5c084d70422319c64c8c4b008203fc0008063199a06a442d85d1181a02d407b805a803f002400f84d30043391470a842c803f32c403584011952026c76a8be3043a088c5c0821101a2319c05c8c99008a000442d80af07461af200ecc4b003a2c440a9815b02b22f342008101013635a420a83d4803b054c00e80b7179a013c5c18c991daa2e04108821d00022ac4633401d8012107c0048153084604a466684d701fd00662138008802f108c004400f801e079c589401380120c0400c8013002e184c75c40178012167c7438009002e108c00583f0802f00240098119084e007400b801f09b200943ee88cf0226210a00fc00900ca237a00bc009003a004c2118073001200742698019067e004c213842309ae009414e8017022609d441f884100a609c200ec00900320cfc0098119084e108c00e857309ae) (ReplayFast.packedGroup 3 0x9002e001400c801b0006000401a842f01260032001c001006a01ec0064001800a00640018017003a00640078043002600140088019001e061c76a800b0422088c10e80011682007c0108015000e31046228b67186601dc0138583189d005600c8ed518122d3c6018bf500ee009c2c18c10800f001400c81871daa05540038c9516f62f2463180271336160c00a400780321004003402198163294623840102aa2f2a00fc069015a2df464b8c65073e0114123862f014e1af2007c00500222ecc2008bd7001e004c04d809f1c8a39c458985971629))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26244 : (runProg 6 (evenMask 217) (s26244,get4 s26244 0) p26244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h63 h64 h80 h84 h93 h100 h102 h106 h108 h109 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4832 u32 32),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z969,(R (R Z5654 u100 100) u102 102),Z969,Z969⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7231,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3443⟩,⟨⟨(R u84 Z179 84),(R (R Z4991 u100 100) u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1210,(R Z6721 u28 28),Z1210,Z1210⟩,⟨(R u121 Z2550 121),Z7605,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R u65 Z415 65),(R Z5263 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1438 84),Z6831,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2809 126),(R Z4062 u27 27)⟩,⟨⟨(R u46 Z667 46),(R (R Z5441 u27 27) u32 32),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6996 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4479 u100 100)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4869,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5690 u100 100),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7294 u80 80),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3506⟩,⟨⟨Z287,Z5025,Z287,Z287⟩,⟨(R u57 (R u29 Z1242 29) 57),Z6745,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2629,Z7713,Z2629,Z2629⟩,Z3824⟩,⟨⟨Z478,(R Z5320 u27 27),Z478,Z478⟩,⟨(R (R Z1656 u80 80) u95 95),Z6863,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,Z2863,Z4226⟩,⟨⟨(R Z780 u15 15),(R Z5478 u27 27),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u46 Z1939 46),Z7063,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u126 Z3304 126),Z4650⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4932,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,(R Z5740 u102 102),Z1077,Z1077⟩,⟨(R u63 Z2409 63),(R (R Z7434 u28 28) u80 80),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3591⟩,⟨⟨(R u71 Z326 71),Z5052,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1322,Z6771,Z1322,Z1322⟩,⟨Z2655,Z7800,Z2655,Z2655⟩,Z3863⟩,⟨⟨Z523,(R Z5356 u100 100),Z523,Z523⟩,⟨Z1715,Z6893,Z1715,Z1715⟩,(R u116 Z2911 116),Z4295⟩,⟨⟨(R u65 Z856 65),(R (R Z5591 u32 32) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),Z7111,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351,Z4735⟩⟩,⟨⟨⟨Z87,(R Z4957 u27 27),Z87,Z87⟩,⟨Z1126,Z5848,Z1126,Z1126⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7502 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3661⟩,⟨⟨(R u7 Z342 7),(R (R Z5235 u32 32) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1392 u95 95),Z6798,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2740 u54 54) u61 61),Z3974⟩,⟨⟨(R u108 Z582 108),Z5399,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1789,(R Z6932 u80 80),Z1789,Z1789⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4423 u32 32) u100 100)⟩,⟨⟨(R u84 Z901 84),(R Z5621 u32 32),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2047,(R Z7178 u28 28),Z2047,Z2047⟩,Z3388,(R Z4784 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4838 u100 100) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),(R (R Z5659 u100 100) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2207,(R Z7249 u28 28),Z2207,Z2207⟩,Z3470⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4997 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1217,Z6728,Z1217,Z1217⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7615,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u65 Z427 65),Z5292,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1539 126),Z6838,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2825,Z4094⟩,⟨⟨Z695,(R (R Z5451 u27 27) u100 100),Z695,Z695⟩,⟨(R Z1897 u45 45),Z7019,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u116 (R u108 Z3105 108) 116),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5699 u100 100),Z1023,Z1023⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z7322 u28 28),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3528⟩,⟨⟨(R Z296 u102 102),Z5037,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u121 Z1271 121),Z6750,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2635 u52 52),(R Z7743 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3828⟩,⟨⟨(R u106 Z482 106),(R Z5325 u27 27),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u1 Z1663 1),Z6869,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2874,Z4246⟩,⟨⟨(R u1 Z814 1),(R Z5492 u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),(R Z7071 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317,Z4662⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4939 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5750 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u109 Z2431 109),(R (R Z7447 u28 28) u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3620⟩,⟨⟨(R u71 Z330 71),(R Z5197 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1336 u122 122),(R Z6780 u80 80),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2665,Z3880⟩,⟨⟨Z540,(R Z5364 u102 102),Z540,Z540⟩,⟨(R u106 Z1746 106),Z6898,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u116 Z2922 116),(R (R Z4326 u27 27) u102 102)⟩,⟨⟨Z873,(R (R Z5595 u32 32) u100 100),Z873,Z873⟩,⟨(R u71 Z2019 71),(R Z7129 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357,Z4744⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4962 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z5857,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2515 57),Z7541,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3672⟩,⟨⟨(R u71 Z363 71),(R Z5241 u32 32),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1423,Z6807,Z1423,Z1423⟩,Z2755,(R Z4001 u100 100)⟩,⟨⟨(R Z593 u80 80),Z5408,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1813 u100 100),(R Z6939 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3021 57),(R (R Z4428 u32 32) u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z5633 u32 32),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2053,(R Z7191 u80 80),Z2053,Z2053⟩,Z3415,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4846 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5674 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u108 Z2222 108),(R Z7256 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3489⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5005 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1222,Z6734,Z1222,Z1222⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7651 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3787⟩,⟨⟨Z443,Z5299,Z443,Z443⟩,⟨(R u126 Z1545 126),(R Z6843 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2831,Z4103⟩,⟨⟨(R Z703 u110 110),(R (R Z5458 u27 27) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1920 u102 102),Z7045,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u126 Z3203 126),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4901,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5723 u102 102),Z1053,Z1053⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7357 u28 28),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z5042,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1288,(R Z6754 u28 28),Z1288,Z1288⟩,⟨(R u116 Z2642 116),(R Z7749 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3833⟩,⟨⟨(R u106 Z486 106),(R Z5345 u32 32),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2878,(R Z4265 u100 100)⟩,⟨⟨(R u1 Z827 1),(R Z5497 u27 27),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),(R Z7077 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3321,Z4679⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4945,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5802,Z1108,Z1108⟩,⟨Z2454,(R Z7461 u80 80),Z2454,Z2454⟩,Z3642⟩,⟨⟨Z334,Z5206,Z334,Z334⟩,⟨(R Z1340 u122 122),(R Z6785 u80 80),(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R u116 (R u84 Z2699 84) 116),Z3899⟩,⟨⟨Z545,(R Z5369 u102 102),Z545,Z545⟩,⟨Z1767,Z6909,Z1767,Z1767⟩,(R u57 Z2941 57),(R Z4347 u27 27)⟩,⟨⟨Z884,(R (R Z5602 u32 32) u102 102),Z884,Z884⟩,⟨Z2024,Z7145,Z2024,Z2024⟩,Z3375,Z4768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4980 u32 32) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5869,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2524 57),(R Z7578 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3692⟩,⟨⟨(R u71 Z370 71),(R (R Z5247 u100 100) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1428 84),Z6812,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2766 u125 125),Z4014⟩,⟨⟨(R u109 Z632 109),(R (R (R Z5431 u27 27) u32 32) u100 100),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1817,Z6964,Z1817,Z1817⟩,(R u121 Z3046 121),(R Z4451 u32 32)⟩,⟨⟨Z915,(R Z5640 u32 32),Z915,Z915⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z7197 u80 80),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3424,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4853 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1010 84),(R Z5678 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2233,Z7271,Z2233,Z2233⟩,Z3500⟩,⟨⟨Z247,(R Z5009 u102 102),Z247,Z247⟩,⟨(R u84 Z1227 84),Z6740,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u116 Z2602 116),(R Z7692 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3805⟩,⟨⟨Z472,(R (R Z5314 u27 27) u32 32),Z472,Z472⟩,⟨Z1650,Z6857,Z1650,Z1650⟩,(R Z2848 u23 23),(R Z4195 u27 27)⟩,⟨⟨(R u71 Z749 71),(R (R Z5462 u27 27) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u46 Z1929 46),Z7054,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4594⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4925 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z5735 u102 102),Z1072,Z1072⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7415 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3564⟩,⟨⟨(R u71 Z321 71),Z5047,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6759,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u116 Z2646 116),(R Z7758 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3859⟩,⟨⟨(R Z515 u15 15),(R Z5349 u32 32),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1701 65),Z6888,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4285⟩,⟨⟨(R u65 Z849 65),(R Z5503 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z7090,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328,Z4703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4950,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,Z5840,Z1121,Z1121⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7469 u80 80),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3649⟩,⟨⟨(R u7 Z338 7),(R Z5213 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1388 u95 95),(R Z6790 u80 80),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u116 (R u84 Z2710 84) 116),(R Z3931 u102 102)⟩,⟨⟨Z551,Z5387,Z551,Z551⟩,⟨Z1773,Z6919,Z1773,Z1773⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4361 u27 27)⟩,⟨⟨(R u84 Z892 84),(R (R Z5606 u32 32) u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2038,Z7153,Z2038,Z2038⟩,Z3382,Z4777⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4986 u32 32),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z6716 u80 80),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2542 121),(R Z7591 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨(R u1 Z392 1),(R Z5254 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1433,Z6821,Z1433,Z1433⟩,(R Z2771 u125 125),Z4038⟩,⟨⟨Z654,(R (R Z5437 u27 27) u32 32),Z654,Z654⟩,⟨Z1831,Z6987,Z1831,Z1831⟩,(R u121 Z3060 121),(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R (R (R Z942 u20 20) u23 23) u27 27),(R Z5645 u32 32),(R (R (R Z942 u20 20) u23 23) u27 27),(R (R (R Z942 u20 20) u23 23) u27 27)⟩,⟨(R Z2081 u100 100),(R Z7217 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3430,(R (R Z4826 u32 32) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4833 u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z998 84),(R (R Z5656 u100 100) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z7238 u28 28),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3445⟩,⟨⟨(R u84 Z184 84),(R Z4993 u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1212,Z6723,Z1212,Z1212⟩,⟨(R u121 Z2551 121),Z7607,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨(R u65 Z418 65),(R Z5265 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1443,Z6832,Z1443,Z1443⟩,(R u126 Z2813 126),(R Z4078 u102 102)⟩,⟨⟨Z683,(R (R (R Z5443 u27 27) u100 100) u102 102),Z683,Z683⟩,⟨Z1871,(R Z7000 u28 28),Z1871,Z1871⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4871,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5691 u100 100),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z7295 u80 80),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3517⟩,⟨⟨Z290,Z5026,Z290,Z290⟩,⟨(R u57 (R u29 Z1254 29) 57),Z6747,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2632,Z7715,Z2632,Z2632⟩,Z3825⟩,⟨⟨(R u106 Z479 106),(R Z5321 u27 27),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R Z1657 u80 80) u95 95),Z6864,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,Z2864,Z4230⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5488 u27 27),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u46 Z1942 46),(R Z7068 u80 80),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u126 Z3305 126),Z4651⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4934,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R Z5741 u102 102),Z1079,Z1079⟩,⟨(R (R Z2423 u15 15) u45 45),(R Z7437 u80 80),(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3593⟩,⟨⟨(R u71 Z327 71),(R Z5193 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1326,Z6772,Z1326,Z1326⟩,⟨Z2657,Z7826,Z2657,Z2657⟩,Z3866⟩,⟨⟨Z525,(R Z5358 u100 100),Z525,Z525⟩,⟨Z1724,Z6894,Z1724,Z1724⟩,(R u116 Z2916 116),Z4304⟩,⟨⟨Z859,(R (R Z5592 u32 32) u100 100),Z859,Z859⟩,⟨(R u71 Z2013 71),(R Z7118 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352,(R Z4739 u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4959 u27 27),Z88,Z88⟩,⟨Z1127,Z5850,Z1127,Z1127⟩,⟨Z2507,(R Z7523 u28 28),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u7 Z343 7),(R (R Z5236 u32 32) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1393 u95 95),Z6799,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R Z2741 u54 54) u61 61),Z3982⟩,⟨⟨(R u108 Z587 108),Z5400,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1790,(R Z6933 u80 80),Z1790,Z1790⟩,Z3018,(R (R Z4425 u32 32) u102 102)⟩,⟨⟨(R u84 Z902 84),(R Z5622 u32 32),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2048,Z7183,Z2048,Z2048⟩,Z3390,(R Z4786 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4842 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5660 u100 100) u102 102),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2209,(R Z7250 u28 28),Z2209,Z2209⟩,Z3471⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4998 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1219 84),Z6731,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7633 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u65 Z430 65),Z5293,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1541 126),(R Z6840 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2826,Z4095⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5452 u27 27) u100 100),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u109 Z1908 109),Z7028,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u116 (R u108 Z3114 108) 116),(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4887,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1032 29),(R Z5702 u100 100),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u109 Z2336 109),Z7325,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3531⟩,⟨⟨(R Z298 u102 102),Z5038,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1276 121),Z6751,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2637 u52 52),(R Z7745 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3829⟩,⟨⟨Z483,(R (R Z5340 u32 32) u100 100),Z483,Z483⟩,⟨(R u1 Z1666 1),Z6875,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2875 u127 127),(R Z4253 u27 27)⟩,⟨⟨(R u1 Z817 1),(R Z5494 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R (R Z7072 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318,Z4666⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4940 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5796,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u109 Z2438 109),(R (R Z7448 u28 28) u80 80),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3633⟩,⟨⟨(R u71 Z331 71),Z5201,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1337 u122 122),(R Z6781 u80 80),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R u116 Z2693 116),Z3881⟩,⟨⟨Z541,(R Z5366 u102 102),Z541,Z541⟩,⟨(R u106 Z1758 106),Z6900,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u116 Z2923 116),(R (R Z4327 u27 27) u102 102)⟩,⟨⟨Z881,(R (R Z5596 u32 32) u100 100),Z881,Z881⟩,⟨(R u71 Z2021 71),(R Z7130 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359,Z4745⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4963 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z5860,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2516 57),Z7547,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3689⟩,⟨⟨(R u71 Z364 71),(R Z5242 u32 32),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1425 84),(R Z6808 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2757,(R Z4002 u100 100)⟩,⟨⟨Z599,Z5409,Z599,Z599⟩,⟨(R Z1814 u100 100),(R Z6941 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4434 u32 32)⟩,⟨⟨(R u84 Z906 84),(R Z5636 u32 32),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2054,(R (R Z7192 u28 28) u80 80),Z2054,Z2054⟩,Z3417,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4847 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5675 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z2223 108),Z7265,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3491⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5006 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1223,Z6735,Z1223,Z1223⟩,⟨(R u116 Z2590 116),Z7662,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨Z452,Z5303,Z452,Z452⟩,⟨(R u126 Z1546 126),(R Z6845 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u63 Z2833 63),Z4112⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5459 u27 27) u102 102),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1925,Z7046,Z1925,Z1925⟩,(R u126 Z3208 126),(R Z4542 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4921,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R Z5732 u102 102),Z1056,Z1056⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z7401 u28 28) u80 80),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3548⟩,⟨⟨(R u71 Z318 71),Z5043,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1296,Z6756,Z1296,Z1296⟩,⟨(R u116 Z2643 116),(R Z7751 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3835⟩,⟨⟨Z487,(R Z5346 u32 32),Z487,Z487⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2888,(R Z4266 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5499 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z7079 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3325,Z4686⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4946,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z5808,Z1110,Z1110⟩,⟨(R u46 Z2456 46),(R Z7463 u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3644⟩,⟨⟨(R u7 Z335 7),(R (R Z5209 u27 27) u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z6786 u80 80),Z1369,Z1369⟩,(R u116 (R u84 Z2701 84) 116),(R Z3915 u27 27)⟩,⟨⟨Z546,(R Z5370 u102 102),Z546,Z546⟩,⟨Z1768,Z6910,Z1768,Z1768⟩,(R u57 Z2945 57),(R Z4350 u27 27)⟩,⟨⟨(R Z885 u20 20),(R (R Z5603 u32 32) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2030,Z7147,Z2030,Z2030⟩,Z3376,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4982 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,Z6713,Z1182,Z1182⟩,⟨(R u121 Z2535 121),Z7581,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨(R Z386 u80 80),(R Z5249 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u84 Z1429 84),Z6813,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2767 u125 125),Z4022⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5432 u27 27) u32 32) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1819,Z6965,Z1819,Z1819⟩,(R u121 Z3048 121),(R Z4462 u32 32)⟩,⟨⟨Z917,(R Z5641 u32 32),Z917,Z917⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7199 u80 80),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3425,(R (R Z4800 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4854 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5687 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2241 u105 105),Z7273,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3501⟩,⟨⟨Z268,(R Z5010 u102 102),Z268,Z268⟩,⟨Z1228,Z6741,Z1228,Z1228⟩,⟨(R Z2611 u122 122),(R Z7696 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3806⟩,⟨⟨(R u106 Z473 106),(R (R Z5315 u27 27) u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1653 u80 80) u95 95),Z6858,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,Z2852,(R Z4208 u100 100)⟩,⟨⟨Z771,(R Z5474 u27 27),Z771,Z771⟩,⟨Z1931,Z7055,Z1931,Z1931⟩,(R u126 Z3301 126),Z4602⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4926 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u93 93),(R Z5736 u102 102),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R Z7416 u80 80),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,Z3568⟩,⟨⟨(R u71 Z322 71),Z5048,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6761,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2647 116),(R Z7760 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3860⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5350 u32 32),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2905 116),Z4286⟩,⟨⟨(R u65 Z851 65),(R Z5504 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z7097 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3335,Z4704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4953 u27 27) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z5841,Z1123,Z1123⟩,⟨(R u108 Z2485 108),(R Z7471 u80 80),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3651⟩,⟨⟨(R u7 Z339 7),(R Z5215 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1389 u95 95),(R Z6792 u80 80),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u116 (R Z2713 u100 100) 116),Z3939⟩,⟨⟨Z557,Z5388,Z557,Z557⟩,⟨Z1779,Z6920,Z1779,Z1779⟩,(R u121 Z2955 121),(R Z4362 u27 27)⟩,⟨⟨(R u84 Z894 84),(R Z5618 u32 32),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z2041,Z7155,Z2041,Z2041⟩,Z3384,Z4779⟩⟩,⟨⟨⟨Z163,(R Z4987 u32 32),Z163,Z163⟩,⟨(R (R Z1206 u23 23) u32 32),Z6717,(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u121 Z2544 121),(R Z7592 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩,⟨⟨(R u1 Z398 1),(R Z5255 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1434 84),Z6822,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 Z2800 126),Z4042⟩,⟨⟨Z657,(R (R Z5438 u27 27) u32 32),Z657,Z657⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6993 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R Z3069 u127 127),(R (R Z4472 u100 100) u102 102)⟩,⟨⟨(R u84 Z945 84),(R Z5647 u32 32),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7219,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z3434,(R (R Z4827 u32 32) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4835 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5657 u100 100) u102 102),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z2189,Z7241,Z2189,Z2189⟩,Z3446⟩,⟨⟨(R Z189 u100 100),(R Z4995 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1213 84),Z6724,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2556,Z7609,Z2556,Z2556⟩,Z3776⟩,⟨⟨(R u65 Z421 65),(R Z5266 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 (R u29 Z1461 29) 31),Z6834,(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,(R u126 Z2816 126),Z4086⟩,⟨⟨Z684,(R (R Z5447 u27 27) u100 100),Z684,Z684⟩,⟨(R Z1893 u45 45),Z7011,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5695 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7300 u80 80),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3519⟩,⟨⟨Z294,Z5027,Z294,Z294⟩,⟨(R u121 Z1265 121),Z6748,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2633,(R Z7741 u28 28),Z2633,Z2633⟩,Z3826⟩,⟨⟨Z480,(R Z5323 u27 27),Z480,Z480⟩,⟨(R Z1658 u80 80),Z6866,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2872 u127 127),Z4234⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5490 u27 27),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1947 u54 54),(R Z7069 u80 80),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u126 Z3306 126),Z4654⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4935,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5745 u102 102),Z1082,Z1082⟩,⟨(R u109 Z2428 109),(R (R Z7445 u28 28) u80 80),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3594⟩,⟨⟨(R u71 Z328 71),(R Z5195 u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1328,Z6774,Z1328,Z1328⟩,Z2658,Z3868⟩,⟨⟨Z535,(R Z5359 u100 100),Z535,Z535⟩,⟨Z1728,Z6895,Z1728,Z1728⟩,(R u116 Z2917 116),Z4306⟩,⟨⟨Z864,(R (R Z5593 u32 32) u100 100),Z864,Z864⟩,⟨(R u71 Z2016 71),Z7120,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4960 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1128,Z5853,Z1128,Z1128⟩,⟨(R u57 Z2509 57),(R Z7524 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u7 Z344 7),(R Z5238 u32 32),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1421,Z6801,Z1421,Z1421⟩,(R (R Z2743 u54 54) u61 61),Z3986⟩,⟨⟨(R u108 Z588 108),Z5401,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1791,(R Z6934 u80 80),Z1791,Z1791⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4426 u32 32) u102 102)⟩,⟨⟨(R u84 Z903 84),(R Z5623 u32 32),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2049,(R Z7188 u80 80),Z2049,Z2049⟩,Z3412,(R Z4787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4844 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1004 84),(R (R Z5661 u100 100) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2210 u44 44),(R Z7252 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3472⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4999 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1220 84),Z6732,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7644 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3784⟩,⟨⟨(R Z436 u105 105),Z5295,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u126 Z1542 126),(R Z6841 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u63 Z2827 63),Z4100⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5455 u27 27) u102 102),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u109 Z1911 109),Z7042,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4892,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1046 u23 23),(R Z5705 u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7333 u28 28),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3545⟩,⟨⟨(R u7 Z306 7),Z5039,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z6752,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2638 u52 52),(R Z7747 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3830⟩,⟨⟨(R u106 Z484 106),(R (R Z5341 u32 32) u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u1 Z1668 1),Z6877,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2876 u127 127),(R Z4255 u27 27)⟩,⟨⟨(R u1 Z823 1),(R Z5495 u27 27),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R Z7074 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319,Z4667⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4941 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5797,Z1105,Z1105⟩,⟨(R u109 Z2440 109),(R (R Z7450 u28 28) u80 80),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3635⟩,⟨⟨(R u71 Z332 71),Z5203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1338 u122 122),(R Z6782 u80 80),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u116 (R u84 Z2696 84) 116),Z3883⟩,⟨⟨Z543,(R Z5367 u102 102),Z543,Z543⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6902 u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2928,(R Z4342 u27 27)⟩,⟨⟨Z882,(R (R Z5599 u32 32) u102 102),Z882,Z882⟩,⟨(R u71 Z2022 71),(R Z7132 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372,Z4748⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4964 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),Z5864,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),Z7549,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨(R u71 Z366 71),(R Z5244 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1426,Z6810,Z1426,Z1426⟩,Z2758,(R Z4003 u100 100)⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z5412,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R Z1815 u100 100),Z6954,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4442 u32 32)⟩,⟨⟨Z909,(R Z5638 u32 32),Z909,Z909⟩,⟨Z2055,(R Z7194 u80 80),Z2055,Z2055⟩,Z3418,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4850 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1008 84),(R Z5676 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z2224 108),Z7267,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3495⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5007 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1225 84),Z6737,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u116 Z2598 116),(R Z7689 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3801⟩,⟨⟨(R Z462 u42 42),Z5304,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1547 u93 93),(R Z6847 u28 28),(R Z1547 u93 93),(R Z1547 u93 93)⟩,(R u63 Z2836 63),Z4115⟩,⟨⟨(R u71 Z742 71),(R (R Z5460 u27 27) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u46 Z1926 46),Z7048,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4546 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4922 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1062,(R Z5733 u102 102),Z1062,Z1062⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7406 u80 80),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3550⟩,⟨⟨(R u71 Z319 71),Z5044,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6757,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2644 116),(R Z7753 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3854⟩,⟨⟨Z497,(R Z5347 u32 32),Z497,Z497⟩,⟨(R u65 Z1695 65),(R Z6886 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4270 u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z5500 u27 27),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1993 7),(R Z7085 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326,Z4688⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z5838,Z1112,Z1112⟩,⟨Z2463,(R Z7465 u80 80),Z2463,Z2463⟩,Z3645⟩,⟨⟨(R u7 Z336 7),(R (R Z5210 u27 27) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R Z6787 u80 80),Z1370,Z1370⟩,(R u116 (R u84 Z2705 84) 116),(R Z3923 u32 32)⟩,⟨⟨Z547,(R Z5371 u102 102),Z547,Z547⟩,⟨Z1770,Z6912,Z1770,Z1770⟩,(R u57 Z2946 57),(R Z4351 u27 27)⟩,⟨⟨(R Z887 u20 20),(R (R Z5604 u32 32) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2035,Z7149,Z2035,Z2035⟩,Z3378,(R Z4773 u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4984 u32 32),Z141,Z141⟩,⟨Z1198,Z6714,Z1198,Z1198⟩,⟨(R u121 Z2538 121),(R Z7589 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3716⟩,⟨⟨Z387,(R Z5251 u100 100),Z387,Z387⟩,⟨(R u84 Z1431 84),Z6815,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2769 u125 125),Z4026⟩,⟨⟨Z652,(R (R Z5434 u27 27) u32 32),Z652,Z652⟩,⟨Z1822,(R Z6972 u28 28),Z1822,Z1822⟩,(R u121 Z3058 121),(R Z4463 u32 32)⟩,⟨⟨(R (R (R Z938 u20 20) u23 23) u27 27),(R Z5643 u32 32),(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7205 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3427,(R (R Z4801 u27 27) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4856 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5688 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z7275,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3503⟩,⟨⟨Z269,Z5023,Z269,Z269⟩,⟨Z1232,Z6742,Z1232,Z1232⟩,⟨Z2613,Z7705,Z2613,Z2613⟩,Z3818⟩,⟨⟨(R u106 Z476 106),(R (R Z5316 u27 27) u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1654 u95 95),Z6860,(R Z1654 u95 95),(R Z1654 u95 95)⟩,Z2854,(R Z4210 u102 102)⟩,⟨⟨Z776,(R Z5475 u27 27),Z776,Z776⟩,⟨(R u46 Z1935 46),Z7056,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z3302 126),Z4610⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4930,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u93 93),(R Z5738 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2401,(R Z7418 u80 80),Z2401,Z2401⟩,Z3570⟩,⟨⟨(R u71 Z324 71),Z5049,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1315,Z6763,Z1315,Z1315⟩,⟨(R u116 Z2649 116),(R Z7762 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3861⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z5352 u100 100) u102 102),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R Z1706 u105 105),Z6890,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u116 Z2909 116),Z4287⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5587 u32 32) u100 100) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z7100,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3337,Z4712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4954 u27 27) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z5843,Z1124,Z1124⟩,⟨(R u108 Z2486 108),(R Z7491 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3656⟩,⟨⟨(R u7 Z340 7),(R Z5216 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u95 95),Z6794,(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2719,Z3947⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5397,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1787,Z6925,Z1787,Z1787⟩,(R u121 Z2957 121),(R Z4363 u27 27)⟩,⟨⟨Z897,(R Z5619 u32 32),Z897,Z897⟩,⟨Z2042,Z7164,Z2042,Z2042⟩,Z3385,Z4781⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4988 u32 32),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),Z6719,(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R u121 Z2547 121),(R Z7594 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩,⟨⟨(R u1 Z401 1),(R Z5261 u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1435 84),Z6824,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2803 126),Z4044⟩,⟨⟨(R u46 Z659 46),(R (R Z5439 u27 27) u32 32),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6994 u28 28),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3071,(R Z4477 u100 100)⟩,⟨⟨(R u84 Z948 84),(R Z5648 u32 32),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2097 57),Z7220,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3437,(R Z4829 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4836 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1001 84),(R (R Z5658 u100 100) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2204,Z7243,Z2204,Z2204⟩,Z3469⟩,⟨⟨Z194,(R Z4996 u100 100),Z194,Z194⟩,⟨(R u84 Z1215 84),Z6726,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2560,Z7613,Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u65 Z424 65),Z5280,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z6836,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,(R Z2821 u102 102),Z4093⟩,⟨⟨Z686,(R (R Z5448 u27 27) u100 100),Z686,Z686⟩,⟨Z1894,Z7017,Z1894,Z1894⟩,(R u108 Z3103 108),(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z5698 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z7302 u80 80),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3521⟩,⟨⟨(R Z295 u102 102),Z5036,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u121 Z1270 121),(R Z6749 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2634 u52 52),(R Z7742 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3827⟩,⟨⟨(R u106 Z481 106),(R Z5324 u27 27),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1659,Z6868,Z1659,Z1659⟩,(R Z2873 u127 127),Z4244⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5491 u27 27),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1977,(R Z7070 u80 80),Z1977,Z1977⟩,(R Z3315 u127 127),Z4655⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4937 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,(R Z5748 u102 102),Z1088,Z1088⟩,⟨(R u109 Z2429 109),(R (R Z7446 u28 28) u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3613⟩,⟨⟨(R u71 Z329 71),(R Z5196 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1331,(R Z6779 u80 80),Z1331,Z1331⟩,Z2659,Z3875⟩,⟨⟨Z538,(R Z5360 u100 100),Z538,Z538⟩,⟨(R Z1734 u42 42),Z6896,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u116 Z2921 116),(R (R Z4322 u27 27) u100 100)⟩,⟨⟨Z871,(R (R Z5594 u32 32) u100 100),Z871,Z871⟩,⟨(R u71 Z2018 71),Z7123,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355,Z4742⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4961 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z5854,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2512 57),(R Z7526 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u71 Z361 71),(R Z5240 u32 32),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1422 84),Z6805,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2744 u54 54) u61 61),(R Z3998 u32 32)⟩,⟨⟨(R u108 Z592 108),Z5404,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1805,(R (R Z6936 u28 28) u80 80),Z1805,Z1805⟩,(R u57 Z3020 57),(R (R Z4427 u32 32) u102 102)⟩,⟨⟨(R u84 Z904 84),(R Z5632 u32 32),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2052,(R Z7189 u80 80),Z2052,Z2052⟩,Z3413,(R Z4788 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4845 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5673 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 Z2220 108),(R Z7254 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3488⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5000 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1221 84),(R Z6733 u80 80),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7647 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3786⟩,⟨⟨Z440,Z5296,Z440,Z440⟩,⟨(R u126 Z1544 126),(R Z6842 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u63 Z2830 63),Z4102⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5457 u27 27) u102 102),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u109 Z1914 109),(R Z7043 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 Z3201 126),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4899,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1050,(R Z5720 u102 102),Z1050,Z1050⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7355 u28 28),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3546⟩,⟨⟨(R u7 Z310 7),Z5040,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1282 u93 93),Z6753,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u116 Z2640 116),(R Z7748 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3831⟩,⟨⟨(R u106 Z485 106),(R Z5343 u32 32),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u1 Z1672 1),Z6882,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2877 u127 127),(R Z4263 u32 32)⟩,⟨⟨(R u1 Z825 1),(R Z5496 u27 27),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),(R Z7075 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3320,Z4668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4943,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5800,Z1107,Z1107⟩,⟨(R Z2452 u127 127),(R (R Z7452 u28 28) u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3641⟩,⟨⟨(R u71 Z333 71),Z5205,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1339 u122 122),(R (R Z6783 u28 28) u80 80),(R Z1339 u122 122),(R Z1339 u122 122)⟩,(R u116 Z2697 116),Z3895⟩,⟨⟨Z544,(R Z5368 u102 102),Z544,Z544⟩,⟨Z1765,(R Z6907 u28 28),Z1765,Z1765⟩,(R u57 Z2939 57),(R Z4343 u27 27)⟩,⟨⟨Z883,(R (R Z5601 u32 32) u102 102),Z883,Z883⟩,⟨(R u71 Z2023 71),(R Z7134 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373,Z4749⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4979 u32 32) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),Z5866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2521 57),(R Z7568 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3691⟩,⟨⟨(R u71 Z367 71),(R Z5245 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1427,Z6811,Z1427,Z1427⟩,Z2761,(R Z4006 u102 102)⟩,⟨⟨(R u109 Z629 109),Z5413,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1816 u100 100),(R Z6961 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3032 57),(R Z4443 u32 32)⟩,⟨⟨Z910,(R Z5639 u32 32),Z910,Z910⟩,⟨Z2064,(R Z7195 u80 80),Z2064,Z2064⟩,Z3422,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4852 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5677 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u108 Z2225 108),Z7269,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3498⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5008 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1226 84),(R Z6738 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u116 Z2599 116),(R Z7690 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3803⟩,⟨⟨(R u106 Z470 106),Z5307,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1643,Z6856,Z1643,Z1643⟩,Z2837,Z4191⟩,⟨⟨(R u71 Z746 71),(R (R Z5461 u27 27) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,Z7050,Z1928,Z1928⟩,(R u63 (R u31 Z3231 31) 63),(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4924 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),(R Z5734 u102 102),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7413 u28 28) u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3563⟩,⟨⟨(R u71 Z320 71),Z5045,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6758,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2645 116),(R Z7754 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3858⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5348 u32 32),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u65 Z1698 65),Z6887,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4271 u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z5501 u27 27),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z7088,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3327,Z4698⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4949,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z5839,Z1118,Z1118⟩,⟨(R u46 Z2469 46),(R Z7467 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3647⟩,⟨⟨(R u7 Z337 7),(R (R Z5211 u27 27) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R Z6788 u80 80),Z1375,Z1375⟩,(R u116 (R u84 Z2707 84) 116),(R Z3927 u100 100)⟩,⟨⟨Z548,Z5385,Z548,Z548⟩,⟨Z1771,Z6918,Z1771,Z1771⟩,(R u57 Z2947 57),(R Z4358 u27 27)⟩,⟨⟨(R u84 Z891 84),(R (R Z5605 u32 32) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2036,Z7152,Z2036,Z2036⟩,Z3380,Z4775⟩⟩,⟨⟨⟨Z159,(R Z4985 u32 32),Z159,Z159⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),Z6715,(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3742⟩,⟨⟨(R u1 Z389 1),(R Z5253 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1432,Z6818,Z1432,Z1432⟩,(R Z2770 u125 125),Z4030⟩,⟨⟨Z653,(R (R Z5436 u27 27) u32 32),Z653,Z653⟩,⟨Z1825,(R Z6982 u28 28),Z1825,Z1825⟩,(R u121 Z3059 121),(R Z4464 u32 32)⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5644 u32 32),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R Z2080 u102 102),Z7210,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3428,(R Z4811 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4857 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),(R Z5689 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z7293 u80 80),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3505⟩,⟨⟨Z270,Z5024,Z270,Z270⟩,⟨Z1235,Z6743,Z1235,Z1235⟩,⟨Z2626,Z7707,Z2626,Z2626⟩,Z3823⟩,⟨⟨Z477,(R Z5318 u27 27),Z477,Z477⟩,⟨(R (R Z1655 u80 80) u95 95),Z6862,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,Z2855,Z4218⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5476 u27 27),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1937,Z7061,Z1937,Z1937⟩,(R u126 Z3303 126),Z4614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4931,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R Z5739 u102 102),Z1076,Z1076⟩,⟨(R u63 Z2407 63),(R Z7427 u80 80),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3589⟩,⟨⟨(R u71 Z325 71),Z5051,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1317,(R Z6764 u80 80),Z1317,Z1317⟩,⟨Z2652,Z7798,Z2652,Z2652⟩,Z3862⟩,⟨⟨Z522,(R Z5354 u100 100),Z522,Z522⟩,⟨Z1712,(R Z6891 u28 28),Z1712,Z1712⟩,(R u116 Z2910 116),Z4291⟩,⟨⟨(R u65 Z854 65),(R (R Z5589 u32 32) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),Z7102,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341,Z4734⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4955 u27 27) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z5845,Z1125,Z1125⟩,⟨(R u108 Z2497 108),Z7494,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3658⟩,⟨⟨(R u7 Z341 7),(R Z5219 u27 27),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1391,Z6795,Z1391,Z1391⟩,Z2735,Z3955⟩,⟨⟨(R u108 Z581 108),Z5398,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1788,Z6927,Z1788,Z1788⟩,(R u121 Z2962 121),(R (R Z4422 u32 32) u100 100)⟩,⟨⟨Z899,(R Z5620 u32 32),Z899,Z899⟩,⟨Z2044,Z7166,Z2044,Z2044⟩,Z3386,Z4782⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4989 u32 32),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1209 84),Z6720,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2548 121),(R Z7596 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩,⟨⟨(R u1 Z402 1),(R Z5262 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1437 84),(R Z6829 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z2807 126),Z4060⟩,⟨⟨Z663,(R (R Z5440 u27 27) u32 32),Z663,Z663⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6995 u28 28),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4478 u100 100)⟩,⟨⟨(R u84 Z952 84),(R Z5650 u32 32),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2099 57),Z7222,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3441,(R Z4831 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26244 ok26244)
