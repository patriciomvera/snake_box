import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s38652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98961818288139) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 1035927976699035702) (lf 11476983971) (lf 11476983971)) (node (lf 9371810785588751483038) (lf 8855446081551400173658) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101321425) (lf 6272640663966070390804) (lf 15101321425) (lf 15101321425))) (node (node (lf 9731907717) (lf 954875280248963148) (lf 9731907717) (lf 9731907717)) (node (lf 58827831894059) (lf 136351924797498) (lf 58827831894059) (lf 58827831894059)) (node (lf 56629748359235) (lf 7453151213295266594824) (lf 56629748359235) (lf 56629748359235)) (node (lf 129207784521898) (lf 828755799991205910) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940553) (lf 1116991675177533484) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 1053954470104891464) (lf 132503030849709) (lf 132503030849709)) (node (lf 1695823) (lf 7305766411889671651336) (lf 1695823) (lf 1695823)) (node (lf 140204243140798) (lf 891813892027105312) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738707987) (lf 8043645206227906461748) (lf 50031738707987) (lf 50031738707987)) (node (lf 136902151184567) (lf 9371972922318135263308) (lf 136902151184567) (lf 136902151184567)) (node (lf 5704810516) (lf 747674511339733004) (lf 5704810516) (lf 5704810516)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 136351656099847) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 1026920777310191670) (lf 11611185315) (lf 11611185315)) (node (lf 12953526433) (lf 8634112177562782056544) (lf 12953526433) (lf 12953526433)) (node (lf 15772475619) (lf 7674638249566820237332) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552835717) (lf 1008922871206674439) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 1144050657277231162) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 7231817306008113594376) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361578709332299202606) (lf 882787997719232534) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013723795) (lf 981879282807144492) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 128649974693960) (lf 3959857203) (lf 3959857203)) (node (lf 14966972615) (lf 6051198665889813790732) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 7674638258362913259556) (lf 3293449) (lf 3293449))) (node (node (lf 1744994316) (lf 8043735278220454035508) (lf 1744994316) (lf 1744994316)) (node (lf 12819325099) (lf 8486484175180238897236) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 999900281742016524) (lf 1794139) (lf 1794139)) (node (lf 3178833) (lf 936856486981271620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 954868679756480523) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 1117021362663014454) (lf 56628540203047) (lf 56628540203047)) (node (lf 8338874188302428700867) (lf 1144050660095803492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 7453376399873705295892) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 16644104278) (lf 1187979) (lf 1187979)) (node (lf 11611185293) (lf 8265096213702441074752) (lf 11611185293) (lf 11611185293)) (node (lf 120410416455883) (lf 720650714552205320) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023651) (lf 7231916395095520575514) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 8486457131592242069548) (lf 14295408773) (lf 14295408773)) (node (lf 3557179428) (lf 1053967664244621384) (lf 3557179428) (lf 3557179428)) (node (lf 101553901350691461298454544) (lf 828744804203675660) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 14966595743) (lf 1117012566435643444) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 9371981933915436531796) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 828744804740546580) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 8191246185913173721150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 119856096297032) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 1035930175722291258) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 7010393326728413020168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081637) (lf 6125039690877872898070) (lf 16712081637) (lf 16712081637))) (node (node (lf 1140957193) (lf 136354475016203) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 1117015865775882304) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921869) (lf 7231889363602151653384) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130743) (lf 7010501426313609642016) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458903) (lf 8855446056262632734764) (lf 12416458903) (lf 12416458903)) (node (lf 101717107859607) (lf 8486457149184428113996) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107603027) (lf 7010483400919983849484) (lf 6107603027) (lf 6107603027)) (node (lf 3227943) (lf 891813892698193962) (lf 3227943) (lf 3227943))) (node (node (lf 12953329823) (lf 837769592020877366) (lf 12953329823) (lf 12953329823)) (node (lf 96114251522628260181950494) (lf 1080987063388209238) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 6493974571253223391252) (lf 140202833862863) (lf 140202833862863)) (lf 1008900883859898412)))) (node (node (node (node (lf 548869) (lf 1035926877187244043) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 7822338321638029361206) (lf 15235113123) (lf 15235113123)) (node (lf 35738356162593) (lf 9371972930014716657754) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709957996704) (lf 7305658332095684329492) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 221195) (lf 1008918475777507404) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1117012566838296634) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630687883331) (lf 5682272789415183171592) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574823) (lf 7231916392896497319958) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7674638256168252833928) (lf 9371765739143089799212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 981901273039798344) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 855758703373565960) (lf 7449747535) (lf 7449747535)) (node (lf 3187075) (lf 7674701306558673305632) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 98961818452020) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515701) (lf 1117024662674341964) (lf 1515701) (lf 1515701)) (node (lf 117112082825364) (lf 7674611223571009454092) (lf 117112082825364) (lf 117112082825364)) (node (lf 3342661) (lf 855780693606121520) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 954865381221548043) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 8855419040162426601526) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 1117024664016519264) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 891813891221798932) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828891648401546) (lf 1026937272601968724) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055082509) (lf 981890277923422272) (lf 26941055082509) (lf 26941055082509)) (node (lf 43985364615176) (lf 8191047997842755108872) (lf 43985364615176) (lf 43985364615176)) (node (lf 7584202800) (lf 828750302701420570) (lf 7584202800) (lf 7584202800))) (node (node (lf 7748434236364146507923) (lf 1080958476085690412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 1008926169741606984) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 828743704692031500) (lf 53331750412361) (lf 53331750412361)) (node (lf 3244301) (lf 936849888569327652) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1117009267900710964) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 8412724220483030745172) (lf 105015911276715) (lf 105015911276715)) (node (lf 51683154018330) (lf 8191210129628363997196) (lf 51683154018330) (lf 51683154018330)) (node (lf 3342673) (lf 936857586492899398) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 136352327270411) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 7822284280641524072506) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530236715075) (lf 1117024664687607914) (lf 55530236715075) (lf 55530236715075)) (node (lf 531481387455791142) (lf 7674755343157132083220) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 8855392024062220468288) (lf 3288719399) (lf 3288719399)) (node (lf 129207314784459) (lf 7010501413119470108680) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859763) (lf 936849887898239002) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 1026915279752052780) (lf 1237015) (lf 1237015)) (node (lf 12148170917) (lf 1053968763756265544) (lf 12148170917) (lf 12148170917)) (node (lf 132506252353741) (lf 7674521151578461880332) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195163) (lf 936849888703545382) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 8486529193584326639668) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956091) (lf 1117024663211212884) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 7674521155976508391444) (lf 69825498701911) (lf 69825498701911)) (node (lf 9060401163) (lf 936853183480332350) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 319495) (lf 125351037042699) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 1144016568389795898) (lf 11879620745) (lf 11879620745)) (node (lf 125908377247941) (lf 7674476113383164837896) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549855972) (lf 7231844335302459260950) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2214731785) (lf 136354743804004) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1117018064799170624) (lf 1450033) (lf 1450033)) (node (lf 43985633099788) (lf 7231916385199915925512) (lf 43985633099788) (lf 43985633099788)) (node (lf 1144050661371723958) (lf 828753601639006240) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12416458901) (lf 8634112148975479734316) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 1026932871938097228) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586627) (lf 7674566187574735667212) (lf 6107586627) (lf 6107586627)) (node (lf 3162411) (lf 7231979454286396899370) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 864791188845625398) (lf 15101075617) (lf 15101075617)) (node (lf 106115691372703) (lf 1053967664244621398) (lf 106115691372703) (lf 106115691372703)) (node (lf 1144037465621479630) (lf 7305631310497920057364) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 136350984929291)))) (node (node (node (node (lf 548875) (lf 136351522578484) (lf 548875) (lf 548875)) (node (lf 55528357404707) (lf 8043735279319965663286) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362469408) (lf 1117024663613866074) (lf 4362469408) (lf 4362469408)) (node (lf 6778806339) (lf 6494019607249497178132) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 136353133158476) (lf 1269899) (lf 1269899)) (node (lf 102816082649251) (lf 8486529196882861523002) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217821735768159698950) (lf 6493929528659879837704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833871) (lf 909828289865531414) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570207763) (lf 9371783753541599313964) (lf 5570207763) (lf 5570207763)) (node (lf 132503030833297) (lf 1053958868151468104) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 8191237162221244547104) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 1035926877187407924) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 2039993) (lf 1008922871206690900) (lf 2039993) (lf 2039993)) (node (lf 65426780905495) (lf 7305703363693911605260) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260743) (lf 7674755358550294872112) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 1053944576715079738) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 1117015865104793654) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (node (lf 6778798148) (lf 7305766418486741418004) (lf 6778798148) (lf 6778798148))) (node (node (lf 647185) (lf 1080980466318344203) (lf 647185) (lf 647185)) (node (lf 26391299260428) (lf 1053947873035092032) (lf 26391299260428) (lf 26391299260428)) (node (lf 58829979623499) (lf 6493974564656153624584) (lf 58829979623499) (lf 58829979623499)) (node (lf 16174940336) (lf 7305649328194964455450) (lf 16174940336) (lf 16174940336))) (node (node (lf 3556941829) (lf 8265060173910305767468) (lf 3556941829) (lf 3556941829)) (node (lf 12550856883) (lf 136354072313928) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 7453151215494289850380) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211535) (lf 7674701308757696561188) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1026919677798563892) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 8486529211176512684116) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 7674737324360576057356) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 111063023337546) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 112155286896651) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 8486367067296275890234) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 5534653800828964536328) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 936830093736149012) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302663) (lf 136354072715354) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 1026926274868330560) (lf 4228243499) (lf 4228243499)) (node (lf 129207314768067) (lf 7010510420318724866056) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800679) (lf 7305793443383040573466) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777044239291965446) (lf 8265123224305089069100) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 828761849185206420) (lf 1080992560946430024) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1080987069898670284) (lf 828747003226963980) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277089) (lf 855775196047982630) (lf 3277089) (lf 3277089))) (node (node (lf 4362346527) (lf 1117019163505508404) (lf 4362346527) (lf 4362346527)) (node (lf 69823350956079) (lf 1026940568519524438) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364451415) (lf 828747003763834900) (lf 69825364451415) (lf 69825364451415)) (node (lf 94562832187399) (lf 7674755369545411149892) (lf 94562832187399) (lf 94562832187399)))) (node (node (node (lf 1368199) (lf 131948912115719) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 1117004870256787514) (lf 1351817) (lf 1351817)) (node (lf 1026937276964839618) (lf 5682263782215928414216) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 60480320978986) (lf 828752501456273430) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 5436088337) (lf 136354878021734) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 1117021363334103104) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 855785093397463048) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438225983) (lf 828755800662294560) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1319049) (lf 1117024660526858284) (lf 1319049) (lf 1319049)) (node (lf 9076653869361651925158) (lf 8412724216084984234060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 7674584201973245181964) (lf 14295916691) (lf 14295916691)) (node (lf 3178801) (lf 7305793452179133595690) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 8412580088802280210486) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866551) (lf 136354877718614) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144037465621381278) (lf 720657311621971988) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 98965106786356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618528822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 8855392018564662329398) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691389105) (lf 8634103170363527299168) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 828759098391920660) (lf 15504023779) (lf 15504023779))) (node (node (lf 5167489029) (lf 116554004594699) (lf 5167489029) (lf 5167489029)) (node (lf 8633859947400709554314) (lf 1117019163908161594) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126457663250566) (lf 7674521149379438624776) (lf 126457663250566) (lf 126457663250566)) (node (lf 69826438291535) (lf 7305766419586253045782) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 1116998272247398444) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607889) (lf 119852807929928) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448519) (lf 8191291192222633558024) (lf 14027448519) (lf 14027448519)) (node (lf 3178761) (lf 8191291205416773091360) (lf 3178761) (lf 3178761))) (node (node (lf 1812111373) (lf 1144013269854912564) (lf 1812111373) (lf 1812111373)) (node (lf 34088820293658) (lf 136353669627988) (lf 34088820293658) (lf 34088820293658)) (node (lf 1843413) (lf 882806691430170636) (lf 1843413) (lf 1843413)) (node (lf 3195211) (lf 999903583229689918) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1089541) (lf 136351925231674) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1117018064128081974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 1117021365750022244) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 7453367392674450538516) (lf 15369789637) (lf 15369789637))) (node (node (lf 385055) (lf 119855827861590) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 7822338327135587500096) (lf 11611234469) (lf 11611234469)) (node (lf 99740291179273090748661770) (lf 7305631303900850290696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 7674593216869081333786) (lf 811091) (lf 811091))) (node (node (lf 12147925139) (lf 954857684774584364) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 1053965465221333064) (lf 12550824083) (lf 12550824083)) (node (lf 62127843385361) (lf 5903633720499123699724) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1144013269855027252) (lf 6375858207) (lf 6375858207)) (node (lf 1581237) (lf 9371972926716181774420) (lf 1581237) (lf 1581237)) (node (lf 122060489244826) (lf 6051207677487115059220) (lf 122060489244826) (lf 122060489244826)) (node (lf 3285391) (lf 7305793463174249873470) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 116553870278667) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 102260353335354) (lf 12416508069) (lf 12416508069)) (node (lf 55530236715013) (lf 6124949611188743929864) (lf 55530236715013) (lf 55530236715013)) (node (lf 1892581) (lf 7305604289999667413014) (lf 1892581) (lf 1892581))) (node (node (lf 1695903) (lf 1080987064931844192) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 8412697187890150195264) (lf 7449600047) (lf 7449600047)) (node (lf 8634058123378647646346) (lf 7674593206973476683784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798647) (lf 6125057710773940551712) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 1117012565898772524) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 1144046255204073544) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1080987069898670224) (lf 6051252709085342334988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3309861) (lf 909818391576526886) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 1117024661063729204) (lf 6509830161) (lf 6509830161)) (node (lf 69823216705567) (lf 136354072313942) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424395685918) (lf 7674539170375017906196) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 94567060389932) (lf 999913473868283984) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 9740205138888510980100) (lf 16644104264) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515657) (lf 1117009268303364154) (lf 1515657) (lf 1515657)) (node (lf 8412670172895966150788) (lf 6493920521460625080328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772434634) (lf 828753600967917590) (lf 15772434634) (lf 15772434634))) (node (node (lf 11879456909) (lf 136355549110384) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 112155958018120) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936861435992506508) (lf 936849886690279432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826371108926) (lf 7305703374689027883040) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 3959676955) (lf 837768491569725492) (lf 3959676955) (lf 3959676955)) (node (lf 12416639157) (lf 8486529206778466173004) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 7305658327697637818380) (lf 1744981) (lf 1744981)) (node (lf 3309873) (lf 891806192090267690) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 100061330079798) (lf 6644097059) (lf 6644097059)) (node (lf 140200551833759) (lf 139654620758102) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510329936) (lf 7231862348601457147924) (lf 6510329936) (lf 6510329936)) (lf 918833289358835764))))) (node (node (node (node (node (lf 90117) (lf 981883680853491723) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 1080963973643829302) (lf 12013854883) (lf 12013854883)) (node (lf 9371810785588483047582) (lf 1117015867520712794) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321377) (lf 6494001592850987663380) (lf 15101321377) (lf 15101321377))) (node (node (lf 1122437) (lf 954875280517398604) (lf 1122437) (lf 1122437)) (node (lf 58827831861283) (lf 1144016568389910586) (lf 58827831861283) (lf 58827831861283)) (node (lf 47834058006599) (lf 7674512142180183867400) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929895) (lf 7231889371298733047830) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 8043600165833586163756) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 1080976068271767624) (lf 12953460911) (lf 12953460911)) (node (lf 5436465227) (lf 7453340364479616499720) (lf 5436465227) (lf 5436465227)) (node (lf 17114579134) (lf 936849888300892192) (lf 17114579134) (lf 17114579134))) (node (node (lf 85232590957989897410068490) (lf 1116998272784269364) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515703) (lf 8634112166567665778764) (lf 1515703) (lf 1515703)) (node (lf 14295916741) (lf 828755799320117260) (lf 14295916741) (lf 14295916741)) (node (lf 3178821) (lf 999900284157935664) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 136351656796214) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 136351656362038) (lf 12148056227) (lf 12148056227)) (node (lf 12953460897) (lf 1117019166458298464) (lf 12953460897) (lf 12953460897)) (node (lf 15504007363) (lf 792714905660030996) (lf 15504007363) (lf 15504007363))) (node (node (lf 774698310208405636) (lf 1008922871206674443) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 918839882200711232) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 7305604282303086018568) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 7674755344256643710998) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1008900880974020652) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 131948912230472) (lf 3557187619) (lf 3557187619)) (node (lf 999913480378728646) (lf 6124985642184786214924) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3326217) (lf 855785095276511268) (lf 3326217) (lf 3326217))) (node (node (lf 2147647500) (lf 8265096207105371308084) (lf 2147647500) (lf 2147647500)) (node (lf 12819325083) (lf 8855419056655101018196) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 101164465897484) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211601) (lf 999906881764573252) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 1035933474257109003) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1117024661197946934) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 1117021365884239974) (lf 1613893) (lf 1613893)) (node (lf 531485236082262086) (lf 7674737328758622568468) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1187975) (lf 16643702795) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 8412670166292385923136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509478091) (lf 6272631650169745866760) (lf 129206509478091) (lf 129206509478091)) (node (lf 2023635) (lf 855785094605422618) (lf 2023635) (lf 2023635))) (node (node (lf 14295670933) (lf 8855392013067104190508) (lf 14295670933) (lf 14295670933)) (node (lf 3557179412) (lf 1080989262411497544) (lf 3557179412) (lf 3557179412)) (node (lf 123709085573325) (lf 7231799293808627335180) (lf 123709085573325) (lf 123709085573325)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 8412724202890844700724) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 8855491114249139077204) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 7231799298206673846292) (lf 53332690034775) (lf 53332690034775)) (node (lf 3219847) (lf 891817187206545470) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 123154362794056) (lf 1105927) (lf 1105927)) (node (lf 1515687) (lf 1053944574500208698) (lf 1515687) (lf 1515687)) (node (lf 117111747289283) (lf 7231754255613330292744) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974501) (lf 6493974572352735019030) (lf 1974501) (lf 1974501))) (node (node (lf 2214731789) (lf 136354475368544) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 8486529200181396406336) (lf 12819226795) (lf 12819226795)) (node (lf 42336231399437) (lf 7674611221371986198536) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783975) (lf 7231862355198526914592) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319063) (lf 1117015864433705004) (lf 1319063) (lf 1319063)) (node (lf 105015642841255) (lf 8634031101774372962380) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107619411) (lf 7231844329804901122060) (lf 6107619411) (lf 6107619411)) (node (lf 3260711) (lf 936849888971980842) (lf 3260711) (lf 3260711))) (node (node (lf 15100813471) (lf 8412553067204515938358) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405495) (lf 136354475016278) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862815) (lf 828750302298767380) (lf 140202833862815) (lf 140202833862815)) (lf 1053936879865249836)))) (node (node (node (node (lf 548871) (lf 1080962874132037643) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 8412634131997808754742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362584112) (lf 1117019166055645274) (lf 4362584112) (lf 4362584112)) (node (lf 1859683) (lf 7453232284685629177876) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 1008918476045942860) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 8412724206189379584058) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630687948871) (lf 5903633718300100444168) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 7674638250666331865110) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1204243) (lf 837764093523214380) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1008922871206674504) (lf 11879686289) (lf 11879686289)) (node (lf 5302214727) (lf 7674728314962298044424) (lf 5302214727) (lf 5302214727)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 837756402512576650) (lf 981883680853655604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622837) (lf 9372026965513663807564) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 828759097855049740) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162439) (lf 7674728336952530599984) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 102260353220619) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 1117012566569861174) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 9372026976508780085344) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 936849887495585812) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828891447050372) (lf 1035944471588290644) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26391299309604) (lf 1008911876090298432) (lf 26391299309604) (lf 26391299309604)) (node (lf 1663051) (lf 6051252706886319079432) (lf 1663051) (lf 1663051)) (node (lf 62129789599792) (lf 7010483408616565243930) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1220629) (lf 136350985158700) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 1026940568519524424) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434569) (lf 7010429357724455305228) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293453) (lf 999900283352629284) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 9371900851529957670964) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 8486511196778003169364) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033282596890) (lf 855760902396821516) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162463) (lf 999907981276201030) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630683653) (lf 136352327884864) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 864793388808405050) (lf 12282290339) (lf 12282290339)) (node (lf 46734412128323) (lf 1144050660498456682) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007367) (lf 8191264177221939052564) (lf 15504007367) (lf 15504007367))) (node (node (lf 1302667) (lf 1035947770123173978) (lf 1302667) (lf 1302667)) (node (lf 4228259887) (lf 1117009268706017344) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 7674584199774221926408) (lf 120410416439491) (lf 120410416439491)) (node (lf 1728691) (lf 999900282681540634) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 1053936877918928940) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170901) (lf 1080990361923141704) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556881) (lf 8191029985643268849676) (lf 123709085556881) (lf 123709085556881)) (node (lf 3277083) (lf 999900283486847014) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 8855464075059188760628) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211759) (lf 9372026969911710318676) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690001951) (lf 675621315348185108) (lf 53332690001951) (lf 53332690001951)) (node (lf 123154362793995) (lf 999903578263633982) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 581639) (lf 126452897726536) (lf 581639) (lf 581639)) (node (lf 1450149) (lf 7822338323837052616762) (lf 1450149) (lf 1450149)) (node (lf 117111747289221) (lf 8190984947447971807240) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 7305631311597431685142) (lf 1925227) (lf 1925227))) (node (node (lf 3288473609) (lf 136354877718535) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 9371972915721065496640) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336164282380) (lf 7453277314084833198088) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040055) (lf 7231871362397781671968) (lf 2040055) (lf 2040055))) (node (node (lf 1319061) (lf 8855473077860397006892) (lf 1319061) (lf 1319061)) (node (lf 135802505322663) (lf 136353132757068) (lf 135802505322663) (lf 135802505322663)) (node (lf 6107586579) (lf 8191075021639542636556) (lf 6107586579) (lf 6107586579)) (node (lf 3195179) (lf 7674701312056231444522) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454609) (lf 7822284278442500816950) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117047) (lf 1080989262411497558) (lf 140200686117047) (lf 140200686117047)) (node (lf 1008928926708908190) (lf 7453205263087864905748) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 136350985707564)))) (node (node (node (node (lf 286739) (lf 1144013269854748683) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 8265096208204882935862) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575609) (lf 9372026973210245202010) (lf 12953575609) (lf 12953575609)) (node (lf 7181492323) (lf 7231889370199221420052) (lf 7181492323) (lf 7181492323))) (node (node (lf 1400971) (lf 136353132675083) (lf 1400971) (lf 1400971)) (node (lf 129204361715875) (lf 8855464078357723643962) (lf 129204361715875) (lf 129204361715875)) (node (lf 113263053914246) (lf 828744803935240200) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076833839) (lf 936849887629803542) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 864785691287486508) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 1080980466318344264) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 891787500392595464) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 882793495277371424) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1053941275965325364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1026937269984608340) (lf 1531963) (lf 1531963)) (node (lf 531476438915366982) (lf 7674638245168773726220) (lf 531476438915366982) (lf 531476438915366982)) (node (lf 3293511) (lf 882809992917844030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 1080966174479351866) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 8486529194683838267446) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 1117019166726733924) (lf 14161584323) (lf 14161584323)) (node (lf 6778798116) (lf 8191210134026410508308) (lf 6778798116) (lf 6778798116))) (node (node (lf 253963) (lf 136353669611527) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 1080969471201968192) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 828750301493461000) (lf 58829979639883) (lf 58829979639883)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947))) (node (node (lf 5704425477) (lf 8412634126500250615852) (lf 5704425477) (lf 5704425477)) (node (lf 12282388643) (lf 1144034160575987784) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395921) (lf 7674512144379207122956) (lf 53331750395921) (lf 53331750395921)) (node (lf 3244303) (lf 855774096536354852) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1053941275965440052) (lf 6375596059) (lf 6375596059)) (node (lf 1581243) (lf 8634103163766457532500) (lf 1581243) (lf 1581243)) (node (lf 122610245001371) (lf 8191246158425383026700) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342687) (lf 999913478834339920) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 112159514787912) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 1116998273186922554) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 5682227753418909384712) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108012517094375590) (lf 5903651740395191353366) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433735) (lf 1144034161448697946) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 136352327450688) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 7231871349203642138632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 7453376403172240179226) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 8412697176895033917484) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 136355146186824) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 7010456379322219577356) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789))) (node (node (lf 6509830175) (lf 8855491096656953032756) (lf 6509830175) (lf 6509830175)) (node (lf 69823350956063) (lf 1035947767908483158) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825364418591) (lf 7010456383720266088468) (lf 69825364418591) (lf 69825364418591)) (node (lf 94567060275244) (lf 8191291225207982391364) (lf 94567060275244) (lf 94567060275244)))) (node (node (node (lf 1630343) (lf 131950455947336) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 8265096210403906191418) (lf 12416589961) (lf 12416589961)) (node (lf 954875284410613892) (lf 5903624711100845686792) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 60480320782378) (lf 7231862349700968775702) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 5436219409) (lf 136355146186763) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 1117024661869035584) (lf 62126769446957) (lf 62126769446957)) (node (lf 112713566560397) (lf 882806691161735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826908110942) (lf 7305676353091263610912) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 1515681) (lf 1144050656337707052) (lf 1515681) (lf 1515681)) (node (lf 9076653869361651925142) (lf 8486511192379956658252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569923) (lf 6494001588452941152268) (lf 14698569923) (lf 14698569923)) (node (lf 3211569) (lf 7674728333653995716650) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 8486367065097252634678) (lf 2885984291) (lf 2885984291)) (node (lf 140200551866543) (lf 136355146186838) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915530023070) (lf 6125057704176870785044) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 98960878764043)))) (node (node (node (node (lf 1106053) (lf 100064886964278) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 1117009268034928694) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389089) (lf 8855464099248444571744) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 7231916391796985692180) (lf 15772459235) (lf 15772459235))) (node (node (lf 5167751181) (lf 116557561380948) (lf 5167751181) (lf 5167751181)) (node (lf 8633913991695816810634) (lf 9371981919621785370682) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035941177349128326) (lf 5903651732698609958920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438291503) (lf 8191210135125922136086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 918828887084433452) (lf 12013707411) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 123151745466440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529))) (node (node (lf 2214764557) (lf 8855355988668131672116) (lf 2214764557) (lf 2214764557)) (node (lf 34088820228122) (lf 1144030862041071700) (lf 34088820228122) (lf 34088820228122)) (node (lf 2040021) (lf 891813890684928012) (lf 2040021) (lf 2040021)) (node (lf 3244363) (lf 104465953570878) (lf 3244363) (lf 3244363)))) (node (node (node (lf 872488965) (lf 1144016568389681163) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9371972910223507357750) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 9371999957110039068772) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 7674728321559367811092) (lf 15369543845) (lf 15369543845))) (node (node (lf 647199) (lf 119856096297046) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 8412634137495366893632) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385855918090) (lf 7453205256490795139080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 6494019610548032061466) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 8043735273822407524396) (lf 14295408787) (lf 14295408787)) (node (lf 6863008549520194945170) (lf 1080987063388209224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 6051207673089068548108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 7231889380094826070054) (lf 3195157) (lf 3195157))) (node (node (lf 10805829787) (lf 8412697181293080428596) (lf 10805829787) (lf 10805829787)) (node (lf 1581229) (lf 8634112170965712289876) (lf 1581229) (lf 1581229)) (node (lf 122060489179290) (lf 6124994653782087483412) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309935) (lf 7674728344649111994430) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 116557561364552) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 981886979388538938) (lf 11208532105) (lf 11208532105)) (node (lf 55531042086981) (lf 6272523563778688778248) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 7674539171474529533974) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695919) (lf 1080987063388209163) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 8855419045659984740416) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478159274122) (lf 8191102041038283653128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 6272631663363885400096) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 8412724198492798189612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576726) (lf 139654620758088) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1080987069898653840) (lf 6125039685380314759180) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326245) (lf 8191291208715307974694) (lf 3326245) (lf 3326245))) (node (node (lf 6510092321) (lf 1144050656874577972) (lf 6510092321) (lf 6510092321)) (node (lf 96111964126363120197550110) (lf 1144034160575987798) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 8191048004439824875540) (lf 123710025195727) (lf 123710025195727)) (lf 94567328825388))) (node (node (node (lf 9740205138888510980100) (lf 16643588107) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 9371900854828492554298) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026937276964839556) (lf 828743704423596040) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772434602) (lf 7231871356900223533078) (lf 15772434602) (lf 15772434602))) (node (node (lf 14026940557) (lf 139654620758023) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 981896874993221704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114362968260748) (lf 999900281473581064) (lf 114362968260748) (lf 114362968260748)) (node (lf 140204310257855) (lf 7674638256163890004000) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3959644179) (lf 8043618184630142189620) (lf 3959644179) (lf 3959644179)) (node (lf 12416639157) (lf 8634103159368411021388) (lf 12416639157) (lf 12416639157)) (node (lf 5704925252) (lf 7453232280287582666764) (lf 5704925252) (lf 5704925252)) (node (lf 3162431) (lf 8191291210914331230250) (lf 3162431) (lf 3162431))) (node (node (lf 11476967587) (lf 981884780365283382) (lf 11476967587) (lf 11476967587)) (node (lf 7084410014100092207262) (lf 8412724223781565628506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510329888) (lf 7305649324896429572116) (lf 6510329888) (lf 6510329888)) (lf 954862086109429812))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285323) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 136351656247350) (lf 15235080355) (lf 15235080355)) (node (lf 9371806279240076607646) (lf 8855464095949909688410) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025113761) (lf 828753600833699860) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187977) (lf 112159246434380) (lf 1187977) (lf 1187977)) (node (lf 90067113590792198824411146) (lf 8412697184591615311930) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630151028807) (lf 8191020976244990836744) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826572574827) (lf 7674611229068567592982) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14027071633) (lf 8486322023603420708908) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 136353132675144) (lf 16174686383) (lf 16174686383)) (node (lf 5436465223) (lf 7674701293364533772296) (lf 5436465223) (lf 5436465223)) (node (lf 140204243140798) (lf 999900283084193824) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 120407194820755) (lf 918833285130944564) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622839) (lf 1117019165116121164) (lf 16711622839) (lf 16711622839)) (node (lf 117112149942421) (lf 7305676342096147333132) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195205) (lf 101166881816624) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 864793387331960843) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 1144014369366655030) (lf 15369281699) (lf 15369281699)) (node (lf 869299194036617376) (lf 8855491120846208843872) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007331) (lf 855785094202769428) (lf 15504007331) (lf 15504007331))) (node (node (lf 918813498284261508) (lf 1008922874092453972) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131661) (lf 954868679756546112) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985364631620) (lf 7453178234893030866952) (lf 43985364631620) (lf 43985364631620)) (node (lf 62129856716849) (lf 6051252716781923729434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 1026915279751938092) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 16643702856) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 6272559594774731063308) (lf 1712209) (lf 1712209)) (node (lf 3178765) (lf 882806693040783396) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 8486457135990288580660) (lf 1302559) (lf 1302559)) (node (lf 12550824107) (lf 1117012568583127124) (lf 12550824107) (lf 12550824107)) (node (lf 51683154083914) (lf 7231979437793722482700) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244369) (lf 107764488454212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 136352327270407) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1144050657008795702) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336097181763) (lf 1117024664419172454) (lf 42336097181763) (lf 42336097181763)) (node (lf 531485236082262054) (lf 8191246162823429537812) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1302673) (lf 16644137046) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 8486457142587358347328) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 6493992579054663139336) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 882806692369694746) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 1117009267363840044) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140413874196) (lf 136354743484488) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178595533) (lf 7305586270103599759372) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293463) (lf 891813892429758502) (lf 3293463) (lf 3293463))) (node (node (lf 12819095707) (lf 8634085131775761973300) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 1117021364676280404) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825498701915) (lf 7305586274501646270484) (lf 69825498701915) (lf 69825498701915)) (node (lf 100064618266635) (lf 8191264200311683235902) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 73735) (lf 123154631229512) (lf 73735) (lf 73735)) (node (lf 1368201) (lf 1080966172667084858) (lf 1368201) (lf 1368201)) (node (lf 125907840311491) (lf 7305541231908302716936) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 828750302432985110) (lf 2040037) (lf 2040037))) (node (node (lf 3288473613) (lf 1144037459983581280) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 8634103152771341254720) (lf 12819226791) (lf 12819226791)) (node (lf 44535388872717) (lf 828759097586614280) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783927) (lf 7674584212968361459744) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237129) (lf 8855464070661142249516) (lf 1237129) (lf 1237129)) (node (lf 105015642841239) (lf 8855392030659290234956) (lf 105015642841239) (lf 105015642841239)) (node (lf 5839151171) (lf 7305631306099873546252) (lf 5839151171) (lf 5839151171)) (node (lf 3309863) (lf 999900283755282474) (lf 3309863) (lf 3309863))) (node (node (lf 12953329809) (lf 8486340043499488362550) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117051) (lf 1144037459110920278) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 7010483405318030360596) (lf 140202699612367) (lf 140202699612367)) (lf 1080958477897957420)))) (node (node (node (node (lf 155659) (lf 136351521865735) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1117004869988352054) (lf 1351717) (lf 1351717)) (node (lf 4362584096) (lf 1117021365078933594) (lf 4362584096) (lf 4362584096)) (node (lf 6913040483) (lf 7674593213570546450452) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 1026932874287022156) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8855446063959214129210) (lf 129204227498147) (lf 129204227498147)) (node (lf 98530627489893313900199942) (lf 6051207670890045292552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574767) (lf 882806692101259286) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 7822257251347178405932) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1026937269984591944) (lf 16174686381) (lf 16174686381)) (node (lf 6375989323) (lf 8191237149027105013768) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 7453367399271520305184) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 1008905279020531764) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581241) (lf 1144050658485190732) (lf 1581241) (lf 1581241)) (node (lf 47834326425623) (lf 7010555458514021908492) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211591) (lf 8191237171017337569328) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 981886979388424203) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 8412724203990356328502) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 1144050659827368032) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 999900282278887444) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 1035944469373550603) (lf 253969) (lf 253969)) (node (lf 26391299309580) (lf 1026926274868215872) (lf 26391299309580) (lf 26391299309580)) (node (lf 50033081294923) (lf 6125039683181291503624) (lf 50033081294923) (lf 50033081294923)) (node (lf 7583957040) (lf 7231844337501482516506) (lf 7583957040) (lf 7583957040))) (node (node (lf 3556941843) (lf 1144008871808401452) (lf 3556941843) (lf 3556941843)) (node (lf 12148170915) (lf 1035947767908483144) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 7231790286609372577804) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326221) (lf 101166076510244) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 981883680853770292) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 8855446078252865290324) (lf 105015911211163) (lf 105015911211163)) (node (lf 423388398255423514) (lf 7305793435686459179020) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3244383) (lf 108864000081990) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 112155286896647) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 8043645209526441345082) (lf 15503515811) (lf 15503515811)) (node (lf 55530505150531) (lf 1144050660901109872) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007335) (lf 909808495971876884) (lf 15504007335) (lf 15504007335))) (node (node (lf 1433739) (lf 136354072682586) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 9371900858127027437632) (lf 7449485359) (lf 7449485359)) (node (lf 129206509461699) (lf 6494001586253917896712) (lf 129206509461699) (lf 129206509461699)) (node (lf 135255098540210) (lf 8191210137324945391642) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10256632915856606773254) (lf 1080958476085805100) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416622741) (lf 136354877718600) (lf 12416622741) (lf 12416622741)) (node (lf 132505178579089) (lf 675616917301673996) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178785) (lf 101166210727974) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 1117018063993864244) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 1144050659022061652) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701855) (lf 6125012668180596998164) (lf 69825498701855) (lf 69825498701855)) (node (lf 126452897726475) (lf 8191246189211708604484) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1122439) (lf 128651921014856) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 8412634134196832010298) (lf 12416491657) (lf 12416491657)) (node (lf 125907840311429) (lf 630578722004631560) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7674566193072293806102) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 136354877988966) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688749) (lf 1117019164310814784) (lf 62125695688749) (lf 62125695688749)) (node (lf 43985633050636) (lf 7674638242969750470664) (lf 43985633050636) (lf 43985633050636)) (node (lf 2039993) (lf 7305658338692754096160) (lf 2039993) (lf 2039993))) (node (node (lf 1220745) (lf 1117019162968637484) (lf 1220745) (lf 1220745)) (node (lf 135802505322647) (lf 1144026463994560588) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698586323) (lf 828752500785184780) (lf 14698586323) (lf 14698586323)) (node (lf 3244331) (lf 8191210146121038413866) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453079184) (lf 864791189785149494) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117039) (lf 136354743484502) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 7674566191972782178324) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 837768490630152203)))) (node (node (node (node (lf 548883) (lf 100064618414134) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 8412670160794827784246) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575601) (lf 1144050659424714842) (lf 12953575601) (lf 12953575601)) (node (lf 6913024067) (lf 7305676346494193844244) (lf 6913024067) (lf 6913024067))) (node (node (lf 1663115) (lf 136353133191244) (lf 1663115) (lf 1663115)) (node (lf 129205167022243) (lf 1117018064396517434) (lf 129205167022243) (lf 129205167022243)) (node (lf 1035941177349128326) (lf 7231799291609604079624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826438324303) (lf 101165136986134) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5570224147) (lf 7822284272944942678060) (lf 5570224147) (lf 5570224147)) (node (lf 16174817457) (lf 136353669611592) (lf 16174817457) (lf 16174817457)) (node (lf 7449862223) (lf 7674755336560062316552) (lf 7449862223) (lf 7449862223)) (node (lf 3326211) (lf 8191246169420499304480) (lf 3326211) (lf 3326211))) (node (node (lf 2214813717) (lf 1080962874132201524) (lf 2214813717) (lf 2214813717)) (node (lf 34638576050203) (lf 1035944469373567060) (lf 34638576050203) (lf 34638576050203)) (node (lf 531476438915366934) (lf 8191147079233580695564) (lf 531476438915366934) (lf 531476438915366934)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 136351924568071) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 8634103147273783115830) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235326147) (lf 9371981942711529554020) (lf 15235326147) (lf 15235326147)) (node (lf 55531914428452) (lf 855765300443332628) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 385035) (lf 136353669611531) (lf 385035) (lf 385035)) (node (lf 11879686315) (lf 136352327336000) (lf 11879686315) (lf 11879686315)) (node (lf 58829979607107) (lf 7010483398720960593928) (lf 58829979607107) (lf 58829979607107)) (node (lf 974931) (lf 7231871359099246788634) (lf 974931) (lf 974931))) (node (node (lf 5704687637) (lf 8855355984270085161004) (lf 5704687637) (lf 5704687637)) (node (lf 12282388627) (lf 1026943867054456904) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 8191020978444014092300) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 7674728330355460833316) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1080962874132316212) (lf 4228112407) (lf 4228112407)) (node (lf 1532085) (lf 8855464092651374805076) (lf 1532085) (lf 1532085)) (node (lf 120410684874907) (lf 936825695689637900) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162479) (lf 114361558220880) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 116553870278663) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 918836583665827898) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336097181701) (lf 5903588682303826657288) (lf 42336097181701) (lf 42336097181701)) (node (lf 16175128805) (lf 828747003898052630) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 1144019866924793920) (lf 4228243495) (lf 4228243495)) (node (lf 8634004080183119200394) (lf 7305658325498614562824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523800631) (lf 7674737332057157451802) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 8486484153190006341676) (lf 10671546515) (lf 10671546515)) (node (lf 30239992635415) (lf 1144042956669141064) (lf 30239992635415) (lf 30239992635415)) (node (lf 1080978823360118928) (lf 7231817308207136849932) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3195173) (lf 8191237165519779430438) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293663) (lf 1117021362528796724) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216705591) (lf 1053962166686400598) (lf 69823216705591) (lf 69823216705591)) (node (lf 105784551419033653416149022) (lf 7231817312605183361044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 94567328710700) (lf 8191291228506517274698) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 1122313) (lf 131948912115723) (lf 1122313) (lf 1122313)) (node (lf 1515697) (lf 8412670162993851039802) (lf 1515697) (lf 1515697)) (node (lf 1026932878448541828) (lf 6051198663690790535176) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 58830449360938) (lf 7674584207470803320854) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 9731940489) (lf 136355146457194) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672337) (lf 1144050657679884352) (lf 62125695672337) (lf 62125695672337)) (node (lf 114912724033677) (lf 891813890416492552) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826908110910) (lf 828759099197227040) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 828750302433935496) (lf 819754093060210740) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076626847213796245654) (lf 8634085144969901506636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 882798992835510314) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 1116998272918487094) (lf 2886000675) (lf 2886000675)) (node (lf 140200551866527) (lf 136355548889174) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 6493992585651732906004) (lf 1843297) (lf 1843297)) (lf 98965375221812)))) (node (node (node (node (lf 1138821) (lf 981884783653765174) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 9371900852629469298742) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691323553) (lf 1117018066946654304) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7305703368091958116372) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017446539126980612) (lf 981901273039798283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 1117021362931449914) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453701) (lf 6125012661583527231496) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 7674728322658879438870) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 954857684640268332) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 125351037157448) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 5682263784414951669772) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 828755800930730020) (lf 3227913) (lf 3227913))) (node (node (lf 2147696660) (lf 1117004869854134324) (lf 2147696660) (lf 2147696660)) (node (lf 32438948806682) (lf 8265123246295321624660) (lf 32438948806682) (lf 32438948806682)) (node (lf 2040033) (lf 909828289194442764) (lf 2040033) (lf 2040033)) (node (lf 3293515) (lf 891820490707484740) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 105562176553024) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199971) (lf 1117019163639726134) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161633475) (lf 1117024664284954724) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 8191237155624174780436) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 647215) (lf 123154362794070) (lf 647215) (lf 647215)) (node (lf 11611234445) (lf 1117004870659440704) (lf 11611234445) (lf 11611234445)) (node (lf 99740291233317385788735498) (lf 7674566185375712411656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 828755800259641370) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 8265096202707324796972) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 136354475016264) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 6124994649384040972300) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 10805829783) (lf 8634058110177997701172) (lf 10805829783) (lf 10805829783)) (node (lf 1482925) (lf 8855473099850629562452) (lf 1482925) (lf 1482925)) (node (lf 120410617757850) (lf 6272568606372032331796) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342703) (lf 882809987951788094) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221666949) (lf 9060401224) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 1008908577555415098) (lf 1368229) (lf 1368229)) (node (lf 55531042021381) (lf 6493884492663606050824) (lf 55531042021381) (lf 55531042021381)) (node (lf 1974503) (lf 8191048005539336503318) (lf 1974503) (lf 1974503))) (node (node (lf 7600842271574581133446) (lf 136354475016199) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 1117012567240949824) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 747672312316477448) (lf 1679437) (lf 1679437)) (node (lf 17114800375) (lf 6493992592248802672672) (lf 17114800375) (lf 17114800375))) (node (node (lf 10134659209) (lf 8486511174787770613804) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091763) (lf 8265096220299510841420) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728595) (lf 6493974566855176880140) (lf 1728595) (lf 1728595)) (node (lf 3162407) (lf 828759099868315690) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293649) (lf 837769591081353270) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608856825886) (lf 1026943867054456918) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862875) (lf 6125039689778361270292) (lf 140202833862875) (lf 140202833862875)) (lf 981879286095626284))) (node (node (node (lf 1188989884648439812) (lf 16644137032) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 1008908577555529786) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7231790284410349322248) (lf 1630279) (lf 1630279)) (node (lf 15772237994) (lf 7674593214670058078230) (lf 15772237994) (lf 15772237994))) (node (node (lf 10805715081) (lf 139654620864638) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 1026932871938015304) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 112713499443340) (lf 101164197462024) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114775774) (lf 855785095008075808) (lf 17114775774) (lf 17114775774))) (node (node (lf 6107389979) (lf 1116994974249336884) (lf 6107389979) (lf 6107389979)) (node (lf 12953526455) (lf 8855464088253328293964) (lf 12953526455) (lf 12953526455)) (node (lf 5704925204) (lf 7674593209172499939340) (lf 5704925204) (lf 5704925204)) (node (lf 3244351) (lf 882806693846089776) (lf 3244351) (lf 3244351))) (node (node (lf 12013838499) (lf 1008906378532159542) (lf 12013838499) (lf 12013838499)) (node (lf 9371810785588751548590) (lf 8486511200076538052698) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 53332622835744) (lf 7674584206371291693076) (lf 53332622835744) (lf 53332622835744)) (lf 954862082686615563))))) (node (node (node (node (node (lf 286725) (lf 1035926879402246196) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1144014369366540342) (lf 12013887651) (lf 12013887651)) (node (lf 1581121) (lf 1117018066544001114) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 7231871355800711905300) (lf 15101206689) (lf 15101206689))) (node (node (lf 106507) (lf 112159514869836) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8855419042361449857082) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56630687899719) (lf 666607519023661064) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929871) (lf 828759098526138390) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14027202705) (lf 1116992774689177644) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 116554004594760) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 8191210127429340741640) (lf 6376005711) (lf 6376005711)) (node (lf 3162371) (lf 7305766425083811184672) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 954862082686779444) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622839) (lf 1117021364139409484) (lf 16711622839) (lf 16711622839)) (node (lf 14295802005) (lf 7453250294686092181516) (lf 14295802005) (lf 14295802005)) (node (lf 3227973) (lf 7231979457584931782704) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 102263910105146) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 8265123229802647207990) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1117021365481586784) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 882806691967041556) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 1026937272333533268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 105558888218688) (lf 24741897609229) (lf 24741897609229)) (node (lf 40136872591368) (lf 7674539163777948139528) (lf 40136872591368) (lf 40136872591368)) (node (lf 7584202832) (lf 6125039693076896153626) (lf 7584202832) (lf 7584202832))) (node (node (lf 14161240211) (lf 1035922479140896812) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 139646433149000) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 6493920523659648335884) (lf 53331750412365) (lf 53331750412365)) (node (lf 3195149) (lf 891813892295540772) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 8855392017465150701620) (lf 2214846491) (lf 2214846491)) (node (lf 12550758555) (lf 9371927890719907987540) (lf 12550758555) (lf 12550758555)) (node (lf 51683154083866) (lf 7305766414088694906892) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293521) (lf 909835988728627270) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630618117) (lf 136352327852096) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 864793387868880954) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 46734143692867) (lf 1144050660230021222) (lf 46734143692867) (lf 46734143692867)) (node (lf 495452590436827174) (lf 891794097462362132) (lf 495452590436827174) (lf 495452590436827174))) (node (node (lf 1433745) (lf 139647305891926) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 8634031095177303195712) (lf 3288719403) (lf 3288719403)) (node (lf 129206375243971) (lf 828752500516749320) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 891813891624452122) (lf 1859795) (lf 1859795))) (node (node (lf 954862087049461892) (lf 9371900847131911159852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3557064724) (lf 1144039658134208584) (lf 3557064724) (lf 3557064724)) (node (lf 132506252353743) (lf 7453160222693544607756) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 14966579355) (lf 1117015864970575924) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 9371999948313946046548) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690001999) (lf 7453160227091591118868) (lf 53332690001999) (lf 53332690001999)) (node (lf 112159246352395) (lf 8191291221909447508030) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 188423) (lf 125353386082376) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 136351924682810) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182403) (lf 7453115184498247565320) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040049) (lf 7010483406417541988374) (lf 2040049) (lf 2040049))) (node (node (lf 5435957261) (lf 136354743484427) (lf 5435957261) (lf 5435957261)) (node (lf 855780697969082534) (lf 8855464081656258527296) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 43985633099844) (lf 7010555456314998652936) (lf 43985633099844) (lf 43985633099844)) (node (lf 16577781943) (lf 6494001599448057430048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1515671) (lf 1117018063456993324) (lf 1515671) (lf 1515671)) (node (lf 100617327796375) (lf 1117009269511323724) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839151123) (lf 7453205258689818394636) (lf 5839151123) (lf 5839151123)) (node (lf 3326247) (lf 101166479163434) (lf 3326247) (lf 3326247))) (node (node (lf 15100813457) (lf 1116994974383554614) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372719) (lf 1035953265466703958) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202699612319) (lf 7231844334202947633172) (lf 140202699612319) (lf 140202699612319)) (lf 136350984929287)))) (node (node (node (node (lf 286731) (lf 136351521865739) (lf 286731) (lf 286731)) (node (lf 29140078338083) (lf 954863182332723254) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738289045536) (lf 9371999951612480929882) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181475939) (lf 747678909386244116) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 1080976070084001868) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 1117015865373229114) (lf 129205167038635) (lf 129205167038635)) (node (lf 98531217785703672605851654) (lf 6124994647185017716744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 891813891356016662) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 1116994973712465964) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 1035944469373550664) (lf 132504104607917) (lf 132504104607917)) (node (lf 7449731147) (lf 7453376393276635529224) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 7674728328156437577760) (lf 3260675) (lf 3260675))) (node (node (lf 981886983952621706) (lf 1026919677798449204) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711688377) (lf 981901273039814740) (lf 16711688377) (lf 16711688377)) (node (lf 52232641372183) (lf 7231916387398939181068) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227975) (lf 7674737344151785357360) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 1008908580441292858) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 8855446061760190873654) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 8634112179761805312100) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 101165002768404) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385041) (lf 1053958870366240852) (lf 385041) (lf 385041)) (node (lf 24741830492172) (lf 1035933474257174592) (lf 24741830492172) (lf 24741830492172)) (node (lf 50032947060803) (lf 6272613635771236352008) (lf 50032947060803) (lf 50032947060803)) (node (lf 16174948529) (lf 7305631313796454940698) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801122323) (lf 7822338316140471222316) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 1053962166686400584) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 7305577262904345001996) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162383) (lf 7231979450987862016036) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1008905279020646452) (lf 2080595991) (lf 2080595991)) (node (lf 102816351084699) (lf 1117015867118059604) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 7674728317161321299980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277151) (lf 936859785516154954) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 112159246352456) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8412580091001303466042) (lf 12282355879) (lf 12282355879)) (node (lf 55531042021443) (lf 5460866824533992112136) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781959) (lf 8191291198819703324692) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695883) (lf 136354072313867) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 981890277923536960) (lf 3154468903) (lf 3154468903)) (node (lf 129207314800843) (lf 828753600028393480) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 855768598978215962) (lf 2023543) (lf 2023543))) (node (node (lf 10256777031044682629126) (lf 136350985273388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12148056213) (lf 1144040757645852744) (lf 12148056213) (lf 12148056213)) (node (lf 132506252353681) (lf 6272586616372495335436) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244321) (lf 7231979452087373643814) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 9371972909123995729972) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 1008926169741606998) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232909938767) (lf 6493947549655459119124) (lf 52232909938767) (lf 52232909938767)) (node (lf 837764098019508268) (lf 891820485741428804) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1237127) (lf 128652189450312) (lf 1237127) (lf 1237127)) (node (lf 1515685) (lf 8855355991966666555450) (lf 1515685) (lf 1515685)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320979018) (lf 8191075027137100775446) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288604689) (lf 136354877718539) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 9371981922920320254016) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912724082885) (lf 792708308590264328) (lf 114912724082885) (lf 114912724082885)) (node (lf 2089087) (lf 7674593220167616217120) (lf 2089087) (lf 2089087))) (node (node (lf 1515669) (lf 1117021361991925804) (lf 1515669) (lf 1515669)) (node (lf 7010591510958326464662) (lf 1117012568046256204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916739) (lf 7231862344203410636812) (lf 14295916739) (lf 14295916739)) (node (lf 3309867) (lf 855777395071238186) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 8043645207327418089526) (lf 1335331) (lf 1335331)) (node (lf 140200686117023) (lf 1144039658134208598) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 8191075026037589147668) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 864790088797028363)))) (node (node (node (node (lf 548899) (lf 954863185889493046) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 8486457137089800208438) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575585) (lf 8486529217773582450784) (lf 12953575585) (lf 12953575585)) (node (lf 6913024035) (lf 7674611227969055965204) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155085) (lf 116557292945492) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 9371972912422530613306) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 126457193447558) (lf 7305586267904576503816) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324271) (lf 7231979443291280621590) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 8043645201829859950636) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1144030862041055304) (lf 16174686353) (lf 16174686353)) (node (lf 14027448523) (lf 909801898902110216) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 7674755349754201849888) (lf 3350935) (lf 3350935))) (node (node (lf 2214813709) (lf 136351522029620) (lf 2214813709) (lf 2214813709)) (node (lf 34088820293674) (lf 1080980466318360660) (lf 34088820293674) (lf 34088820293674)) (node (lf 16711950549) (lf 855785093665898508) (lf 16711950549) (lf 16711950549)) (node (lf 3162443) (lf 936853188446388286) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7158066364012550996100) (lf 136351924568075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 8855464076158700388406) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624729795) (lf 8855491123045232099428) (lf 13624729795) (lf 13624729795)) (node (lf 6778552356) (lf 7305793440084505690132) (lf 6778552356) (lf 6778552356))) (node (node (lf 385031) (lf 136353670062164) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 1144019866924679232) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 7231844327605877866504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 7305658335394219212826) (lf 974899) (lf 974899))) (node (node (lf 10182981059645083369476) (lf 1117004869317263404) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 1035951066443415624) (lf 12550824099) (lf 12550824099)) (node (lf 53331750363153) (lf 666609718046916620) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293455) (lf 891802893555384356) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 136351522144308) (lf 6375596055) (lf 6375596055)) (node (lf 1532077) (lf 1117018066141347924) (lf 1532077) (lf 1532077)) (node (lf 122060489244874) (lf 5903633724897170210836) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211631) (lf 122058139615326) (lf 3211631) (lf 3211631)))) (node (node (node (lf 11074117765) (lf 116557292929096) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 954865381221662778) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 6051162634893771505672) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999717) (lf 7231817313704694988822) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433759) (lf 1035951066443415563) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 8265123235300205346880) (lf 7449468967) (lf 7449468967)) (node (lf 8634058124478226456714) (lf 7453232278088559411208) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7986798679) (lf 8191246166121964421146) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159251) (lf 8855419034664868462636) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 136355548889160) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966672) (lf 7305604284502109274124) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227941) (lf 7674755353052736733222) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 9371999930721760002100) (lf 4362346513) (lf 4362346513)) (node (lf 69823216705583) (lf 1080983764853276758) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 7305604288900155785236) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 918828891312324652) (lf 999910175333400650) (lf 918828891312324652) (lf 918828891312324652)))) (node (node (node (lf 1188959098322862084) (lf 16643588103) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450121) (lf 8855392020763685584954) (lf 1450121) (lf 1450121)) (node (lf 1026937276495052932) (lf 6124985639985762959368) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129207851638955) (lf 8191093041535610290198) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 136355549077616) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446929) (lf 954875276826345544) (lf 62126769446929) (lf 62126769446929)) (node (lf 114362968260804) (lf 909828288926007304) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826907979838) (lf 7231916398394055458848) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1269787) (lf 1116992775226048564) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1117015866581188684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 981901281160872082) (lf 7231871351402665394188) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260721) (lf 7674737340853250474026) (lf 3260721) (lf 3260721))) (node (node (lf 3422871587) (lf 954863182198407222) (lf 3422871587) (lf 3422871587)) (node (lf 140200551833775) (lf 1144046255204073558) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 828752501322055700) (lf 53332689952801) (lf 53332689952801)) (lf 918833285130780683)))) (node (node (node (node (lf 1204357) (lf 1008906381418037302) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 1008906378532274230) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953526449) (lf 9371972933313251541088) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 7453277320681902964756) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552868493) (lf 981901276328181844) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 1117024661466382394) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 40136939708425) (lf 828747002958528520) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567638062) (lf 8191237156723686408214) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 94563771940908) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 126450683002952) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 5903624713299868942348) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 828759099465662500) (lf 3260681) (lf 3260681))) (node (node (lf 2147696652) (lf 954862082821095476) (lf 2147696652) (lf 2147696652)) (node (lf 12819325107) (lf 8412697198885266473044) (lf 12819325107) (lf 12819325107)) (node (lf 16644833492) (lf 936849886958714892) (lf 16644833492) (lf 16644833492)) (node (lf 3342667) (lf 909834889216999492) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 918839886160166976) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 9371981917422762115126) (lf 56628540137507) (lf 56628540137507)) (node (lf 15235375299) (lf 9372026978707803340900) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 882786898207604756) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 123154631229526) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686285) (lf 8043735284817523802176) (lf 11879686285) (lf 11879686285)) (node (lf 113813212455107) (lf 8191075019440519381000) (lf 113813212455107) (lf 113813212455107)) (node (lf 64877763379250) (lf 7305676349792728727578) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12147925125) (lf 8412670155297269645356) (lf 12147925125) (lf 12147925125)) (node (lf 29140413874196) (lf 1035953265466703944) (lf 29140413874196) (lf 29140413874196)) (node (lf 101553901350691461298487312) (lf 6493929530858903093260) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211543) (lf 7674638259462424887334) (lf 3211543) (lf 3211543))) (node (node (lf 12819112095) (lf 8855419039062914973748) (lf 12819112095) (lf 12819112095)) (node (lf 105565599989932) (lf 1117019165652992084) (lf 105565599989932) (lf 105565599989932)) (node (lf 999919527894007962) (lf 6493929535256949604372) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 7674737351848366751806) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 9328836680) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 1026922976333332538) (lf 1450151) (lf 1450151)) (node (lf 97926090784102505085681668) (lf 828739306377019400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040039) (lf 6051252714582900473878) (lf 2040039) (lf 2040039))) (node (node (lf 1187857) (lf 136354475335776) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8412724209487914467392) (lf 12819243183) (lf 12819243183)) (node (lf 44535388921925) (lf 828755799051681800) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 828752502127362080) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237141) (lf 8634085127377715462188) (lf 1237141) (lf 1237141)) (node (lf 135802505339063) (lf 8412670172889455689804) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 828750301761896460) (lf 5839167571) (lf 5839167571)) (node (lf 3211559) (lf 882806693443436586) (lf 3211559) (lf 3211559))) (node (node (lf 10625756967207516225552) (lf 7822257256844736544822) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251527134608588390430) (lf 1035951066443415638) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025195679) (lf 6272613642368306118676) (lf 123710025195679) (lf 123710025195679)) (lf 1008900880973791243))) (node (node (node (lf 1188989885118226438) (lf 139647037456456) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 58827831877675) (lf 1026922976333447226) (lf 58827831877675) (lf 58827831877675)) (node (lf 47833655337027) (lf 7305577260705321746440) (lf 47833655337027) (lf 47833655337027)) (node (lf 129207784521898) (lf 8191102048734865047574) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 11879456905) (lf 810742495758942252) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 1035940071326974024) (lf 11879702701) (lf 11879702701)) (node (lf 114362968211596) (lf 7231979435594699227144) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114775742) (lf 882806692772347936) (lf 17114775742) (lf 17114775742))) (node (node (lf 50031738740763) (lf 864790089333997620) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953526455) (lf 1117018065604477004) (lf 12953526455) (lf 12953526455)) (node (lf 46734747664404) (lf 8191102043237306908684) (lf 46734747664404) (lf 46734747664404)) (node (lf 3309887) (lf 891813893100847152) (lf 3309887) (lf 3309887))) (node (node (lf 15235063971) (lf 1026920777310076982) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751548574) (lf 8634085152666482901082) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510215200) (lf 8191093040436098662420) (lf 6510215200) (lf 6510215200)) (lf 98965106901044))))))
set_option maxRecDepth 524288 in
private def p38652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a3aac7c30f091c563e1875480331c5400c47118e220062387c70f00311c3638680188e171c2c00c47078e0e006282fc06920bd41e6089806720f140b6049902ca05f024c81750258126409211bc073046d4006082900089a7025426940ab811e02aa053c08f014d135604a84d489b3025426c425780e2095a14fc093053d0a5e04982968533024c14c429b81260a6a7f6c0931fd90a76049829c82b701bc0ad40a5811e0292051c08f014502a604780a89fd302447f4418d812206320c5c091031506460488190892f01cc24b449980e61262809c43720253f860388fe0a2371b6435f51198c3a110288bc627006d426e075909aa22b03dc845c08f0582028a3b5d08b0ed54036302900ca20f18ec23a472fa20e141c2fb872f0f821d343d081df05e614fa03bc06500ed126e039849aa22704142ac477d8e821df2888c603038217c2859c1050aa91dfe3d8877e8f3f1e043cf4765803242cc3b2510f821a0532886c03308f1442e04881c7220144260de80dca0b3055c09440bf817e1a9482c424580d20912883c0f30a0e02fa39ac735017d4416083851901b9440e2b18feea203041c87fc51b01b943f683f809ca1f70c0c06e50f9860a037287bc4a10d4a14f287ac78b0e3143563a4878c981f0e0c1b84bff885a43525eacc0f17fe17245ea5083a10602fa82fc2cf20bd43ce3c687998f861e62878c09305b6037226bc09509ad01ee03280bf0e5e1f0438c807b000e418a877c31101b9421605f9085029d43b61b4840489b7025426d50eb80e20b7406e50e9894614ea872c1b101124392873c35720d943960898357213d438e36d86bea1c300ec04e50df84be1ac286ec0650942123a86dc7a10a791ce639c80be87c31bc41f050d9817e1cbc3e0871900f5435e032814ea1ab19b425e4ff78bee3fda869c71d0f49434639780bea0b3416417e5063a0c60912395c72b0ec9432e03290caa19f1c743ba50cd81d201fe032807ea19700fc03b50c981d20b2483650c780ca41ea862c40905f9423e2fb8540a0db019484787b10eca090c009800720d9423e03287210e8a423a841d083048d0f7e37883dea0df02fc83781dea0e7006405f90730e151dbe3d8876ea18707241b85075812641d2860c0db0ab11e1e3df87868f2b1e043ca507fa0fe02fa398c731017d3fde05f85411fee1cba85fc71d0e5142f62b185c30b4d42ee2e18c1ea1730b7c200428581160a1285bc3c908151cb63d487810e5942d63b7872b8f621caa389c7130f5142ce3d887108e6f1cdc05f50b186420d0a857c5490d6142b636990ab8b921bda854c32707aa0e6238bc0f50e2d429e1908340a14b0a1c05f90730ed51da63e08768a14707d43208248a143022c05f908320bd1d863df87608e3b1efc38e509b80d2426a84fc067017e42140a9509d81b2101284dc03d00ed1c9e3e18726a0b7416c17d5095811601a40fa9095050e1d7c84cc7c30ed5420e8418760a12f01a484a507f8e5e1f04392475d81ca0aa417d4717811e013c0514713817e1c5c39c47098eba1d9438487130e321e4c83f47338e6602fa83fd07f00f51e3e3df878ea12b07d41225093885a163c248509182264202847c077000a0532846c72721171f0c3b95089812a421e28b80dca103420405f47418f7e1d02842c74121071efc39950818e6a40640a647798e261de283fc009091d415604790548e7b1f0439e507d80ce00fc074907b80ee415e05f90570e311d2e3dc874aa0d341a43ae5079835e053283bc7c10eb91d263e18748a0eb07ec14f478b8f821e2a839c7c30e6141c620e8400a0df415c3a6418f8122063a3a1c7430f721d8a836c14d00ee41ae39e90698f821c6239dc7c30e7541860499060a023025480850678e261d92832c60f0cdd418e3b280bf0e261cda830c2e30535064e0488192a0bf07d41214193823e064a82ec2f920b702fc82cc77120af1f04397505580aa028a829c0c520a3031c202504f8a4a13da1ffc09103250ff61ff80d707f9413606c8400a097080c10286cca09314d42fc433f8256083419f504782fa0672822c55f0af9410e36b84870b2541060e68401207f036c2f8503d83fe00da81dc6d50ded40e60ed840ca06f153435850358dba1bfa819d0310d990c1e18c830701b940c601880330c5540be1718296a05b0b8414c478388d213da2b5c5610ad6117c00c87830f821c1a2adc4c909ed15462a880c90ab540ae36a83cf06b140a62af857aa04f007c0198472a04b07ec15c82969fe310dc7f85023812a147421b84daa0430bec80fc75d0f821dc280ec0c5019217aa3bdc7c10ef5124e0398492a0371e4480cc7b90e85405e325864f0d99405606780d5006d07fe0fe81ff0d99404e039851d0925404628f84daa01f04742bb500d8a36402e0e085eaa013140c29f47ab8f821eaa803c0c301a207b2802c91920070edc52950018c0a3ffe28d85589ffb035c0f64ffb82060c6a7fcc53b0f163fde3e087a09feb1b7437186689fe3025428e84d28bdb02542188ff0892b01cc21784948bd317b406c85e89fe714642ac4ff189de145c26942378a32124a114c237045200da7f7c4b10b493fb610082969fd712c42d54fe9824e06327f3c56f0ae200da7f2c2f30d593f8e19383c3072d3f8610082e104ad3f7e2e18fdd8ac61692155c2f305553f6e297853516ed) (ReplayFast.packedGroup 6 0x222c228857a8fcb199c3f247f58ff211443fa4817871a0254048926f103e49c440e9259102e206c92885c10b7549462af85fb039e15f4095819524a149c60be881f217a206a937c59d104549b604a809322aa023c017801d24c949ae1ea91eea4d3116c31848af8cba095a454c8af22aa22a2933c5eb0e0537466f18dd1032e34a2932c47709f9498e18f8342895f143c35087af0e6d12b625684af20e5498604a808f0a9213ea92fc095012217742dd525d896219ba92cc0950122496292dc60f04fe12c433a52598ada16f292bc27f0739495646983d51039491604a80930cf93aae30786329bcb023c0488d539aa635869228de5033235826a9cd531d55494e2b085a6a4a3023c0488ea91aa2066c6e8524f86420e62926c55909f5492e01d8079217e1ef2924c3c30819491e01580cb02b5374e2b0857c9aa7374c0cd8d52a48b06540cb8d2aa4870164053524184fe0e5a91fc20704121b32879c08b058e1cda25ec50b085a124487984bca47b180c2f8523b80d207c438352398a1e10b43208490a46f044c8425235811a14343da523385aa06e4399523181ca03bc62a522f83e2086a916c0f9056e029a915c1c5075a062a914c66b0531489e36886f4a44b040c0df80dca447040c910c1c101b9487e16d82b3243b07ec14b521b9e023dfc7ca81bf05be10741fd52198d122d5a90bc60f0c69223602f915c909f485c42784571119485e22d845110cd4856179840aa337466c2465213820a03dc699521185920b34707520f85460a12906c2df07f5482e8748728a413024c17180dca40f04340898d1ca40b04941ff52038e161c6a842c0672109480615281f5050947fe02f8036a3fb07cc1538284a3f7188c37386cc8ed70b1c17c876b05090a1e16381f305460a1a8fcd08d05f547de35282fca3eb070c08f815a88f7147423d51f3838a0eb417183faa3e30eb481751ef84fe1a147b748ef8aaa182246bc60d0c6522b608c818a90871a1437a4809810e02240d088ef23de235c8dc88430b36202445651ef8b3a23ba8f6c0fb0aad11ee21b849a88e311c4011847aa3d70164279843108e547a618f8340901304d440451e78d9218f28f2c5c50bf516b62e885aca3c715b42c451e187920e6a8efc4690b1147761188350a3b70c7c1e7835aa3b30ca41a851d788d218f28eac61b0cf1474e26485b6a3a30b8c20051cf8c3e187401b51cd8ada16da8e5c6c30b6d43be18090eea393073c30451c785e60ab28e2c1350341470e1d591c1824a062a147c28f0cf520261dc8808861f0c3c35851bf86420e728dec1fb053146ee29884e8a373022404391b783b6067a8dac60f0ce946ce2b085aaa36301a43c9878f20ce46be399800f048946b6046850f0f6946ae04780f701b946a602c80a4a34f135c26d843109fd450e0829142a34b070408290fea037019c2c790932036054a1edc2cb08120f6a8d1c6210cf1468616584090e6e1dfc1ed519f8082127c8cec48f233743d403c5199a33232ec0708d66a33303a40718c66a32f013c0525195804a06328c9c1c3023e062a8c8c1250656062a8c7c1b506ae05328c6c119231706ec0c5518981ce011c272809ca30f062c0c781270b6d46163b28244a22f18a488b51838b4217aa8c0c51b0be145fe31586cca2fb0b7c18d517b8dca1bf221dc43b08721b32834d069048945e61ab810d20be1d0c0a65177a22a11ca8bac1f1219641a41214fb18a123ec28b9c5070f6945c607c9054a2df01bc0e480dca2db10641fd516b857e028a884c06f221145260709148a2d30b4c399516781b6154a8b2c1cd07f5440616f81cd220143960f9828721ca08728b1c6210cfd4586214848ca2bf00cc249515da22a11da8adc36d06ca1b328acc5210935455e2908498a2ab186c33f515380fe434c29d508b80aa422a8a8c42f229f1484249514d86420e5a8a5c5192281452601d8076a28f053c80c870ea28b14642a951438c0a07b28a0c42f092544fe01a8474a27b163c0a950db8f6a436a89dc1cd0bd544e63d7869ea26f0e4c1fd513583fe08e2899c71d00f144c6214848ea25f146424d512d81b60fea895c7a10a7544a682f874320f1449e31d8476a24b0e4c20383faa2471c7403f51218c76447e2178476a23b41ac03b5115886a10cc366510f8542028a882c1b30f6943f603b906b20f143de02b9114a1d31c7403b50e58eae1db2870c1050aa50dde07d80a286df0dbc36283768e5f03cc3975083810e43f2831c06920c515ae03490828ad315a42b550dd81e643da384c06b0e1141f60d4907ca1af03b4874508f8a0e423a862c2cb21892ffe0468bfea1a30b5487250a380d6428a849c50d212543260d4910ea12b01cc88247c38352435a3e0c1a921911efe28290dc8f7b021c87047bb859e425203ec06500f901e60328078848701a4121409d810e0272143c08b050d060e0448182891f01ac24744b9811a12e2246c06b091912460358490849301a4124424780d2091a0a9c06702a5053e033814e82a3019c0a8414d80ce053225bc08d096d12ee04684ba8f7314c4273428981160a2225ec08d09791c363df870c8eaf1efc3ab47b58f824342383c7c10e0d1ece3e087b48f2f1f043cb47818f021ef23d8c7810f651ea63c087a88f131e043c447af8f621eea3acc7b10eb11e163dc87ae8ea31ee43a8470b8f86)) (q (ReplayFast.packedGroup 6 0x3352965c06d00e601bc64b81a9021a01c466a908525930b5c68952c780da01cc04680891a1e328c47bc5b32329108629a8857084223da962c5890ada17aa961c1f1250d4b0642b859e88431274250885701aa0344036842119e634342cf85eb257f15b495ec16f0b114ae621684b6a56f190435052a9835e48da8cac0d1232932a61e2839698c31d040a8484781a200940c585bc884300a400d84210cc611da210d2a9094214a429b85350b0e108406880c303da160c2c3885700e201bc0368063004a006c63082a1076e062c42392b3014a0afc15e84f30b7a32a46568c8b195e326c658808b059e06bc82d4ca981aa034403681950bd632a2630c0d1018601b4012801b014631841da92b698c3030c00d80a301a201c4037806d00c600941df884725660e8c1d3818d257231646288c5b18aa3184086808b05a206a495dc35721014ae6038806f00da018c0438043033632fc6568c8b195e32d42d9810d05a207d40da87e51975211e0368c7303b6211a210c0d1018601b4012801b076610841dd80a3256f062c95ad2b318e6313c0cb8c70a5674acc62a819919354ace0cd819518a54abe10b8636a553127425080d1018601b4012801b19e6161c63d92a907660eec051818b18be066464f52a980da01bc80381748f8f01b4043808d0f8e317c2798cf6a52f1f24842486385ae33f242bd2930dda215c2cd807300da00a400d886319ea4a5c951486380da00a400d84a1093a4aa242ed2a319e9215e37688630b36215c957885ca33b005c003919ca5630c7c44f52af80de01b482285fb02564ab60e78174a557010403c84610eaa1c6a954d29719e54a9e03992a70942128c71b52a780e601b463f849d18f94a960e785faa54712842518f9c8483432c38c82410f69467e214919ea543433c17d529f8eaa117a94ec6d10d121bca94dc2490e86054a94ccfab0c823eda94ac3cf20754a4e2cd839101aa030c014801b2526199c2ac9295252f199423b529580da33e40398fa91f42127c32f886b0c823ed2949c0d5018601c47a486670ab14a4636b87f8a51f157c821528d8e3e1e44250848d001201e21edc1ab07b54a2e8358150a5130b248d852878592418a384c70904894a1614f9283876e0a62940c1f124ff0b5c1225133a2661e923c3c50309be12dc22f87870f3549f677684a11ddd43b617290eca4f713cc93cc43109a549de081841d0c0607b293ac6e50dfd49ce16680e50e6549c62d883fea4df12e434e87af0f3949962d18182a4ab022c0448ce3075a329a1f0c1b905b20f82928c1af0226054a886c43f0d9941a606180c10862017401b4f998b663fc27bac2cf0491048e091815a8f771904046866d03ea418c12287bb0ece0bd43c0869c9ecb11bc02d863c9e7707ac2a586089b5f469c27d4d8982fa495a6c1c6e30df9239622b88d38c1e18c235ac6b50af9232637283eb0e01231e2298630917f06fc90448bb899213f2457c60d0c6122a604d84ec914b1a14832489b8b8a169243ec6830c2619ba42fc01f221920ce02c80aa905f02540499162902f3e9467e849f1f591f866678f43093e3d123e7cf391e8e19b47a6439d873a1f3c41c47dba0d201e23ebc5c10bf91f3e1ce838d0b3a199c3e78833105e033c06088270ab214d404780931b3e3d8c15282a71f0209ac794439d873a16741ce8817071a033406580930fd61f5c93088f90fb6234492c925f24da101447e926b11e91f6e3f5832702fa1f6c92b88f48fb7498404a809322aa19fc31086688faf025404780930122225404d87d704fe23d48aa87db0fc223423edc8e9112a0334065808f005e007492c925f116e11e420288fd08b60f546d247d7811e024c6c1439d8fae205c193839d0fb51f860be8d50873b0254049839d0cfa23d21cec7eb04fe4964468817d07391f6e3eb87eb102e0c9c1c688b710be1f8444d88f511f2238c06780c10ab2024c3ed853510f9227e36c86130d7d226e04a80930cfe182c31086bf0db223c23f0c7d70fc1221e37186fe91071b3c432c3c10dfd217e04a80910aba15842de88d090b70c9c1ea92408fc31fac0668095012600b433e88f504fe22bc43e88b7019e00bc00e80930cba198c478849b11d211dc22b8f751ee2190479d47dd8552360a3edc27f1ec51f5e3ee87d7071a1f6c92c87e08fb71f5c3ed47e1819e032c04888bb0bd61f823edc38d011e00bc00e87db1136217c40d8887013611442398d988fbb025404885c10b761f5c3ee88bb0b8222fc2e286fd118d207e29786a68ff3183435f47dd8dba22ec45f85c5118d1f5e1c680cf019a032c04887d70bd61f7436e84050ff23b2c7cc817d24a91fe63fc88c90b92234a3fcc5c30ba223923eec59b0fb91f9621690728fbb0e3406780cb0fae17ac04887dd114a1f9444f47e182fa3b2a3eec38d0fae1f7406780cb0bd6157c3f0881f10361fe240fc0cf019617ac2e185c90dfa234a3fac5350d4d1f860478da101263d9415282a71f0609ac79547dd819e032c2f580910fc21f743f2c17d0b863b2a3ebc095012249642dd85bd0b82157440d87f50fc21f5c3f2881d8a6217e23fac81b019e030404a808f005e0074049855308e61fd4452888310b6026c2968d891b5e09fc22988a88feb206c1dc90450af604d43fa481b812a023c017801d24ca033c0608095011e198492647f990ca) (q (ReplayFast.packedGroup 6 0x1f8e15282a91985044e6f887e300da376c08986011101044e6ed87e300da044c440c16f19f5044e3f18df11bb6377c038806f00da180c440816f0b32333c6498cb3107e327c0898863093a01b46798029003611cc26e87c700e2333c6878cc703e203c40378c9303521414842848720c522063f18ddb00da05bc67c484f909e220422988a69bbf01b46ed80731bbe1f8a6edcdf10fc6382c24f84a3088601cc6ed86011c25376e0398dda9c1737c43f1807300e201bc0318e0b0c02180c71c80e902de166471d883f043e3ea47498ec91e9202240898d0f1e5200fc0f890cb0e321cf4383847f0f85087e014801b08ee18b4074807300e200942508f451a1e3c9c01f81f121961c6c38a821f067a051a71dd2a31f4138e6039816f1c473c0c2508f009c2f3c2c2508f0e9c17382c0b7816b1e09382e0398e0b1c2705bc7d54e0b8942382c2cc8e129c2b09d47c64e139c2605bc7d14e138052006c23984f502de20fc76581971b41382e0b78fb29bff3e843008fa29bb705bc6894dc78cc615623f1cdc70fc601cc71486ed1bb6237a6fec6ed0b3d376e3f1807300da31fc6ed8e4301da4a9c722806f1b8a01c47048dc7018600a400d86031bd206a42cc8d0f08ee37ec316803f03e2432c38d871f0e2a1d4410f821d03be0cf41508407077e028c6978197054e375c1d38e149bdb38449534ddb80e61f8c72286011be1376627a80a491db375c6f481971a5d1f8e476849f1b8e37643f180d5018601c42ac872b1c5e3814320865d11a91f8e2508e2b1b6609d43f18e209bb323b424f84a11b8e030c038806f0052006c6ed86011b92383471d86031bda03a40d485991a1e11dc6fe862d007e07c4865871b0e3e1c543a8821f043a077c19e82a1080e028c1df8d33032e0a9c6ec83a71c2d37be32c84769bb7393c71e86071bde03a470884dd09de382c7258ddb0a1610b48ca85a10b6e12dc2c1879b1a1e1c748658dfe9c2300a400d8e0f8b3211ca705c4f5032e34d2700c06d00e231dc1648df984ea31e2642c17318e523b60368c851be201b43008c83254e1664014801b08ee167446084870cb223b26f8cdc71bd7215c46f4de180de01b463781a901aa030c2ac807118ee01cc63f80630d5e31e4643921101de144c3208de10922004400a90849bc31e443c790190e6600340a74dc78bea371a6efc16f19e9332e1378cca9bbb09d46764dcf8f321d7a6e6c2d521cd372e32e85589b8f1a7c2fc4dbd89e234ba6d9c26f1bf91f8e0388e0d059203ac0f890cb0e3241dc12286411ca11dce13a8e208e570354061855309ba156435786a300e21f8c7038e3f1c36144c3958db31c7213c41d98d2d010e401c3b982a904de37e26d9c0711c0e190416b851301aa030c2a984dd0ab21a8c0698027085a49bc335866d2506384a395c0711c0e38fc32082d70a26137435180d3004e1cac71c842d24de19ac336829f1c251cae0388e070d5e386c0758e3f05ae137435180d3004e13c469680871b8e0a5c70982a5212e1cac3de47e389ba1abc35184ef09ea36f43f18dcb1a62393404385131b65372e6de808d0a1636ce6e381731b65371e06880c3004a0a841dd818b03da1dcc6f08d27032e373a3b9c06f00c603ac164905b05f61dcc39387bd1a3e06a468d47e381a2030c038806f00c600947018dbb1c16348c07592110a1600ec3f182a10776420c0c581ed035e06a475347e380e2383c70580d3004e0a5c33e8e01054a19b43f14dbd81a2030c038806f00c60edc1d981ed1b6637747018dbb1c16348c07481a92422142c01d9083032e0a946e683a71c0136ce03780631b66372c7118df11c9a34dc07582c903520234285803b20f536ce037806d00c6144c6de91991bd6371c70f8d310352021c01d8db29b7b190416b851301a601bc0318027011a10b4937866b0cda0a646de8d251c22377c01d80e1035236ce03b871d24e5355e0398071093e01047a28f011efe0b5c07480770e421de40ed82fc9a273ea4688c49f1f41343e014801b224d22469448011092120fe0688025003622b41da81468d3f215c039806d08421a7c67a92a3107e38a42c3859e907f1a7c039842100da3eac0378e8f00e23d1429685370a6a0344095810d107e1c6438d87210e7a1c9c3bc918f1f2a22446cd8d0f24ee05d2687c07300e23d14061801b1efe0b2488782fa912301b40398cf501a2009c3de819b03320a847808ec723e249dc7b082a51efd20fe036807319ea00f403b469f90ae14b4210816f0b3e05cc29280d501a201cc34f92a71c8a37a42c185eb01a201cc01281db112234bc0cb8dd70b66062c27d883e9123034406180250036029405184f30b7a211e1db818a8d3f215c210869f0b3e05cc25180d1018601cc012801b108e3c547e68583033636cc0ca80a51dae13cc2db818c908f215c296842102de167c0b9852501aa03442f58847112120fe1d9883e908f15b42c480c30036343c27980a3076e211a687c07309f616cc66accd51d5e06646b24cd5833606546ab4c97899219e234fc5350a5a108403680731a224b1c0388cd500de325c294853710ae03540688063005205bc0b98c7f197204340d492cb0b3e17ac2f885a10ada1bbc2c492c921021ccc39887390f321e04689869f0d4219ac11f90430aca1c3425b80431a1e319427984d4a59301c4039806d2592) (ReplayFast.packedGroup 6 0x107e03980710e56107c7a2816f1c11107e395811301a201cc45387730c0e32140d6841f1c52321c1da83bd115a315c76381971b35321e012801b0b32051a20fc0e901a60344039806f02de37146fe8c87083e09d470e87c121ce38c41a983fb076a344a20fc41f082638744488e309a2701cc061801b014634bc0378dc51bfa03a41df90e7032e38c41d18dd6990f01cc0378dc51bfa03a406980d107760edc13a8e1d0f82439c1a983fb1c6132160398de902de3c023b9c72b0ee63214039817302de37a2642c72b00e62336714816b1e011dce06a88a701861564351877300821cac089807300c6073c07481ad119a1abc03b8fad1aae1c6428a82d70f961ed2466c1ad01d20354061855300e6018c0b78dfd1c8e145403b8719246a1ed472080871b79229e3b984a30e5601cc7d4816f1c8522461ab87c0907f1c6403b47b1855202723b9c073043e1cac7ce816f1c6d1cae250849f0226144410f80d5018601cc038806d00c61cac0db858f0ee6344c7a187b10ab21abc40b8f7d0c8203ac4488e3a8f63163c71f47738226087c24f872b00e205bc70382751c7a386a397c2751f151cae0378e8d02de370a254c6071dfd087e014801b095211cc2c3872f043e044c06a80c300de01b42cc81730aa61cac6378c731c72320a395c07100de12846e48e0d1c7a1dca254c21f02de12a229cc07100da33640788cac895314e422184a9043e044c39785390e561ec42c781b70a2201c413a883f114e13d42798e0d1c42321472448a780e2018c6998d231a4e13bc698808d1c7520fe28884dd0f6206dc13a858f00e2018c04380e1107e13bc13788cd1c0637d445390cb04824a2a466c0e10076021c03880631c7601dc6f9871b05521c9c04e48a780c6387c6fa909321ea432a41fc83f1c411ec626e806f1b9213d43038d1b1b6e06b43d882751b7d1ec6037806d18de038401d80711b76018c453826f1b711cae29c806d0e5e087c221811300de1ec42c78c6f0e5637223d8c53902261cbc288821f088601c403787b10e56372470681b7119a34cc2798e4904ea3884642c08d00c638ea466c4430e5613743b9883f81c200ec0388e0d00c6229c6d947b180da14440378c8318de1ec427784f5036e320462780d501861564036807118ee018c3578c8718f248e43c792728a73044c3978511043e01bc03684a118de163c466883f00da1ec431d8c751c0201bc63781b709ba018c29c871301e637e2389c7130a7d14e629c85d88f63021c0468c4f09e632022ecc06d00e231dc0f88e0100de31bc0db80630e721ec42ec906300da1a2464348cd8e5e128410f806d1c021bb4089806f18de163c0db807118ee137428888cd190a1a8c29c86690c7e09bc8d88c75092207c40089062990b01b4700806f18de06dc06a806302e631cc078853f0f421eac91a87b50baa320404385a124f6313a466c21f0e5e01b42508113107f17dc642472f843e044c039883f119a390c39785f702e637a2397c07300da31fc6fe86ed00de37140db850701da01c470480630052006c3978dc70e661ce438e87610f5237b423a84dd0a7e1a8c334863f04de09140f88dfa9bdb18ec6fb472f80e601b463f8dfd0a0e01bc6e28029003605cc6f4872f08ea37b431d87cb20fa37ea397c07300de37140368c7f1bfa06dc07685c100c613743978d2f09e639042db92350ada1c646878df7a19637ea397c07300de37140368c7f1bfa06dc28380ed00c6021c01d90830e5e37da709c1f1048537f603880731c120b246fbc2751c39371e06a8073010e0234697927b1c8123360b7821e919709fc7f148b98d120f3c913483f843e044c41f816f00e6181c014801b1bd2383c039806f1b8a06dc2e080d109de13d42a48e411a5e023428681971bae461c036807318fe03a40378dc500e2382406980c300c60e4c1d983b707460c6c7188e1d06ae468241fc1130b82087c03980d50186154c0b784ef1c8237f42c185b70b36233403985a3232a375a10fc0d5018601cc014801b043e384c239847709ea22e47148d9b1b8e01cc3038f01107e065c76348b9843e00a400d8e1308e613bc03681130b8201bc4658c7b192633dc2c7883f193e16ec45c48cb9bee087c014801b1c2611cc2778477022617040378e451c7e121c2c7883f1d2239542dd85a30cb2232a722c0d50186371a71fc59d118137de10f80290036384c23984f509ba01b408980d5018601c403780631b82381469481b7007603846878df7114e386435785590c0e05d2709c21f00da044c06a80c300e601c4037858718f638a46e08e051c26378c30385590d5e38f470c4e1380de01b4956421f80e601b410f858718f638a42508e2a843f01b4089807100de018c10f85111c2638ac67c8e931e9206dc2c78d0f02d63ca4781803f01d201dc38c878b0e7a05443e1800d002a09042484e138226087c03685c1094231ec0b58cb30bee1824036806f1c26324a10fc0731c523ea40b5806d00e633d410f8f009173168c45c4e3d8a22018c0db858f0f9238ee07582c90f6a421438c800500ed38e62fb8e138b1e22f2705c641250137c60fa90629bbf0b3c84b4ddb8552482c3de4ca3908e328a661c0c300360292453c2c903e20aa44534c578186006c05148a7a1060274242872911031d8412247e381a601b401382a1052e1f8c62b82a318b5)))) (q (q (ReplayFast.packedGroup 6 0x4de09b80eb01c2087c250849f09523e047be8c871b1512a609b80e901c2087c24f80d501861d6435785550ab21ecc27a84a88f67181c6af4759826e038410f84a10186006c8b58d9e8e771d6410e4137822600f403b87190e7a087c250811300de1f1463b81371d26043439d87b30c0631947d947b38226087c25080d1004a1eec66187b28f77034401284f30f67367c0cc900711be3b2239dc113043e12840378e93021a01c47a4871b0e3200f4031802900363ebc046842d24761dcc7948f630c7611d43dd84fa826f1f1463b871b0e4e1c643d98113007a087c06a80d3018601c40378027190e04dc73c8d410c0e154c2ac84dd09de1a8c3578e95013a3a4474385130c820b3434e866d054219ac14c8e80826f1c6c39d80d50186181c2a985590d5e044c086821f094200f4038806d0036009c949859f0af211a409b833d200e0eec11c827a98cb06dc2c7814e8f8b1c6439e821f0942127c089806f1f423a3408687c50c0e37fc77f858f0f851f1610f849f00e23d0c2508fa10e421de438c87b320ee035406980c300e601b401385590d461abc40b8f7d0a26190416682fb212e1a7415092291ebd087e08980d501a2030c0398071043e31946428f450f8a4a8c7d486070ab21a8c3578fad1efe0b34075909b0e421de417e840703d9237e1d9818a8f8b044c0398c85043e319401e8c951f5203b441f8c85043e044c03780731d1e043401e8c65192a3ea407688df0c063eac0db85070f8a0f040e780c300361cf40a683531946486c39583b71d8e028c0cc8d9a994701cc0388f4500da018c01382e9059232e246fc21f190a01cc089803d18ca01bc7478c951f5203b408680711e8a01b4031802711be3eac0db85070f8a328c7bf82c921361c6465cc7b50116021c0448f611b363b1c13d82bb23e1328e642821f022601bc0398e8f021a00f46328c951f5203b446f8fab036e141c3e280d1018610740f64c998cca167a3e2c06f00e63a3c0388f4500c60dbc7ca82d506ae1f1484048df990a01cc10f8113007a319464a8fa90b82215c34f88de992b01bc0398e8f01aa034406180630c0e321c2a985591b3613bc35186af1f5a021c0708fa700ee3dfc166850f0e321c843da8779036e0bf47d584072285321e061801b1bb132160b98c64990706dc0a64c8185e61042632c07318ca3c0464082751df13206089807300de3194735810d00e23bb410f80d1004a426c16487190ed21cf48c78f071902359466a922b03163bcc1c992009903044c10f8c6500e601bc735810d00e23bb484d87190e7a463c3908779059203ac061801b01460a8420682f898af17d462b4c7f81d200f4031907a98e7426c164905698cb319410f811300e6030c038806f003631cc3048c75032a32042518c7f19aa3adc76880a5014613cc15e82c11da63afc758808d0a063964167907c990301cc6d888471da931fe03980290036465442385b31b5a13ec7074c7398ca31dc639811300e631fc0ca8ed498ff315c63ec39111bd31ce10f80e900e601c44238c73035231d46bc82751b221f041a9838d18f20b248738da698f3034c06883a307f531de089812b00de01b40ba4c758336044a639c11300e601bc0cd8d44908f034406180250036211c0514c6581a201cc037802518ca06a40d381ab1cb2107c74c4c6f85ae0b3c7bc4c65843e044c068807300e201bc012819b18ca35e466a8d4503160e8c1d38da722f23612632c0c30036029427a84f10186006c051819501d200f4068807300e201bc0318025057a0b041db818b1da63ac475f8ed11d6e396421590cb021a1dcc38d4c578bee1a7a3ddc0c300360aec0514773811607d4385472b81a2009420fc3a30315087e036807319ea05cc089806d00e632e4039806d0336319406880c300e601b4012801b032a328c05141698d8e1622089c07300da044c20f81690ee6087c395816f18fd1cae037806d02e605bc6378c730b1e378210fc0d502d2030c3b985590aa6107c10f811300e601c4037806d00c633d46678c9319e614440db858f08521abc431881719ca190424887950e56317c2788cf718ae1eec15e8cde8ee7107c10f807300da1dcc67a8cf3093a33e23b9c21f083e1dca638c07300da32dc65e849d19711dce0b787728fc7127466c45d998d21274631434d99d212746764169883e087c039806d069a17643f18cb902d231fa3f1c06d0fc631f40b48cb6914f09d465847e380da1f8c303816f18e51f8e24e806d0ee605a465e472b810e0b2407287388bb30d3420f821f00e601b467a8cf3196612743038cf8869b1cac20f821f022601cc03681ad069a31ec67a8cf30a2210a42ec87e318be315c1de8c868fc701b40318025010e038c39c82d5059e33c466f81972456327a2ecc06d00e633d40378c930b1e14443ca84910c8233f21a6c41f00e601b42ec834d18fd1766089841f0bb21caa3ecc06f00da325424e8c988ee701b49538c828bb301bc03685d9069a31ba2ecc26f0b1e17040e786090a2206b42fa80c300361dcc13a80a509e21f641a681ad00da018c63a8e0118f23204077808d0bb2416a3ecc0c30036443a3b9c77304ea01b463c834d869a321a3b9c0ef05921dcc068806d004a1f641db83bd190e062c6278c71010e48da3b9c06d0fc60ed46438c750552313a395c41f00e201b4667816f18ed) (q (ReplayFast.packedGroup 6 0x21c04485d9108e329c24e8ca0869b087c1cf841d00da0acc1a682c9026e05cc63880ef0352044c08680630e9e1cbc3e3813702e60e7c638806d0566087c1a680ef0352141462b87b303bd1f1e03680631a1610a4025870b03e2332a397c73f0e5e1cc23d9c06d073e0acc10f834d026e05cc63884090f66176420e82c901de06a408980d10186018c012801b0f8e127467f819501463284150818b24560e4c67081f510330a143b790f28fc70d4c8f947c782e631c4204841d059203bc0d4810d00da018c6858d050852012c3e387310ee6338c0368025032a48ac65347c7880e034c068806d24aa1f161c183fa8f670e7c09b817318ea31c23a7c74f0e9a1d043da872f8906053a20ec07100da1f8c669439f826e05cc10f8113093e0e7c20e872f190e1ecc13a8ef68f6701c46438eeb021a0354061806301d6426c16487190e7a319478886010aa613c47898f0d108e46b40d78eac8e5f10741cf821f093e044c01e813702e601c43978eeb1ab609bc3ff80e11db2137413a8ddb1dcd1cbe09b8275083a0e7c09b8173043e044c39787b301c203ac6ae47b38ffe13bc26e8173021a035406187b321361c6439e8c650f8a1f1c6b586a30c0215623ffc0d5018600a400d8e0f0aa51f1684d871b0e4e00f43e2809c8f6700f408680631aba1ecc1378edc8f8f00f4086909b05921c64390877905f61f146b3826f011a10b491d8d588f8b043484d87190e7a463c01e8063004a1ecc152819904de3b8476d922b1d491cbe20e821f093e044c01e813702e604340318d6301c21ecc1378ee2883b0e7c10f849f022604dc06a80c300c61cbc3ff87c50ab210743578c870226211c0ca8ec0883b0354061855900c61ffc24f841d0d5e066c6c7441d81d200f488e80d50186154c277855900c61ffc08680d118ca43248c7885706a6167c0cd85830f8e17ac2de86af083a36323e3c6af1b291f1601e810d0c021f140cd87c718ca09d46ca47c581d2321c88e8c651c291cbe1cf821f093e044c01e810d00e21cbc300859d0f8a1f1c6328c871ea91f1e074911c8f8b1804089821f00e2066c6bf858f11811cbe39787c501aa030c2a984ef0ab206a403886af10321f1c0cd8d728f8f01c440387c718fd2066289850b1eb1201e043808d1af51f1e03882cd033636023e2c071033635da397c0d50186154c03884f5108e065475a439f843e044c01e813702e60e7c3e280e90f8e1cbc03b84a1093e01c47a9810d01aa034438c873d0f2e31943e18cc31eb611fc24184dd09e617ac7ab85a1096d1cbe074849f094200f403187ff04de01dc39780630ffe128401e810d0e321cf43e18cc308fe13cc13a8f911e42023491d47ff835203a4086909b05921c6438e873d20ee1f0c2438483235d1f1e137810d033603a425080711afa35c486587190e7a41dc3e18487250236d23d9c0870f651f1624f84a1007a0434039807100c6385c77787c51ad2021c070826f1dca1ece0f887b3219611fc90147c58f8a09bc77247c580e23bbc01e806303e2330c27982751e2e3bec046842d2406426a3d9c1f1010e038486587190e7a41dc91d814f090202e4122439f8b32127c2508173073e09d43d947c1912e121c45547bb8ffe121c40347b3807a030c038802900363bec7c58f3f01d211dc687862d1e42432c0f8871b03361c546c9910f04390e7e1c6859902e609bc075803d00ee1c6483b873d021a01c41cf84a1093e3d4c7878f3505921eca1cfc10d01d600f403b87190e7a41dc250807300e200a400d84770c720e7c93e819b032a35f44238eb8873f03ac25082c9231e18243dd839f06a61f048ba8ee48f7712847848f310f671f0c0f8848704890e7e06980d10052009420183fb0bba1bec1cf87598aee1b32395c3b70145108e03692b2884313c4631441d882631e2159c275026f087c089806f00da04dc649810d056633e42828421036e163c3d98ce50e56108c3dd806d026e044c0378c93021a0acc67c821f0a0a12746798421036e163c3d98ce50eb21cfc63b8071199e018c20e8d0f198e07c4385842d19ee13cc62f80e710c6421220ec06d00de324c0388ccf01a2030c2cc81ed083a0dbc67883571031108e0368137022601bc649810d056633e410f8505093a33cc21081b70b1e1ecc6728c770052006c23984230b32401a3ddc13700da087c1598cf9093a33cc04387c718be137466147b380da01bc6498071199e0b240799296884331dc09b806d043e0acc2108cf88eb331dc09b806d043e0acc67c811300de324c0868c65084333ec30184211bd51cae024826b198d0ace036806f026e044c09582b30e561d143a387af0f2a05d410f806d19e610a40378c9300e2333c06a80d1018601cc30385590d46218c40b85130c821a8424886ef0b1e48f467d472b80da04dc63b8607018601c4667806f1926044c086918f19e2034420b81ec8953025c27e42b3822601b40378137192604340388ccf043e321c62f80430eb213742778cf70a1610b4159873f231e12a467881af0e56327a159c08700e201b466780d300c6009c3cc87270e161dcc25c81f119be19ac663829905420acc04e80e519c912a609b806d022601c4667806f1926321c62f8759043e13bc0cd8cb309521494086918f029e33c42c78cfb252640342cf856d0e5616f23acc0d50186154c254c60718ed) (ReplayFast.packedGroup 6 0x11dc2398d0f0c5a137473a81f121961c6438d87970e2a066c10e8d49054209d48f58e8b1d460a8c285842d097248a474240bd84ea3a2a05ac06f0fb2127c2508e9c816315842bd40438902091200cc21f022604dc1cf80b1017a010c282852502e601c403680190a7232b466b8c57011a02d413a8ccc816b01b40388173195a02d41668cdc816b06a4086807100da018c3a7908103be0d4c2038409032a334463c8c9c8033044c10f8137073e02c405e8173021a01b403182b30b32006465d835f011a10b46878275090e32ac658804903e20b248c24019816200a400d82b30b3211cc089821f026e0e7c05e80430a4a13ec2ce85f500da230424385910b1a006405a8133011a02244238ca4826703c40d48505021a018c8408355250e07e435f40b58226087c09b839f016202f402180f1035214140868063016a02343a7908103be0d5c20540b580da09d46754019843e044c0868137073e02c405e804305661674014801b0b3211cc460847f00c602d416482d7083a1d1c864823d003204cc09883890ff5107610f80f109ba17d428287a90d5214fa1afc10d00da018c65d808d085a343c655804903e200643ca923919810ace10f8113026e0e7c05880bd008614140b9810d00da0acc65d808d06be1a7c29b81b70b1e421416488a686bf31f409b42b38226087c09b839f016202f40218c57117a163c10f8113026e0e7c05880bd0086315c6f5404382e601b4014801b056611dc23a859909ba010c1af84211a2a32f420e80ef1bb91076086806d1bba06a4216850b011a0354068806d00c60b243e3872f0b1e1e6420e8d18884305cc1598029003611dc2cc804306be11d426e810d01aa03440368063190e319c62a808d0a1610b413a81a918ba03bc16487c70e5e163c3cc8c6b083b460c25b435f80e201b466c8c8718b1010e038806d0bb2010c04b810d01aa0344061806d033632f465d85590a1610b4351835f04ea32c4918841d036e06bc0da8cbf193632d42f884210dde1edc95b8cc086bf0b5c66042b382e601b4159835f056605cc3ff846904ea01c403684230bb3066c6564423812e01b40cd8cb1197648c4164850b085a10740db8cbf0c024b02210c06d00c600943b9922b195d1076031819b0086025c043810d00da0094840872f06ae1dcc65a8caf24564aca159c173021a0354068807100da018c1598c870ffe319c62a8c5909ba0234285842d035209d462e80ef05921f1c397858f0f3231ac25b83db8c02460a159c17300da32f46348ddd035201b468a850b011a01c466c810d00c603bc16487c70e9e42042c7835306ae346468282b30bea077c0ca840718f2329a159c0d501a217ac42b859f0b06211c2de40bd81620e7c09b81730226030c0368029003602f4159847308ea16641ed835f014a31a21edc21f07b62224442858f0d3d0f6e296852f117a2364243865511a90d7e0cd8cbc85670acc05884f3017a0e7c09b8173043e01b4014801b06be021c6348c5518ae1f2c2cc84770f92121c32c87cc86bf02c427984dd017a0e7c09b8173043e044c036835f197a32c462a850501e60f6c0db81af197e23dc64d43db808601b40388cad0592018c84182a911550d7e05884f3017a0e7c09b81730226043410f80d100e201b40128c7518d2316462e850505921f1c2c78c6b25660d362d9818c817b13bc3ff40b1873e04dc0b98113043e0acc1a6841d0f6602c405e835f01aa030c2a984f100da0f6c289819b18d90f6e06a80c30aa613c40d4810d00e201b4031819b18b2317416480ef2102104c1a98c7925650d7e0b9841d017a02c408686010b320f6c1af806d09e21084288819b18d51086036842103363172210c10d00e201b40cd8c590bb231aa1afc0c3003602941af43db835201c40368cd319d2343416480ef0b1e1444842435f81aa00a426a84d30826213c211861b18f216d41af835d0d9902f6058810d018601c4036801b195a32c416480bd0c0232fc0db85110b1e421491884f1014902f620980d501a60344061855309e2108c8ca83a318f216cc200835f0df902c6086806d00c610842148897017a02ec058851309061d3c0a787450efe218c62983db1981314e0368cee87b701c403683db19b9218e0368d0887b7035406880c300da0094204835707b6077c1c985f5033606540c5855309e2314a210c10d01aa030c038806d00c6334c65b8ce919fe0b240d480ef08121d3c0ef85f5033610842a947b3843e0e7c1a6841d056604dc0b98113021a01c403680630f66218c285842d112e334c65b8ce919fe0b240d480ef2575225e086807100da018c0258897195a32d48c7873f0e1607c4455c26f1955225e025810d00e201b4031889719ce33348c7873f0e1607c41378cc4912f06a4025810d02560354068807100da018c077889719a21bb420482cb0f8e1d3c2c781df19b617d4962859e912f03bc0d4810d00da018c164873321021c341ab81f104de3322431c07100da018c65d8cd719d6340c0d480ef05920d5c84085131a2d1f161d090248f6704dc1cf811301a6034420987b30f8a030c00d872a8f6705cc3d947c7835203bc84247b38826108c1c18c788bb306dc2c780ef0592421220ec089010e022c068806d004a10746298c5b074e062a20ec089011a030c036801b108e02942788ca4869b0e7c10f806d069a))) (q (ReplayFast.packedGroup 6 0x24126decdb5026a12ac9318a39147635cc32d8a329b6f15243044db5826a12ac6da83b31b6e35dc33389189b6f0cc46db86671b7136ee22b857e9b7323944954db59b6a0ecc3338ae89b6b0cc42558db51b6f04d41a383430d7619d413e82a705464714205817707820ec26dac66712cd35a66b48dac9b670ba42054dad8cce27526d3c31721f135a62558d691b2b41946ca88e50cb6265a6cacd950d1e23944c84d958cce276a6b4c4ab139e35cc6b489c89b27094c6074d9183b646dc152840e9b1f1b7437e4d8d8dfa1b7450d8d7d1289360602b80aa9aff085c7554d7d842e47a26bdc43d221935e64b98d7312d935de10b83469ae7184c347866e9ae3116c4694d6b813613aa6b4c65b1399359e37387569acb1b0c2dc42af81360aba40ac0191029357618f8d489ab70f3c2064d5986861af42bf4d5782ee47126a6c43f0c55352e20683c10e05352610683409a8f145c3584d458a2e13526a1c1db1a7f14b42ff4d3d88b640a269dc33123f534e60ed8d198b9217ea68bc9cd236a275268ac3cf0ded344e21e8127202a136a687c5170ab1343636f86529a1717442d24cb983b632e2681c6d30ba21bda677c4db0a2e13fa675c0d9080533a62e48bd099cf0df41b7487f803221fa671c01910f120f600c883c99c305f48df4cdd85c6336e0e2840099b30c849484cd7981a309c7ef8bf299a717444d94cd182560d0a06ac31f068900a601480d4999b1b541e786f481ab035426d4ccb887e136a664c3f11985331687786b099871b943824cc1826a42c265fc1e90c1132f637186529977070c08f818c9973170c2fd4cb78c1a018a65ac1db034532c63768cb2995f1584656c60d19570c7c88d4ca797861a245dd4ca59f023bd42fb8f8296971a143478b4a99471a143478bbc994317142e48b8e993b0c343584bdf8ba22f7a64dc1db0bf5325607990da99231a0c5e04c8f890e190a646c3c92159322e09a90449913115c814441f883e2d42643c1490b29321609a857c98ff04d49314c7d88da08d431e4c799c4a38bc3788e2c98ef04d45e44c758d12489a639c135068d31c6116863c8fe300643f84c6d86de1ba2635c1db18d314d42ff4c6783b60672631c20105c20a7a62ec6dd0e01316e08c814698b3076c5794c57837607b262ac1db0bfd314e02f910698a3072c0ad4bff81da4a3240dd25910351e1e215878691ef021c93948d988a622ba46ac0f323ed23060349232917b06dc80d48ab8a1243723d8c0450f61229e0d99264912f00fc917488985be48922d6c5630b592216078908e90c703bc862484f8a162ffa423c2d321451ffe03590928267140c09940c3838e030a3fdc1c7069902e607c80b88fb3072487647cd81f602923dec0e10f790d560e383548f8b0b8c3e247cb85c23fb23e4cf771ee6127c67147c180ae08e23ddc4d709aa15b421885888f6f19042c647b38112022c8df4773842e0aba3abc33106e11d3e36986f28e5f0f9437f470987d649d234fc0f7014517be36583748bb341ac03c459181f602a22c6d19d0e1114e60fa8f748903016c0a344238dae1b4c6234421883e2d3c3418b54883f1a243428b48883b263c09a8b0c873f2e0c2298b4886bf2efc22d8b8486ab049c93842b383e20b54121423d81ea465a10fc56d0b7107e60e388ac826f189401b41338856137c25b4113840240b2069c40122f60fea061c51f0b6617ba05ec627098e19e205cc2b7016b01640514063863e1afa021c64124fd006600c8137043e044c037806d02e6010c24f8c8b026601b403780b91915010e09b804302e601bc0368019043e044c03180b5191502e60cd8c50816b01b400c806f022631d40998c5080c705cc037803d0942018c1378e751cda03a48658719017a41dc03780711cfa07c416482450902066c6a488471cb60224087923a80c700f403780d5018601c42ac855302e61a8c26e8063190e02d47308d3904ea09bc0708e631cbe0aa416491f90f6102d6643826f016a03a401e807100de01dc38c9077033634f47058d4c816b01bc0cd8d3a80c7035406185590d4601bc0b980d300e239a473d80e904ea3a2475082c92136190438c872120ee1de484b9281218a3a0c73987c51d2d010e00c8137043e044c02180b50c02181c06980d100e201bc03180b9015a07e40d381ab035a397474d8e7f04de0e8c20983fb1cee0d4c8ba41f980de03440128e6f036606e4729841f1ccd018e24f803d0c02181c037807100c607e47348e611cde321c13a85111a72398c04380e1059241ea0fcc49f0c0201c4037806301d2066c0fc823d1d3e39ec6a1851104ea211c7448e570592426c0449056847b01bc0388063190e13bc69e8d4b1a8e09d4288808d18e634fa0fcc0c300de006c0528e111a8502d6021860700de01b400c8113191607e405a8c5083f301bc0368133908e07e205ac06f00da0064021860718ea322a021c019026604dc10f80b50086044a0fcc195191104be39487570439010e037806d0052006c0b98599191611dc687862d191a010c13a8c90808701b40378071191e07c402482c903f241dc021812e83f301b40378071191e07c402480c300361d4c0cd821d221e3142097c06320ee091431f84870f821f243838389025e1eea099c21f003202d403781370226034c03880290036009c01e84a11cfa05cc73680e90b32) (q (ReplayFast.packedGroup 6 0x12c45b54f5588b63d527b9c60f21c5323e3418c8e8a7f1cb429f4f5f92e2085c4ec4f598da61b545114f57819217ca7aac45716093cfe22d8f3e9ea717843814f3f88ae2bea6c6c5611b1932be2b08cae9e6b1a0c7844f318a96150c06e46238256498a09bc623026d3c8670b80369e2f17043814f1588c61622789c2171dd53c462e086fc9dd70d1c1a0812b0d763bac2c44f0f844608bc01b4f0d8d0a3c22785c50320e53c2675586a905463b8240cc2c710313c1607986a5059a416a3c2c45b08ae2c0a2eac7350f0a175277cc31f21c53bde2e086f69deb170c2c94ef38a6217fa776c3c124293bae221863497af17142e48bd69dcf1a1437c4ee5842e3b8e1a086bb0c653b8630786709dbb179426085ba9db7147c2f54ed9842e0d0276bc45b01613b5629784e69da739b42de4ed181b2154a765c5c11b1d3b0606d92669d7f0bcc2058eb9878240d275bc4ab209d3ad617986aa9ca314c47284eb18a6214b45894eaf8b820f0462e4ea78d0a3332752c4b110f93a8e3688b1e9d431a0c7054e9f8b82317274ec0c90be13a6e25584e89d33147c26a4e9788a240a2748c5251d1717042fc4e898b821c02743c4e10d553a1636286fe9d07008401a84729cff19049434e7d811e025406080cf24990a46013820b0522037273dc54d09f539de30f82250c7939d62988535130939ce28f8d8e9cdf184c34186709cdb147c2f84e6b89623932734c4b11a150ce619b8339006d399e30f820a99df33bc27e4e6389fa398607d85589cbf0b6c14c4e5d81b617aa72dc3e50e01396621884d49caf019c8484e538b9217e2728c52d12511d3e2e4874e9c9b14b47ea4cd18aba1af46684d938dce364a725c65717f9391e2e8874e9c8b1a143534e4385461aa2720c5d10de5334666885889a17158c6854e3f8d0a19bc35986f49c7b0bcc66b4e398a6238de04d84e89c170bcc3544ddd8a621ab266bc1db08212dd621884d8920b1b443448ddc805324142cc802916ea199c2558cd696eb24142cc866707660edc48280290ada16e40bb8e3709562dd45c38af11c2225ba5bacb751c16257a71bc0290cc638dc1db89d5088630e4957896e9c6f24142b685b91c6e15b42c484ff012e04ac0bb81a09c6f00a41d98525184e31545784dfb860a09ea6bcc4531bf533a62e28ce88053199c48285990051319e36286fc8053319c0148d79138226744e389b71c3f170c8814d7998ce00a46bc8cc90e060f946c1890509b20edc218843d0956198c70f8589025635fc718d263120d35e663380291af227044ce89c713b6171488189b6805300a44e38c67138212ac710cfdf136d00a663383b31af20edc33184ab1b06332470f839300521c0c6a383c105d235fc802896303b6103a70fc967183a2ba46198a3903b6184c33a8411054647a270eca2b15ba0f3c60a4e1b945635f44ac4e178dce383631286cc9af338341db84ab1afe19746bc4e158ba217145f14e0d98ce12ac3318c07183a3f7c5f64e018e2e13fa633c3b318cd37de29684e69baf0d1470486349a97110c2c44d178862017423a4c678cc624141db856d0b72345c6eb8d4b1bee12ac2b685b90b3213740bb839318ce258c10b856d1c19319e83291b505a646dc633812b026216242218c55242e039c10b91fd216a02726a5cdd7076e12ac6a58abd1232026c27584531569352e48285991bae0edc2558d4b12c62ddc04d84eb08a62cf26a5ce0103b6352a6ebc9050b322ba460e81db17da17ec2e48dd71881345e0bb84ab120216644e68983138e345c0ed819d033e04ac15385890886485a708c09b236d383e1c18d669c1b485c70483469c17026c27581a11c13110c09585889c03076c62a85fb1c0217245f690650de21032700cb8d0a5a2d6a6ffc56d00be26f602d8588920b199c48289bd178937d61e7840a937b199c4de4d8d8ac624e24dec663137a37d448283b7199236326fac6631bea24145e684ab20ca1a3c32e8bbe9beb24145db4cd386620ec2657c563173126f64d489058cc6199c48289bd1b06332466989d51872310c5208caf1819334e1d986670cc624146ff8cd3137a0edc3048df50e0618246a383c105d2073c1c98e01081e2ba46bf90049c0f1584701c55f17b1380638183c11a8e0ba430481cf081e260a6ffc9bd1b1e167a014c4db086200a404a870307e60fd406e854d0d6203e427f4dfd88b6115c5804dfb8a5a3f4a6fcc45b0af5334e28b8cd29bef35fc48c4df589b6469c011869e9be7017c23b4ded8d1e1b443794d958ba22f726b3c2531acd334e2a484d6937b365448289bd0cce04d46e98c0c937b12ac4de89d70ac2334c2d24deb88b615fa6dcc09b0345365633183b71b2a04d448286671bd635fc6dc4deb9ba6301a6cac905095637b46ca8dea9bdb12ac333865513b635cc4e84deb9376273c2b085a50ba226c26c6cd8d176d378610b8c729bbb17243794ddb830e0fd42dc8dd98d861c02482c9051baf1c0c37e86c3074616e26e4c13524c628e26e3c8e5132d241633189049b8b184c3478c8e9b8710446e182b0920b199c4824dc383360d1a6dfc5250bfd24161db890513522f144a28d7f176d241633189049b7b1b9c1ba4db5841a0d1a6b4c3c10ded24166b48905026a199c8228bf292130c543584905876e35a409a84ab1b6a36f46bb81351b72498c4848d730cb6) (ReplayFast.packedGroup 6 0xf0c54b49e393c627c41ea8a4e93c70f3c1e489e293cb27cc1e783c913c93e3e8038f8ea6cb2b2c09a89829c934d9472484e31a654d9627284df1a6144ce076913325b10d7e1af8c32a6c7043484053618bc21bf29afc5150f69492e070924aa6bb01540a3535b80ba051a96cc4df25b112362188476802b00542464ad58c4234324eec3cf13b92a0e50e8a7b07862b32512ca83144a0f0c56a4ea38da63a8a20ec41d20894d662ce85e8a6af008401a84769b0f184c92e4d4f813609fc8e3483184fe025404780930122026c6c38d4f096205f4418535588d24892893c5c30bf1335606780cb012a024489347e5841a0b0a0bdc50b0fc905e60bc817b20e523b666a88eca6a70334065839d07f54d461ea86f6a69f0254049867ea69b161c23b51a7819e469a86ac7ff21aa229a9a5c03500660cea0b4c46902d2475a706c6e31c194d26019857325cf16f497385b6914b13ec25588a4a68f024c04a9154a68b187c11391d6864b0c940968342a6870adc38b50bfa17e1ef29a0c5c123a54cfe4da853513114cf62d9900a83ef07c40fb8340a1eb43d4963533b89e203ec28b8554a6730b241225337826a2c2a99ac4f523514cce12b827aa33703b48cd5331826a2eba05fc0f3017d4cbe36a83d50de94cb61e1840aa65709fc1555329887a16bc26d5327a00a00da992c3f11acd4c8e2de81f90b6d3f4633584b109b23f4289fc021227d4c8607590caa63f0154055531d8a3e468a98dc32306853bee07680e91df51cd603280eb058e1cd2867d0cf21954c666c7910120690e5e1ea8327072d4c363428670a617188433d4aef95de4c2c98640178552005c004875f0e4e1c543d8821d0c221134318508f8a9213da577c19b26192946361908e93e72bbc52883d513e51ede28987b6a62f09fc52a84b114b54c560708078a627146424c5311a4661c02756c5b909a5358e1be84249aab35540cc81951ac535566aa819b1d594c3e6ea81971bcd4c366af81951aa14c2e0cc8ea8a61323a43f58217102104be02282a9025e1ec2983c03f00f11dde3a88776890b01ac24287b4a60b00bc23a5303852619ea980d23f052d4bfe28f85b324f14bf60e283ad230d4bee28f9278a5f316840c652f7886a11d297ac63b25ad4bce91f902ea19f433c17c506f859641ba978c42d0a16123a977c0c501b21552976c5171cb14bae0c592e5803e4b92974c32707314b9e0e3818a86c30da41b08424817f0b3405f476b83e60a8c3b552e5806611d2971c03500660cec88a40118022005c83152e188623a6296fc7410e1a159487952dd899216f296dc5dd0b714a8607592a100f14b66281853ca5af017c11c52d58d8e16e42de843f1d314b4e28f84d2a5a3156426184fc9a8f351c33c52cf89a216da966c0f30a0e4172965c05f220d47b627891eca10f06ec0488105210d1c3e215804d0e1d41c60df9070a1b3019486c50ff820201b40e690fea593024c17080dca58f142c216848c84130a6c14b82090cf14b1608f87faa27b06dc89e52c181f6145c27880a50046134a95dc61b0cf54ade29885fc9d130f0474452b38256478a956c3c508154aa6310828ea54f0e0c1b75297821a159c2ca5293895619e2948c21711ad4a360be90bca517157c2c95289826a0d0a941c1350b0149fe7a2858f1e9549f6364927b8d820dd293bc3210d7d49ce667864119e91d960f887650565235616688d48f6303943d8424180d20902256c08d095912be04684aea103019c8404fb18a063ec2938c1a921e5466e251804100f12ffe3b1871f00ee001c122400597fe128480c87c3002a00148cd526f81124aa2932c17d0b4d49562ce8a40a49b0174239523d8bc6182291bc2f3081d48ce1f783ed01b948c62ee8608a45f171481d52298cf61f2c3295225811e025427e521b812202542de512f88f644bc27b521182ae0dd2905c3732407093c66d52018d861b1409451f9879225e28fbccdb06dd476e36486c106e546be30f82250496082a8d3c0cb0be146862b0857ea33b07342004f8f9f1e2bd28ccc27f237d465e19491faa32b44743585185896235ca8bcc48717f13d7623484fe9e3b119c2b785888fbb3d743ee8f1ca20f0254883516b87920e628a1c2db0535449e2f885baa23b0b6c33d511b85b60a5a768c0c51da1443e0fd829ca21b07141ff4f7597b23dd45f95107886200da87cc0db052d43ce086814ea16b42d448050ed887a134a873ce1517b217246014f57818a3d5a7c6c4231f19428e8518972a1c71b548ed4f8f95420f0c5224f8b87921032676cced1f16127c7c74e239c4632ca86ece990b79380e6578e031749424637390970d99401e803909093bb0f244ee50c9951e172454050c598a205d285ac97d04fe2752851cc4b04fe2a8284dc32d065e00da84bc333066a00da849c51b0aa538ee0348e3aa123294c1ea89f499430dd48488370973b32845ce509185c60724200508f8d960dc24f0c3c9079e2782835cfe314f1415e5448fe3145540b61e48396973b2e442e88b9ca0371ba4366501594920f544f55007879e0f244f34b8b96b214b45c55005823604743664fed879231d27e9c52f0d59266e4cd852d13293f362b984d4897f13ec8d384bf20211f4e00c87d29f2304ac1a34f8d8da22fc2201c0c7018a100a7c1c96d042e27427bec24b06e93dde21784969eeb))))) (q (q (q (ReplayFast.packedGroup 6 0xf8617e8d2f02ce346c08582db05be349469583570e8644f20a7cd3704da349c17e8d2f02ce346c0858393029e0b7c695835707c21df489e414f85fa34bc69b864102ce346c0db858f03063474868802504ce4d7c69990871a62053c3ff427384e6313a1edc641002109b69cd826782ce346c0db82fd1a5e163c8689207002346c40088490830734dc9b48d2302ce346c0d782fd1a5e4344320851304ce060c693939b22020d5c9d28d2a8307099c06d82fd1a5e4da469181671a3606bc085807b05b60b7c6928d2b03ea0e541ab8891108e440469a875f26be1d2469983db0305099e17e8d2f26d2348c32081671a36042c012802b00f6425413380df26be4e6c45e80dd1a66349c1ab851b0a2e34ac6948d351a62106489b90d484cf0bf4697851326d2348c0b38d1b035e022403390d10e6e419c1338d2704da010c627914f800e41ea133c1671a364da46918d2905fa34bc28981af21a20224033873720ce190413392811a41440617e8d2f0a26059c68d81af21a202249b48d230c8215aa84ac2fd1a5e144c9b48d230c82059c68d81af011243441a9856b117b0bf469781671a36042c012802b00f6037c9af80dd1a66146c28b8d35117a34c2440c6010bd50bf69d182fd0ca2348a17ec1671a3600cc17e81b7229e34d217ec02b02ce346c8af83571a5643449d1863f22024e941a9807b1a520bf46938419212a34cc9af8df11a4a47cc68e808920c607c43e28d2085fb43449cd9101274618fc6f88d2502ce346c8af83571a560d4c440937305fa02242039366910334dc01986a527390bf69cd937305fa003c4408774a74b0b7c1718d271a4a4e6c6f851018066140424950eb82ce346c012802b00f644040838d2b21d60d5c69153a38066125a8afc033092e457c2908d3502ce346c28081b70a3234cc9af90d10a3a34c404680670e6e419c31f8651048e348a3a1c7430a714e7e1ab824284db4e6c32092c304d94e7611b8d32a72334c431f847aa7034e043db8c4ea71316e426d50d19a6e4e4469182d71a6d433e37e8ff78d8219e20b0c1b7035a346c0b08d1e97ff06b47fb489185ae163c32090ce8bb3419c29c407ba72a01ec4488d3317fe34bc06c84a3271d01ee4488d3300f6140c6988bff26f101ee9ca88911a664d7c9b48d2300f60224001800d1a3a070c0e28d1b1a5617648c7407ba712347c4488d3326be43449b48d23034a4e7c03d8d3505aa0b242fb807f0e3e1d4420581dea72f1ea429d5389912234cc9af90d126d2348c0d29007037606fc6278d1d1a56022416a807aa6bf03b49ca50d18c7e2ffc69780d909312ffe9b48d2317fe346c0e48d2b05aa224469981bd1a3e03c48688c4f094214142c692078c8234da868cbff271138ee24e916097ff2244699850526d2348c0d28bff1a3e03c471d858f1a6a07340e38d2b1a3a481c16a83570112420271dc8911a662ffc68f850501e200149ca4bff912234cc28293691a46401c0dd81c1037e313c68e8d351a5603b42c790d091234e549b48d2300d206944488d2b037e07140e68d1f1a3a34d4074808917fe34bc71d8d2904ea452c6938d2d0592010483d4e3b8a2a34da5ffc8911a56071468e8089037e347c07481cd1a6a072468d920726d2348c0d285110b1e319471d90191a4e1c7c86593a6912309244488d1b037a347c07481c31a3a02240e58d35034a0364062840917fe077c2fa855926d2348c16a8069034a1a8c4318d3726be1dc25ffc8911a3606f468f80e90386347404481cb1a6a4da469182d500d206943a687510f6a2ffc288863f273a34ba448d3691a460d5c16a93a5272e347c074889122ea4e8a9d3c26b1a414e963a2906726d2348c1ab81a51b9a0acc07593a39a4209ac69353a1a47e0a7a9cfd3691a4606940e581cd1a363734695539d8a1a11ec698539b81d64e529ccd1411a5d4e5e0de81bb1a3641e468e5395a00e313a9c9c5130a1e34bc8098d3084c309846275391859a427a9c7d1411a594dc607690d8a65319ec994529b8392056a12cc03f04b105360a681a902e6347a928c3831a5144260819108a2db140c892c42b0971427e12f8d2684c3098469442499a4e09d46944013836a019c1ab91250e66427c3b0801304914496006800f2535407e35280f3058a0b941718d231a4a4dc46908ddf203e4dfa867c2490e86494264ac6a519290a1616382a3219e44941424ff78a0e3fda3c9d16d1a51096669482591a4109b61368d20829f1e443c9901920ce053c0098244a71b06ac16587b4a717022c168873282c3058469451ffa22a47fa9c4c1651a35484e07e9213189e4e0401f9382a70f056c68d53858026090a9c1c0ed00f14e062508171189d4dfe15182faa6fb147c994537b82b20dca9bcd0131a5d37c60458df0a6ef34949b3d1f31a3916c602f81a5035a06ac0d481a71a6a34ac68d8d1d0a3618040378091023e17c42f591f50df616c41b281ff26cd20fe123856b20ee000c41f5371a6e24dd607982d709421eda976c4ef25d94dce1649063258607d469087c51a494dc6627826d84da34a23edc003001e1f6a9b7c2591a514db669382cd01e612843db936b9a464da61318d2882cf059c6945367a22a00da803c2791a51374632084290a26124254dc0dd0dfa146c3584a97814613fa51fcaef1ba127ce4f98a9b078628fa527ca3b15d6) (q (ReplayFast.packedGroup 6 0x34ac0b38d1b0006003c0068d2101761c6483b939f26de348a05dc00701be401c03b8c4e801b023469881671a3634ac003800d1a3e4da46918357056641dc38c921326f100368038c4f011234740468d31001a059c68d81b5000e037c004807b0812432c38c871f03161fec3bd873d0ea20e4c69a87c303be17241ee40258c060f82003c0bb1a5e07d4003852102c234d2003c0bb1a5e09249b48d2303ea001c68d81b51a5601ec0398d37004a34cc35292091a4a0b249cd82610e421de49bf8d2904de3482003c0251a66053405d8d2f04924da469182c9200e313c004807b02b60d4c130871920ee090c12380070c7e11ec24a8d311a5a060c69b4261804a34cc05d8d2f200e313c8cd938e83eb0094699814d017634bc12493691a460b248038c4f273607d46968041094643643ed808d272107d605d8d2f085e02ec6978493017634bc28e8d31011a125c31f8260804b02ec697827304ce34c469b80bb1a5e146403d807305b609b49048d250cda4da469181f5029a092416480091bbe1d7c3b390990f321e04144869d07261a8c2aa84dd097616840bf802485b7099c698808d04c202ec69782738c7e4c4a130c14d04924da469182c9200e313c9cd806504c109b6695851900f606e40d58d351a3e455c30288870be1099e05d9378829b4e4c69b40bb829a02ec0b38266829b002403d814d06a64e1c13681a91a3e05cc694414da6d2348c0a68d33240e401c62782490592091c3b3878104da4e6c69b858d093e34b48ba8d210b62347c0b18d1b036e34d428d900122221a8c37786a084db4da4691920704920b248038c4f2736002403d826702b60d4c41f42679a6e099c31f9007189e09249b48d231a36053469982c9273601ec3db851307b600646f8858f1a4a34d4300851b0be24824443426784924da469182c9200e313c9cd80651a6e1904289880904c3453c831414d84924da40a64203858e4dfa0c4c7af0d41060e29284a31c9244cc21593830d061c643cb84b882a70b34399414f8a0a1274898414d9a4634dc9ba93948297080c1b382568217186c31e402ba4563472012c3ff1a39004e0d6923480233734691400985fa34bc00485131a6d002669b8013029e34d401281831a3a00ac693910b1a660bf469780091a461904133814b02ce346c86880110352347c803938080570bf469780091a4619040a78d350026099c0a581671a364344012802b002206a468f9007234a313c9ba8d328027052c0048d2305fa34bc0b38d1b21a205340858d370c82004c69582df05c6349c692901f1bbe34cc3b387952472374469885ed1a59042e06d814b0012348c0a78d3505fa34bc0b38d1b021602b49af939b1a66349c87582db02a634dc69287450c8217620a6cd37029a060c68e814f1a6a16cc69885a10296002469182fd1a5e059c68d90d10c82004c25e8d2b0cda0b8c692414d81b6052c0a78d3502ce346c08580ad26be4e6c6998d2721d60b6c0a98d371a4a1cfc3cc826082970024691814f1a6a0bf4697807b02964d7c9cd82671a66349c06d860121d60b6c2f58d371a4a190429c8dcf04c1052e17e8d2f02ce346c0048d23029e34d40c18d1d021600940158189035206d40a58d1f1a56401c3018c4f07c234dc6988641085a09b48d28d330f7e1e4480c814d1a5109b630180c701b644441f68c568313002469182fd1a5e09cc695818905be0b8c6938d251a6e022c0fa8e7e831306241368d368313059c68d818906a609cc69582fd1a5e019c86887330e3a0b740048d23030634740b38d1b00ce43440188df120c634940f883ad23e247cc690921f0542101c82e8d2685bb121c03f939484e7059c68d80091a460d5c0c4cd370312002469182fd1a5e4344320856b04db0bf469780091a4619040a78d35030634740198025005601ec045808d10123494698851f0b66136c06e8f570cee32f20c4c0091a46053c69a81831a3a0bf4697803300f6036c0c4808b011a349469885b309b634dc2f986770c8232f440441898012348c0b38d1b00ce434439987611a6e0bf469790d10c82091a004c14f1a6a00241708d251a6e022c86882dd1a4e4e6c0b38d1b00ce0b9469581b50e721e7c13087b50e9a036c03d81891a3e10240da85eb0bea077a130c1831a3a0bf469785a10b66213c698418980120b84692808b21a20b74693939b02ce346c03382e51a5606d439c879f1a6e036c0a78d350306347417e8d2f0c060f848058d310b42213a004c26105fa34bc0b38d1b04da053c69a826703063474868810b006209cc00481a9036a347c69586031a6e19342f4818920e24db2326c14f1a6a060c68e8127024a00c437d86cd0c9a494412b43e18a3e4cf2139c2fd1a5e12840a78d3503063474019807b011a000c69880790a3e16cc26987230bd613743d485f50a75002603390810e72431c1a987950012095c31f87be84db053c69a82670306347417e8d2f02ce346c03390d100660094015807b1a66469428d8d1f01ba06a40808c4f0c0217ac2d085b31a6202342168731218e1e64020803f096e34b469084dd18a5099e012802b00f6037c9af80dd0a3634ca0a7d36b029e347c1368d2705fa34bc69b864102ce346c8688d2904ce03a41394267836e163c008414f84da349c17e8d2f1a6e19041f081671a3601ec0a78267117a0d4c1ab87931a55) (ReplayFast.packedGroup 6 0x35e270fd013046e125c2498521061e081c19986c90d02106c2cc859b1c3a401c36490130d02124c2908497046e11f40398e1f1dea360c7ba4e1f819e1b1437e8e4c9c3b166c3648681239a3034598865d182214d480f8fd51fb219b47bd441b8b361664613841b0cb2307220dc5990b362cf4365860f0c62231c2218b77200e1622187d0130d9219e4838830f00e6124c067903d0b36166423e841b17e6309c62585630b86387220dd013092614848e680cf046e11f40398e4d0ac6387c1ed8e1d0835387e0399013046e124c06785211c9a158c23e85c30b261b2c3698f75212e0bf470f4e4da39a1b2c5f18bf91c9a439c17e8339212e2a045118f5926a13f161e486f69eeb3d6436d8a449deb158c77a4e4d9eea2fe45928b6b21ce393270fce1f17193db62b18e1d8da6164a187d0710926404c29091cd0b362cc424990130a4247342cd85991806166c8098237092e124c0678521239a01cc81e9099182a427c8d191cd01b61b2c6068bd90da63f2c7b682fd16de14b437b8fd50cda3dec14f829906620c3c70e4f6d981a036c0678339212e425414f8a8914560f547e2866d1ed93f2e06786cb1fb214b45b782fd0672425c84a8a8914560f547e5509fa026124c29091cd046e427c6068c110a6a1a147ec509f8d9219e284cd013092614848e6859b0b3241c4805509581b2036c0678339212e1012838c4930a42360c24b506d81b2036c0678339212e0fea81ec13b028200da80fd1cd0b36166436286fd20170f6c5ec85c91829401e2c384f687bf06e41ef4f8d83520542791c4c526911cd604587349c2f035c70b4f218a164ae2782c4df22d91d2603687489c77141471d46258c4a4c0a77dc0eb1df53b6e01d93149d830b7c8384eb78a2e47b273fc071259139c63778f8c8327070c0c94e5b81f64cd2148c337052139262848f049c2f0fb47604ddb8bce376a6f8c3331c2d344e2da8d129bbf404c8a584fa9ba303dc8d442618b6609826e7c05b207937363ca872300ed36b60f084249a6f1d043b09385231d34a602c843109e611d21efc2d907bd347e0e2920893af16cc80845ef8d8617ba42ec85d1f51275636086c90929274e2fc8eb70b492716177868b0d5126ce2e49294932726cc4ea89d71a3e27142e48dad13a634a44c949d593aa1b7468f89c51b5a274c4c98d358a6a34ce78885f89a631a243534d2f816618f2696c5c926a134ae0bb85bc9a53347c4e285351a3e17e44e24d27a02613da692c61923ad348e1e48d029a4307140c74d1f8b3a275268ec3c11985346e6db854903c61bf438186b10dca0b7c1fd8db70a920edc014908f09f6314e02c869e989f110c454419d826a0672609c47108ee016427d421b843631143478c4884371a143448c42808b311c62686831895005e0f8806905520114043875f002e1c54385832504352fde2f385bb0b6e2d960e28dd8956f03742f285bb0b6e461c36186c71cb6332438291f30d0127b62f286fc929b026c15848bf8116429245ec60721c1224602e934c909f0c841a248478256166c48f9045123920fe1728256881f103c75785fa8fff1a943eb87048fc7253c333894c8fb7054c36392dc8f873c6c79183571ce11e163c28b1308a62d92002c50500091efe2b684c92646162215dc4c92645053630d8153021622ec0fd8057057605323dbc6e326c10b6e28f82da8f5f062c0c881c70b6d1e7e04b82a50fb91e4e21d84928f030b948b2477d931e261422d89868ef701748ae476b81ee02a23b3c05922b91d2607e88be8e871b8c380473987860f5455b46a181de10241ca876a8d3b145c269417b811a05ea326c0c1019607b22ecc27f1cdd16c619491971e41163608c818c8a7304640dd818c897b015405244958876125a20dc59b1859106684d86cc87c327844f643dda67e26ba1edd0e718590dee01a80bd05390cfe264867c85fb11ac2c442e186520dec16ec13f06a10b6e21884da856725c44b18531126d0a2604a851f24410a162e18bf684e72f4c2e48bfc84db30045eb8c1284cf00cc2694261838e3b6a12cc6c30d960dca124c4871ec1091e310861b0cd109168ea92f70cf109060838ffe83eb0c8410b919904fe1dcc0cc834483071a0c35341678d76182c23491d7067e16220b0c1cd0be1054e264867e829b028c06380fb0ab60a6205dc37709f902ce36486c106e101ee0778152805704341ab8764802303c48b9400f80b2441a006c4c3234500262799242800f4dac6948007059209d46934007829a4dac00681671a36001c06f80c7200e313c004807b016634840f880bb0e321da483b824306a634a40078d27050a3494008841b1a3e41f4044802a8023401c627807b016634840f8800701be031c00680bb0e3241dc12183530ed2003c69382851a4a09140b38d1b002247cc12081af1a3902ee0598d21200e313c01f800701be01da059c26f1a5100460b38d1b000e037c8038c4f011602240598d251a3a1f8c836400f801a059c68d800701be401c62781031a3e06a48368d2906a61064007808b01124dda007c1671a36001c0818d1f0352041c69980df0192401c62780650f6a41ec38c804100fe34b42509398801b059c68d800701be401c6278d2b036a004484f800701be401c62781671a3634ac0da8011200e313c12c81671a3634ac0da9007189e019400380df20f6))) (q (ReplayFast.packedGroup 6 0x12cc5a28a670772265c1dd892b042e1fc442747818c1e490444186be89672c545988a67156a463c2598a048efb304c27b44b38dca158437e845d8b824992227c2e3041206063c092f280270604333801280df19f4037867a830306045824283864e28120c0c18116562c645844181962a3b5c5a2417f8f021b32009c77d160e060457d8a551602004c551865f16022bfc57e8b031e6a3832009caf70cbe2c0c57e8851109a2bfc34188af138a3cd446b887d1cde1a9c354844f08ba246c10684b304fa0a0c17480f3058605fc04b92530026067a0c0c77d1fd606045848f3f165d06067f58b07259e35c425881811b1d4bf67588b0aa59f3fac3be8b07162237f4457865f16913fae3be92cf1fd62c32967ca6314be35c452b4b07960a4b3c58a41818b823f74583417f82fe06048394b2f91a62cba967c77d259e3fac22d88d316a53fae5a08b2b0ac205f47f552cf94c635c452f4e0d8776246a58ccd3d16311df63be87810d8e19e23c0c6c321da1bf23bec77d0f02197c7065117826a1ad2706ce7309a610fc33d8e7309a600d413e90351b1e40bc2e08e0c8f031df47f886692616188465e82530f961b8c6c186ff07761e023bec77d0cf93d961dc89849e2304d42bf477d8efa40d49674e0d877a445c7888e0d1eca158422d88af24ca2982967d1a30cd13c465958b09165a3cfc457477d84fa0f043be86dd25e60ef48d18f11222f2bec52a8ce113093c4688b8b2b1e222c2288bce0d1e223d9652b8ce1130d3c4622d88af14c245344c84e0d94be33844c7477d85c609f43be8297040e3834334477d87823c441de91a30efa2cac5848b2d1e57116c457477d8efa3cac6708a569e57158409a8deb16893c4657d8a5502fa0e6a3bec9870efa40a44c4414d9e221b0c0a64f118992186c33f83a725b93b7e2378f650b1136ce055883300aa1622671c0ab1066015c0854c8f867e0eb496e414d80324d1c30d8c8f0299054e264815325fa16ea647c15308da0a541d2938095ab2c547aa8b4490f300649bf92cf006d21ce36087d290d71b34433c019222d1fc609a8b148fa7177437e40ad899e2ada038c2610cf101be31392d280db09f495d401b871a109200cc06f077221cc671801b00de01c403680ad04f6197c18480190fe21f4c433929110d521ce3328ce2804f184c647401b80de338c00d802710e6199443c487f8852117a43cc3bb047121ce1dc806e90db3c4440e48579dbe3cac2fb8f288a6714cc839483d8d96162240ac683132501be03780ad80320e4443c4073815a01e2037cce3107a01cc037807100320dbc1e0806d0cca197c433886b11ae08346d9827a80e7199c40a883d10ae00644398ccd00e601c4344868510d62b54436485790fe1b7437e85c10b3a215a9d1c6130ce14e7e3108cbca73b1b341d79300a73714b4893539985c6387a537ca6f14aa14c45324a6f8a5a14d4537539587e21bfa9c9c4e10f794e4627b823c817f142405f4fd59faa367c0798d8a9fab03940738f809adb142428a850f1fa90a8e1518d6c9caf022472b50ed8b5e147c87640138bee004a9c7c0cb076a10029c3c68517191cb628184e10a761cb404e53859fce16229c1c0330ff54e06366937f8aea15cc01b53798dfe17ca9bbc1bf03d94dd628486a50a814dce2c2900ea6df12049ad863ca6db114c76a536b810a079c08453698a9e1ac29b3c0c5018e17740698702a6bf121c47653519566076c59d428d8c520a3433d534d8c021542895c7cb20c20dc2882c0892209004e28180f1002644aa8e1c1c5238541ee0758065059a144c83d4b7995fe2d8422b8b78a693031406c85589b2b365460f533f8b8a170c593533d89be19ba748c55b1d22474a993c029239901460368051264d4cd610b90a6a62b1ac437e810121254c1631384d10d0132562848c94a607133c2de86c70d014bde2ed85baa59309c467c52b98c061bf2940c19b1b3d49468c981951d9103468e08d7901a23c8c84d5243807a03a403b523981160b1c3995235820e1562022c21b0089488627d80b509ed487e0bb85bd043e147c3dd5213810a09ea903c4c9234533462218cd0a3db1e4c32951d18ac6170c82151b18c52082a8cbc3c12071463e0be9098a2e7071c0c7516da4c6279a846c2bd058218f48f5867e8fcb025c3f2475d8f6242343ae515f93ba29a28a7c5c1193544f625591a2a26f007498251338c3218f2898c17d2151448604782c2a2171004880c2df0d61427e1db83bb2172427a875c12b216143560198023028d43460be92e8a197096417285ee8eef017c890422b844208ac01b42f981de0be43bb81dea14b409c9ad509fa3a20b0a84cc3c325d14256228852d0b0217fc838c19b09d940ce8e090330315407e26484faa00f115c9414ded9846309c6f68c2c9fb318f408592d49fa3097c63182c29f974b949734f7b85aa0b4479c4c5998b230a2735cfe12575293e0ca8f8a93c7278c5274e4d8792493a70fc6c50d964e8270ec121253535e609281908b27158c2e8859288370f5481d430fa026124c29086c9061e081c3408497066608dc2cd847d083638746bc8b251cd628126bcd013046e125c2498521061e081c19986c9239a0084340841b08fa166c32c8e1d1c3e11d46bc8e4d16d62834735c6db1de939362968e6b1fa2170c2298bec9af32fcc5c38c390b86) (q (ReplayFast.packedGroup 6 0x3c3e7cf84e51b393b766cf8faf09c63e82765c3eb26a62c0a75fc5e30e013ae61268cbc9d63170c2fe4eaf8b862072745caab06e938360b8827a9217242c4cb4b1b8d8e1b2c8f6490b842e24aa183cf53060d06761898b1a8027004c1d9819d0cce242c58a4dcf81f202a2485c90b0cce067200cc0192709369e00c93809b2300649bf4d718032373a115c0190455347e00c903c99b300648364cc98032347a662c0191b4d0a2600c8288826f006409b4419803210622d8c0190b61321e00c9088801f00640074bf7803247fa597c01925952a6e00c8a9a965700648484b298032473a58dc01921f52c6600c93109613006498c4b03803248ca57ec019210d2bee00c9106956f006484d4ab180323cc2555c019212d2a8e00c8f0e8673006419c4a63803243c252bc019244527f600c92089113006444449fb803243ba4e9c0192355262e00c91a4860f00641834229803208a206ec01901b900de00c8036923b00647f348718abe15fa3c0c26b0d610676009819d16262c34552891d16162c5443889870cbe2c3c46b82170f0121c60ed8870923b06742ce8b1490e332041de891c8f030edc48e419d802606741da898a833b21c44e9887114ae242c00989fd03b6296c29285310f0204d40ce9263208a05dc57c81a3012e17ec2c0857d1ba61704221855d199213e44fd84c9098213149c4478183b617ec2e08c5d07820edc3c04a5b9d9617f24fec6dd131a4cdc93189fd0722197c19883f119922c6c59b83730b82157c36b8c8694af1674485417f82fe19fa4bcc1db190225d61db892a9247076c779490b80262d141da83b7132e378449548758bba474a438c3b500250a0e2ee92db1f9a16ea009c2830cce2c5400983b9121633044cb401380260a0c4bc80ad10e2242c5a28ab5164a2cf45a9855f18aa15ec2be852508861fc427b899709560ef48da827f125502b600c924509920cfc056885117ee0a2c8779037156d21c62ee85491b6e078c38186b1060a034a428c4c9067e325c10486c110a11e1e8098652815b006406d80c901b202b235ac7030dfa1b0c36086e50b7247cc33d441da3961f4a175c5dd0fa621cc38186c30dca19ec8f992da85070bac5898b0d0d6a0a0c00985a11546107458888d31d56013432f8b0f0d0621f43c386a6883b13248d18b0f115e110c2ad8875269217948c38edc873714947f242eb80260a0c35a82eb07360eec48586dd083a248c1dc887112ea2c840fa898892eb157c82281350e1225d2491c9ed077221c443a844320524abc4c448758992398c2ad487191fe322c48f441d85d62c741dc841c881f197c59f439ba4be296a175c6b509ba0a0c4858aa3124621d44388ab316764d4452b89290bfe103c2fd82f105d617042838c5d21b60f040d98d910735295e1de89d3932a04d48228b2292472a8c35a82830026295c4918aad1556274c4898afb0cbe2abc4578f3508862ac42ad8e9111762a9c2ae80fb014604fc30688d70dae083435f831d06a1274e1de898b92fe04d48228aa692470a0c551898b13a63afc491498b85062a8c15089d31316322c58d4a5787220a0a4fcc27f0ce11e064bf921511fd1ad655186b515ee2c2c7588e8b13f11ad6551878113f2170435a8a5715f2157c2be81351ec9295e53185c114ad2aa632f8b368d6b2d0c35a8afc9547167414147dba30e16ea3c0c7810fb62c4c5818a639a7a2c8a3edc01313f217042ee87db15ee207458547db8f021f6c5518d3d154d1f6e48582830f02004c4fc85dd0b82295c57c8eb90fb5295e69e881d163527e66c782828fb7485469e891b1a7a157c32f83bd15fe33644c247818506004c5a18afd1b1e17042ee86b5903a2cd2141c90b00262d144bc8b150d6a1f6c2e085dd167a2c942af857b088617e4292855b16a60eec495870905061e023edc8c9140a0c9c58a8b250abe1b6c3fc8d8316991ad65ab8ab50d6a2cf48a787db22f628123edc32721323f8c0bb827d0b721f6c592855d1ee62d4a35acab5162a17744fc86cf0d6e1c041e083990d6a04d44cb83bd032a48dc49549f9956a27e45028a558dca1f4a4fcc32721323f8c0bb827d25b61f6c2ae8b530c1e1afa4c5c923077a26324bccb15168a2c1469e8b249217242c3338a669217299c36e8a5714be209c00989f91316295452d83b912f20eec48582171afe18dc53184430ab622ec4f68e6094b7006436e85dd18ba3cec1f793111ce6461c97b49f994ce291c2ce8a5d13a7453c6c7498b88b640a452c44b3803249842a485e31989004e25986670025248636286c9065a216637f902f0cf5215614f885185c61bfa426c621245115a62e085a4802715a40098a57161a0ee44c383bb266a2472009c5690966004c428885510b21c244268b2b13164cd4490484d8b3a1584426497592ea0c9c47f8781132521661dc856890ab296c2b0859d14b229742e180b10886274a428c3bb0ad12136428926513fa170c4fc45698966004c26e884d1612295c5898b0d1552261c190885510b205f41cc83c118ba197c2e08b0f24ca22bc46b804d042615a2554c3bd123a3afc552484d89662aa44264b07a02648a257dc9131dca25fa428c17d10a24992554cafb1552363c2e08c9b0b3a2ca257dc5611d964992441c3c32071214675792e8909b296c5328a470ac221346428978909b0ef475f890a8967) (ReplayFast.packedGroup 6 0x1a029f3cc4b153a44c460653e1a7c2333a9f2c85d00252d2e02f8474883f2d2c20f50d9a6e243640708d9ea7c7042c57d9154a7c33d142508f48a7bf404c8ea486f8cf619f404a886690c3017423b485388e22172413c0e101d2357a3eac86f10a6209c3ea883110c14f765e28451170d4f6e2c08bc4a7b3057c1ba509d8c9e1e4a828d09d269241442ac53d78dce303a9eac94511ca259a9e9c03d0076001a5a5c42116954ce607481dea5471c0c3744d1197ea30442e88c4c90bb21749518d1119f10a167da8faf0cda3d8a00bc1f1002e4ce2136c28504d94f468ab8d8ea79f29d413f893ea79b19940094b4b96962d62615c27f12892f5e2968b8884db2f8461585d104d90a165eb828504d94a8e951849d19e54d165ac8a0314ca216c494509d81b6427259cc52f08a222a2590cb2116aa42b459c51fb88ae18c28b5c4571e3b15ec35c8630883f107c5aa4b4196f62fa474b8b4082d33c740b450dd8a9212cc3044f1da6aa11a478e8cef00ae00649a280a3019203ec26d8782952700cc0c54a919526009c5484e4d8ada437421885bc995347ec09b8b2a85030a046544a4f9c9a293c85849eb93d6277c5088a1d02fa45aa9e5d35502d2475c09d81411651479e11891e723b914ce1e087fe84534d540a18228889b1134299423582d211a49a28235003147761c491dca7930cbc196863d08ca11b401b53c78ac632aa9e2ccc50d614f0e2ee8d82a62311a48f1422988d24c446fb82290b114f065618ad1155a3a5c55d50dd8ada437410f439784fa0e5a9dfc20d025605a29decb5f0a622ea29ddc467156d4ee62438648a76f09fc3478ee0a75f30dc61788b918752c465e193af177529265dd8b6311b22c4248ac91515922b142ec8a48a75f22e45e3539980262c5a4a4c949119629fa988d1d726aa4c440b44a35946e28cc51a802714413b2e1f28ecaa6eb03cc9ba45938da6164a994c51f265100160748004a71f1b149c753738a9213fa96fc43326e52d1e0098b469e2b0ea49cc4e1d86ca38726fbc56f1e2905e60448178822b045496f402b80d200aa3b2c0690ec905ee035817a992b0b3464a429188a237da016c02d05211e7e174879ea71b03bc9c64011835a0042387c08d0e1d009e36b8026a7531b0c58d538f8d964ea496d51ed81b247b2612c6cb0ae215bc551835094d7115c2298a6a951b2ac43044a2fa75e28624b0c961184a28bc615885b15190336066938e89f3156427c50f18d963c5419690f105fa2ada85bc2f3216d4ed62e0881ca7671a143a753b1978e29ec56688cb128d4ebe5e18bcb1286216c53b53ad8066135277ed3ad15993b0e2e091029b2b1a1461a4ce999d23652712c1cb03921c024f9cec31dfa06547124187830e16f24f2c9e513e5495e2f391cc97bf0c9c92b4a1594ea28545d9893f11962b0a139c2730b8a2f7a9d6c9151492216c56342298ae208a29d5c3271b114ea62ee93a89eaf3d5c30453a9a3861c029d3c177233106166c881850b792df62288b7ca74b216c5494e5d81ae39729c2c0c906354dee1fc937aa7030fdc93a537f82722ca29a8cd910b6d4cde1198225006d4c661f3836ea623187430f90f0a5fb078c0ba52f78a9e151c8b752eb86fe0fa40ac836ea59f147c91052cb8a9a151406e5233819203640f6522fa062401275fc6e507f23afa914ce9d2441488e5f39045176136566ca8bfaa42300d414b5209841219f28ffc55321c2041c21251eda3c64bac10f51cf8ada4c8a74ec0c51d39472e2b686cca35705cc0b18374a34b0fdc06e50f1828a43c28afc5f1038e16f23b3c4f70ece13ea883c1c501b9426e2b6909aa1f7073406e50f1827a00da0f5c1eb06fa43be1898424a1b7158c2e892648b631b9c1298383066a3d542d84335866a484284dcdff22690f8e1f1837d1acd425e0ab8036a1230fa406e4f55845e0b826adcaab0d992bde97e8af693d314c4454490b87aa48ba3f8c01316b6281453385d50fe227a459e47f194ce2d142cc83270772265c3f883bb12160d122eac5d5167a004c5ad8a67140a27a636a8d2d164921ee9448b148bab2d144f4801316b62ad45338a0510ee21ec89885d51662291c58a45d58bea0f5436a91311ab6102c99786f7039e07440eb82cd0a2a17042ea8db71eaa40a200dc1e9003540ee2688678948f0f5481d85c125d205dc10f4a0789564b9a4f4c01316b62d5c5028a67072e09f499786890d0a2d349858b5293bb09c40ba473993ba27a44ee8739148d27768af83c313ba281a3c3c787234540de91f829c9f9b4b9400c4f659b063f3444340138026199c7b24ffd8bd61bf27b2cffd1ec90c6618c90369a5712ac69550898ada3c4a843c4b10ac640f60be85aa9ecb3d945a2903d132e0edc4958d7d140a41b61f89274a07b0ed47b244b38bc212ca4bcc25b02e9113e37f86fd089e01ba009c0130b3625e47fec3b9168a265c1d983bb14ce24ac48581f511ae2d4c5a68b078c42468c3718b0692f3004c4bc859b156925e6009859b16ae004c2cc8ffd12f22cf27fec0130b363d9655a8ffd167a076c7b285fb20723a263728e889ffb16640094feb85fa00da7f3d0351f9b073472e83fa9ecb2ad459e8f6520713dce17f830b01b93d965338ab5078628127a9c0c71ff93cfe38181bf01a53cc61b1827a9e1f16640f64edd9dba3c3c27084df1b31)))) (q (q (ReplayFast.packedGroup 6 0x25860a18c9912c2281c1da814302560f841dc83bd14de29fc22188611e4628942bf85610abe2f4c4578bd094ff0f841de8a7f0e2e021427f8a919a1e13f253fc3b9076a25840a18a07077a29bc1f083fd14fe13dc57c84ab083e2c848328fc694ff25840a18a07077a19a409f834b07c214941bb84fd0956145c2ac9235018e09ec12b820502561bac366855d0afa2f1c3539398940f05b41f0896107720ed41de8143027e04e45038e7d10ce09ec88e93ef108e00d464c886094df1ce450ac9e322d62a0a503cfe110dd258632f941892374b4427f4847a2e20c6c08384fe87c30ee41de83b51a0a199432f83e1108e0d44365831d0d8a0cbc81b859b08e228244b08b01140e246a4b0c3fd0aa228242388af90e2e05c46b0839912c229fc50a8a91168125862a889611bfa29bc7dd48479a0a197c1f083bd0cca0ee41da81431d4e47b49a28b21108e3f1c20f8f08a3db0ee41da8d050cbe19940a18ea708e20ef42a883fd02da2be66808499092e036c064803526650f861de8d050cca197c1dc83b507fa0f8457c83510d920cb419793ef018e035c7a980a90316354a57cc3b91a0a199432f812b028647b457c89f6a3db3414332814308e20ee41da83bd0cbe0f842a883fd0272508c01a849723d9508e6828665028611c41dc83b5077a197c1f0855107fa04fc7b5868123db05b46804f6b90ce024c43743e18e720f844f284871ed60d44364832d065e1a049f780c701ae3d4c054818b11d93dae0a18ea69a0b0ee41da83fd077a50641a886cb0d8a0cbca1190371f1e341432c85d51692162441987bb16eb4b9c3d78da88f772dd497091ed0f752d267b58b48a84750641a8832f065a1b2436283b5077a19e47668669109b404c426542182b605d2766c659021639ac76693ef00a63f2688e827a9a0b15440228fc91a0a3f6c5798c4d199a290aa0cc1430b3d4f069e08a70a82f307c7c954099966502477f4f699ed23cbc1538da4a82b312c550924112e533ae06d8ceaa3df024c1fe88f50fd620e447e88f91f1e47ba9e0cabd141a24dc4658b86a7632f145df868f1799329e22b8a7499473f0c7e484a11a1130ae4698c4294eb2f146158a78927f29d45dc8bb323de24fa512ca25178f2f1c6518ca6a7332f0c5de8d7317954c5e22b8bc49bfb115c535845327ce49045b1491b87fa154420f8b011f923ef47b789f71f8e37f426f931712352c0639c83fd083e27dc7e390651f7a116c580536d8462042a42dca95188228e442d8966944b28945ce86f8a447189c76bc37b2015324631b8b7296db189c33c4a4b84e22172512d3b114390f861f08a2493c32db45ed8b9b1dae2fba1f0c3e107aa27845254bc7979632445e3501595fe0abc4934fc7967e2d0c5a389ff11722ab25bccb790c6d2be62c0857d0abe2be422d8b1c96f3235c22d8b7893ef2c3c5899399154a22e44fb4fc189a211025ddc8d3115e2eea77ec17d236d341e6838fc109423f1a753c9e315061ce44f28457115d30865e486851799307ea0b9419176d2e0e7c7941494db3aac31b863314da115c3068bba96e72a5461e8ae918823fb46194a499d5618dc6fe8a4896231754a0b88d328412a0e541901507920f3c4ef4a2f9c0e15fa4f5ca2f13d64ec477e8ea716212d765ae8eab14d92d7631988d70c1e30845249095170525864b08b5d16e636944578fbb11a613845c14a0994121ce25b9d36d16ba22bc5b94b81a4464f045c08c75168e31ac60f5421978a2e1c69e8bf2a82b2a5451c8c39064e5052a0fcd9125cd5076a0b941b91ae485c62153dd84e234027b5c4710aa23f6c7dd8f6b27ba505c9e7941988a2115c5bf541788a6115c5b3485b90b630e2a0aca952482259a55ccab91289504e7ed8d049d9b042c719cafb0cf136a61ed85e91d9a38cc0cc8da8899737dca0092e709961eea6f2c64d1bc9504606b80c52665503e363934f1239503620f8f9a95732f149208a789413278c4f2860d0c62236422b8a6b14120f0c55c540b9f1e01147cd5409893e3c02a03c63713c550164f188d713c94e1606d9384a7eb0cac55b837b27e9500e24d847b01b64822122cafb0489500601993eaa7ff035c062831aa6670c6c99953fd81ae4fba87cc7cb04f51a0624c90f90d014fee2a8885ca7f33aac46b8c42a7ef381c2be53f58d92402c55b53f3984e17245f953f19e46335401b50bba17630229f7c2970cf549765d2925d16cd4fb634486f4a7d7134497353a58b022e645e68ba521b629e2935c25d05cd439e60a8b8d18823b5c5e6500b898e19fa7dcc26b084936563418d949da73b4c2dc4b81976a374c6024b7b855e2e125aacfb918810f6e87383db20162d462e18bf8969325c46248a9f1486216c6264a6d96922d4463a8b54941729b45058b7b1266216c5c04965a74a259260cca2d151630644ad926b183d4e969d28a3696fb2df45da4b71975211445b853e788a6115c49753e5976611445bd4b5d88a6115c5ae5345a68a2d429d2cc3f274a30da27cc08f012a030406784f89f7f18dc4744fb9980e2a548988a388ca3194413d4de9a7ce29026f3c47127c934066f38d01093e128c7df4de79f7633fc2508fb89bab23b495a849f1aaa001c6f381971ba9379e6f3849f1bd14fa60198476a7ab4f544b7429b8536082a682cb57160a14c459e4d019a0212746824681a026) (q (ReplayFast.packedGroup 6 0x96e923864d02e90916912825a819702040a18663077a0ed41dc80cb226e44fc9728c250b32166c340865d0dd215c436482450cf2216c029884702e9216e91991112316087c93c4847a7fa056a340d2e510660ff43dd8f8f16e9032e0a183b904b620f406080cb248e3c3c4ee458580a6123427d457197ee0d42237c549211e11ec68042519b9e164435841458cba020209ec83d0b12088c117940e81a3447418d40818102167412883b9076a04f406883bd0baa08c40a28b53083e2d344958a670c2627e2128c0810b3a0ee41da813d01a20ef42ea82310216107c55a892b1c162d5a09ec0d1027a08c4040824d8b3a19a2100d15d12c211c209ec0810b3a03441dc83b507fa04f40a2940a82ab11bc9dd4145877a0ed40aa861b028a0d44196832f1d9905160aa91d500ba05540a280d101020ef41da83b9086211cc27784c3099205b430d824d0cf60804149827b27fe298c7fd8f56849b186c7358fc927dd05560688668828b03441238669269e11bc2338ab706a2161480d413d81a20ee41da83fd077a04f40aa80451f1e3ef4334863d1cee1b2430e829d06a23dbc53a90a308a205147e1912f170a2af45c488b91419051624f816d1a1104f606883b9076a0ef441e8145027a05548f78669165218f20aac0d126da19a2068c3b50772197c06886590ba903461dc85710cbe0ef41da824d041a08c411780d104a2055422184771e461a046f4415587720ed41de865f0ae20934106823101a2094411781550ca302ec27b4251983e18dc5c14155849a09c412683b9076a0ef4040865f0ae247bc106823101a212ac32883fd1f1e216c28b910f069e211c791854b1546094413582e702aa2ac2328cde916aa194465391b490b7404c9ee46519f1e18dc61c8c3d1c7e3102126c3b90102197c1da85711f1e0ef41fe865901a209342218651114a0d44365832f25ce216a452c47108860ed44308f2310b737a44698b548ca311c497684311a52218423b8351003e014c365831d0e72462c80986031a0e16e46888de916aa2294a0a424d8cb2197c06883b9076a15c47c783bd049a19441a886cb063a0cbc97389ea8ca3093432f80d107720ed42b88f8f07fa05b432c865f077a0ed4328813f06ee13f4a0b46518cb213dc6808c1f0ca245c48a18f6927a9093632c865f01a20ee41da8571077a09341a8831d140d09360b680950cb2197c06883b9076a15c47c783bd07fa09341a8831d12ca4cec0308ab710b613144f5cde916aa239455c4965a0263402126c0950956034432c83b90cbe0ed42b883bd02560d2c09c813f026e216c4b28f23006e0934105914304f525966f48b55236a29d47038dba90b72c445c1483d907a0d4212dcc250b110946128825b01ba05560aa92fc8ae315c413883b9076a0ff4040865f0cb217540688571045e0ef48d190131f1e18841a788471dae11dc9ee837723461324310867b204a035c0c786071ba9211e2ea8f8f20260ff423893dd25de145c2aa90b3020205d48c9815b024618040198eac8e7343143044571876a0ef4310857106a21b143c386258c421f2c33d45718cb203441dc83b50c4220bc1de85711dae218409c813f006e1894126884702da09ea2b8c3b9076a197c32c80d11f1e0ff42388f93076a0ee432f8659183e1752068c59901030ee41da83bd01020834118857101a2197c2cd873914da0ff44b28fc71f36365451a93af15c903461de8081046215c41da83b9041a1754068885b0c6e3aac98b40d1810208c41da82230772034473e822f069e083400c84431f1e18dc6208c1d17da3d64855493f952a09fc4b34681a42e2e0a2b8c0d101020d24117823104460d3c1de83b5077215c449f868122ba258623b86c11dad1a0610686811f8e258445dc8bb06ee156a4b0c8d714c228045968b4f12162cda340c20d0e721a041fe93dd26920ddc48d88bb020a04040c78dd48e731ce44f18a8308ae501a49fc08101a215c4118859b0cd1061626491d3030a460491447d58b363e3a2b8c65f0c4219e4264859f0bd2404c1dc83b50462175473e822f04460d3c1fe801909de3e3c265c3db04e2341a068c081045e08c4111834f041a0ee41da83fd077a15446c080d1053a132ca02857108e22d744b28fc7183224fc29a8a0b08a23eea2b8c3b9076a0ef4040823101a20d3c111822f06923604265857108ea445437586688ae336042c491e3003215bc2b88191019e19343ea849b04e23752265c3bd076a0a741dc83fd0cbe17547c78b491bca247400c87bb08ea4b943d784cb1b5103461de8081046215441178223069e08341dc83b507fa03441f0896114121a049ee8fc716f227da340d4030c4e1a024b0d40f0b110f8623a92e515f62db2068c231045e088c1a7865f105e167c00c92e515f6468a040c3e11cfa25841a886c9279202044b0835107c239f487886c50d960ed41de903707720ff453789eb0e2e09dc13282e7144a014c0b880d11aa5289627f84fd2692040464349eb92c20d4418e83e11cfa43c40408a2507720ed41fe83bd14de1b2c197832d281a2be4221941103163b4c4f5916b016240a45e84af9a8220ff4537815b15f205d453fd233222528961da83b9077a197c32c85d5140f216c7c7916b157102064b08351065a1b241f08e7d077a0ed49fa808127de19ec88e90f881031c5c02980811235) (ReplayFast.packedGroup 6 0x22dc47888951e5623a20bfc38902fe216449093d108e2292c5ba808304e20d4436586c9065a0cbc90d8ab9006d2dd61c48b751242199c9e8855110b205fc6f34a4b8712248442c801302fe11c43338b750aa24f445258389077a248436e8b750cce0d44068832d065e020c665886e925f45ac70586a7125e394449e492196ea05fc2cf40d1877a0ee41a886c50d920cb46b0885f01a209ea266c3bd124213341a84b758712167442c817f077a281e33484cd140d21660bf86650c364db48ee8b750b3d05fe1c483bd0b3637a40bf856d280249648f1913f25ca2a8c42c866882ff0e246f483bd124205fa6fecb7f152a3074603896701363bf20bfc3bd06a2088c1178dfd199605fc23ac6c70c4e11d42c44dfd8d861b042c492e51c6537a69b6934702aa47726f2c8ad038a1c0a418c8f510721fac44a883111a1376695c8a3e90bf03140648ffc88f308bc42f8479005e27aa682cd050025373e4a2809b16cd35566aa930f000d36ee9fb8ba5178a2d9c7528bbe9b53279c51c89071456496c5204da594362f144a288cb14f1358641f86fe9aa74eb48c54d21957a2b4c5298add210e2bc2688c3c3121d343e6248b8917ea30448438a9e9a1300dc9a986fe9a0f178c1fd4c2b915e30aa682d3c1118e23643078c429a03418437f4cff87f61bfa677c1bf0e01332e14b902f01ae036c9bc8704994f44341ff81c70e05328e33d867d0c4e134a650c18f038a071c3804c25811a3c2a60cd1650df92f4e677805506ee028c27b80c919952e0e02e86cd200a28d41258961041615dc06880b9020e407a5bcc23106f247649b6805d076a050c09c8e8312824f8a3acd1150eb12dd63628679271e4bec37e4b6da5f61c0a5aecafb23a92d5601b8aa304962d5214dcdfb053527760a191d9044637dc7aa832907722474551815720b21e042a68c5713b92d56357827a96930c5c9b44b41814603e49b44b37a4c2152437293811d7e4d848ae84f701ba35ec0f3923109b52c8659086c30b6e4b9c2ef8157165b0dbc0ba860722152c861948371066a0334a0f4b11819a364448a4b018bde04a4690836e95f3055c19a91f724012b1e5318a3502ae0cd4900836f0d8247c433d4ab99b223f02537c85f08f22cbc5b64a6b8c6618dc35d860d205a29ac80a49f986520dd486189f894db1ac48b8820109fd298e0178a6188ee489251ac8671dae00da508c16b0c1125063e5902f223625041b749df908e219c4ef86c32646134426780370496082c149891506de05740ac8cc504f5245666d919d0b71211e423934e8d6b21bc0498867207600da104d1d90dca1bfc9229381076a0ca41dc8f55028604e443789150f964bcc10480350d6a15da505c10104f51336246822307721332440c5490a8a220433d86c10dfe44ec37e4881a43a40bc06b9266899b1e045058a15089e28443608b6d0cf6133490e80d7110240bc3814a158a92167a508c44f0d3a3fda505c2eb0b3d1ad692286b5099e179c6628a09a4260372503c3b5077221640108031006a0cb4314886f06a219e43e5816b02da09ec8b886af0b3e224427f82eb25a6182242cc3b510b20d4409f816d027221bc3e58dfb052d216636286c910b127e61948371077247641da90b912c127de9ff9143217202cc10549f38dca0fdc127837093d7088c6c893eb1545277e6d3824b1942082a4b2c867122a1b3401a900e92c30dd44a0c15d04f5245643380371af619e22b8cc2500321b348188570914b35349914897a4b2472c8f1903117ed21e6372891d00322fdc0ab905906e60fe40c748758c1a1912439c6891c15216e48a8ac6909b2f1c705890d12823fb44a348478d8e486a312c6e30c42360c44386250bc6194c1fd901305c6458a3ddca11207a277a3c3c56d091a1b8c31091cb065e21349734715915a4634977923082a71774439887502a63762340cc3916fe30cc6209185180d17565a9868f169912361c4808088df2f144a28a791436232c565430581360ab2102c0db04ad06169c38b86828b18843c340cb8f763f2a040c0810cc602040c280cb077a051438b8083010a0814128c54909fe12349104205819611c4040866707720ed434085d507fa505a0a2c081030a08142a486b1019602040c28667028a1ba41dc83b507fa17541de8681040a11bc1288f770886152438a826b060a0c5c1a88ca324421b2c19793b10e72462c14485b91c0e15ea38ac3bd076a132c68082510faa08bc1a4820084a30d2c3bd4205828a0ee41da83bd0102032c33386810baa0ff419e847104a2081460f8b831b4a33fc8a4871b0e4e1c544238f871856292446c87b0908f09ac12f91431e5e3d3c7b48896840b0ed41dc83fd077a020406581850cce1a042ea814508e2132c68086070c02151c3578205069e05d48c989f2840b09ec7f0867b0cfa1b243138205012a0d442698139027e21e20c2c0810cce06123eac3510d920cb41978ed7269e19e401b84c301064ff4662827b1fc219ea340ca150ba9132e23d8b6d280506162cf80cb8102199c2cc80cb02860ee41da8185099609c41a844cb87fa43c47c78de4830b0ee41da80810286198c2ea80cb048a11ac6fb83fd077a05147bb86e904b6309487883510d9a088c551862b0faa061434084cb02c6314c0948e7b18ad132e0ba91930996396c6a944cb8bd2132a340c4ef0f01))) (q (ReplayFast.packedGroup 6 0x204133854709960ef47aa832907720574125824f16220a0c1b9919325aa369c36688b70aba15fa141c1130cd202ac3619323095611ec14190df0a4a132c148415d87120554040826707c2151c26586b50cd20d7c1de8f5501560ee44fc86c32646486c255847b0f0a0dbc8c9815d02b216e413d851f19891e1648a82e305be0a0c358852505211ad61af81390712055404082671eaa1e1411186b48f0b0d7c09c838902aa020413383e10a8e3d541dc832913be19a22eac15d06dd0d7e1c4815501020ef413383e10a8e132c7aa80ab07724764106822306be1754887825d0d021c542de85b725ce464c57c836f01b605841388b208e2b36440668a508d0311eca0d82828bab02048ec82231eaa0ca41dc884713d6364482c81570baa1b048ed920306691756040884723b23d544f5815704ba02041b787c50cf5151e7aa83290462477409c894910b245da1f0c267071205540408329028604f48ee80ca873f2e645df848716290a0e5bf896717da30cc49f8b450136121c6c24273865247641118231045e15c2133c38902aa0204141866704ce0f842a3859d0772199423883bd0dc204ac194815f06e60f042ea868117021e1463a82731dce0e7a340c9e1208a2ee45e38b17159a24bc5e545d59f4a0b862c08bc6850705542a382830462099c170428384ce05542ea828318561a022eac66307120554040854704ce0ef441883e102561754221863d1eaa4dfa2eac04527ee20f49ed454782860f82141c6810a8e39c41418453170a2e1c6e28b6a850739c42ea82828a8f2e345ad88d9188d0f861c4815501020ca41de91d91b020f84370825d06ea464c8d58a3e87c3099c1c481550102476411883e105c3083417084cb983e2b521f0c38902aa020413391d9077a20c4118822f0446083400c844305c3506c340426784ce0d3c1c4815501020b841c481550102099c1de83e10dc227e40bf81391ed50f861c4815501020ef41f08267099604e42a3894110dd151e0b68081006a0ee42a3813910ce2d5433c92d31422167a265c38902aa02041de8b790cd1099e1dc81550712020419491d9045e099c2a384cb0d8e1b044338157066a482c82c454791fa20e442588c51a462342265c5470712055404091d9065219e42658d7b0d3a1e02265c38902aa020433c83290d86132c019905909a603640c744cb8712055404083bd23b2088c2a383b916f20f84194822f04ce0974537820d1b0209c42cf84cb25fa2cb2265d0e70322132c0b1886f04fa37545a28a6b1569151e1f0838902aa02041de8b7907720ca48ec822f04ce08341af42678dc209741ba83710f8a072420080db10de099c33e435f99220d7c46b8b7287c305540a1813c85072d6c5928e41166105fe125824f27dd04f61c48081077a2de48ec8223045e0f8409e415582aa0e240bf816d27a21994009814308e2167433393fa82ff0ef40aa81430b3e1c540aa931f02fe050c1c483b90cc60a0c19489f314aa20c43e44283802604ac4b285dd1422151c6f2828292cb307c6908a2f1b491c560aa81430e2a167a4a4cfd90c7a024459448598d861b0431e93231d062bea38ac17f02aa050c09587151b76343a0bfc3bd02fd20ce60c86fe82ff05fc33280130712199c2ce855127a205540a1847102da21720bfc15502fe20cc3728b79065204e40a1813f071221644338da71267092c9ec492197da41145db47158bba1c542dc86c30fa505fe0aa8143027204fc0bf883306521b9442c89649067055409f8143027205fc1c48a06852322bc2738b8482ff4db47418b5c82ab0e241de817f02aa0ca4372912b1eaa47648ee80ab0522032c41993d104e2097437f801322ba0cd48d583f903163752419c20d0dca004c24a915d10650a460bf815506521b947aa838923b2088c148820d077a47748958013092a457449086670b3a09c49fd4921802620ce60f89208f931b9475f9361198a03742a7936a852347741c483bd0b3620c42b8415582fe0ee41de81551066032c5ba86670b3a1b749e8801308e215446808291041a09ac1388a49157625249f28b7d16e214d43e48ced279e0bcc228893292932b0c2bd855f17d225245104ac3976a2ea49de8c5485232dd40bf8389077a055441980cb0b3a004c33383b906a21b2c19792e709560a44561878508ae4f9c2298b631e6a2d82561d16b17750a4655d829116fa31ac5b84abb95862b7c84a8aba85230a445b4902916bd0a46665857b0522157c5ee4ccb9a862ea244acae918722a5444a8a3896eb05fc0aa883301962dd42cf493f927e30e25bac38902fe055441980cb0026307c23883bd0bba497c9c78351041a088c117910f1b2216dc23d8921a83a30e454a896717da30cc13f84871ee1096e1dc825b077a0d44362832d065e3584a08827b02b61bf40ba85e51ea6295a065c56d0196478a419c23123ba1b2c36286c9065e18f497392e10df905560bf83b9077a055441989210b3a292a55cc083156d292e7f38d8e924334846d293c11b52248422d88af1532463c605492198722a5444ac8cb12cd20ce0aa8389077a199411891dd0d8a1b246bc863d106637642cf483d977e184c92e415582fe0ee41c483bd0b363484418859902aa34146fe4155846247740aa883c82ff05fc44a838923b209741118f550dca0cd435a4895877a05fc372844e90b3) (q (ReplayFast.packedGroup 6 0x23d446888f922fa05f413f82f31d7506ee0e4916f1562079c100860882bb094c3738831195204dc2bb84390ca5054e310915b197a10e42bb413f810212341de83b90cb21b8c2cc87d3160e04fc48c89f514a62b749d58af0827f2c1c44a8da5027e054c472801282a749548c78c0c827f099c5404139a616360c443828b1a0d034632c8081876a020205dc535224d02060ae80d102a60e2c09f83bd0dc20ca489586670cca020405d81bb1eaa04e40af83750496097473e835f1e4600da05dc15307161b843338329077a199404091d9044608bc73e857122ba02ec105413f81a2054c33280810772123433386dd1b1e05745258f231036179c11883bd0452224409f8cff018e3ffc54b423182a61994111822f1b2218ac20c422982a60e2c246815d01020ee43338a4b10363c8c1a88ab904b50806300915d040235ec27b4201a02218043be40d1810203441de922302a61b84194838b0cca06ec7aa8201244a082c8ec813902be3df451a420b84ba0cd455141bb8b36054a0aec59d02a503461de8153091a199c040838b0b3a39f40ae86c906960d249fa867901061324068415d891a054c1c5859d0b361b7433386650102057411782dc82bb08040ae88bb10bd0576051891a82ab2ac427d4153876a09441a78251025608a40dd823102a612341de832906f20204141824502aa04e409f815d27e2092c4fc86c104160cb414d4245877a020409f82448507198c1184251837602041188153091a0ef41bc91d90cc608bc2cf824596922d041284229845206ec040823102a612341de83290cc604fc50a8a6c845306ec040823102a612341bc83bd23b2198c111822f04ba2b1a0ddc283069e06ec0a9848d06f2020412284430b32054c2468081045208c41bc89dd185623a2141c153091a0de40a191d88377050c0408153091a0ca41bc91d9044608bca0781bb09924b7433c825d232649ea0ddc153091a0de48ec8223045e503c04082450886083411483bd065206ec7df8a34837741640ab818f037625e45804273a2f22d6a118c15305060ee4139820d04620a42139c66902a612341398283008a0ef4194837901020ee415d8f23027204fc19780370fd6212c70588f8865f092c30f89f7041609ec196d0610ba90aee0a9848d057609cc0958283077a0ee409c832d0d8218f42218a2f10b621345e442bb810208a43344291a7f22dca141c66902a609cc0a18081091a0ca41bc83bd077208c49b6861b268e110c2328b830d860aec09593a484e7054c141848c82a70ef40a94209a48a4b2c9e2415384e60e2414883290dca02040a9814304123c8c4f6834f065e04e409f847914c6331401b824b12c108261c4815305221b9413980810412050c194912b065e04e409f834f07c111e6372937a87c31b941948a6306bf45741af8037017735ec05d876686bf00d41258bd304150cbe331815284130ca44f986e50dfe0fe41af820884e70e2414883290dca02040a991d90cc6088c117832f04e50d7e92292cb0f010cbe4288f23112e18ac5318da684e70a441c491d9045e088c0a986630dca0204650832f04e6167c1948b37010109ce33186e506520ee400984950b3209cc04788c511e219349af42918522167c0408153071208a40a1824506be214492c90f106a2088c88788970f0215142779257239a4b2c66286fb24d50d7e04082290712054c0a1835f048a110c1dc8c2b11290d7e04087d504460cbe4408780852302040a983890a92166433182910bba4e3c9188a1106a2079c11790f704a10a469308549052228442f185e127890a462cc854907721334148908f26e61c5c197803300461a7c39c432fa022136c6db80db1e7d0a4633185990a920a44019843109f61c5c6298738852311dc609822f2022319c1a84153877a054c1c486e5065e0a44095814306be231482288b686bf04e40408f231eaa0ca44998036865f0a440a181530dca04e4196866882bb4fdc0ae432d9eaa0ca41dc8231065a186c59488f50fd623c44258ea111f10cb63ac863c8523054c141c32923ba19a2133cc89002505765cc8ba5251a2eba0aac13d14f1054e3348081046208a40aa812b027e04e40ae815304ce39f4594863d088616045df8bc9178a29d47374267827204fc2ee925f02d62ca4304863d09de4c8c3ed8b650b75054e0a9859e82bb020411483b90462055409f813902ba18f49128b2882bb04ac221815d145e11ba0aec443025605745699045159505768ea92bb095609f482b8caf0afe41ac3dd4155810247748f386c5065a0cbc232846d1a1102061da8080827b4114540408187120554040815d0dc219941338329027a0a0c1488223045e167466a8d91114a369a148c26707120554040815d0dc20ca409e8283077227e4125824f1eaa057c588837285070204370832907724764111822f04ba1c541ba86cd23264b5209ec38902aa0574133813d069e02043708329077a0ee44fc824f02fe1b1c48a815f06e504f6133838902aa0204194815d0dc212541de86650772476409e820d044608bc6c0847904ba09c438a837506e21b348c983c10f8a182c98185b90b82444431982830dee1b4c3688be6850737545a3415d82aa099c1c48081077a0ee47aa80ab07c2151c265835f02721ad40ae820d0446443c34092e704ba1c520aec6b506be04ac1f0838902aa) (ReplayFast.packedGroup 6 0x339c8ed817e94070f6c43c8fb2932b23e4480492982922d5a40cc1d71031052648f93cd16b205242ce90ad167505263328b43279a2d640a48a03079e2acc1dc899514b235f44944a59a79a2d640a48a03079e2a9a0a4c3c114b2299419886e1070e16741b98b3b123e4f345ac85c90da605242cd8b130abe165252cd3cd16b20f2455983b9132a166c52c4aa787762aca52cccc11625262690c8b4c923f2624592891f0cca2c7248fcb73163e18b40098b271d462de452c891f16fa2a9c5914b7d87924fb2553c6671649247e5538b73163e235c10b83bb123d2de659286670c5a004c59383b3154e2dcc58f8b230d12382c1db891e931302044c44b75870a359a5b9c65f16492dc65ad8ab50792299a5b4d1f912fd2d960868c8296c74f4c03c4b6186720ec25afd3d300ed2d762cf92bf0bd12d563208513250d2d06035808d0a161cca59bc2c91c252cb667b8b2999f6168c64f4abb957633a45f74b2183f6020411c4b11842e2c4258dc20d214d2c4604089768f9b015c3e6414f89ca3fe40a74b01818e03141fd4af989423e5256ac50309be435a1d5c3ab24092b1e3cb8132802b1cf43c5858f0a2200546324ac3808201e48cd80e91ddd2aee67490ba957306fc0e08c5c954740748494a9b803e4fa2549c0c722cd2a4616f903494df366c62f849f1b3129b664f8ec909423b1a535c06500d633d2528c5150a263eaa525d1570df9292665982671abd28d601f907a945f0fc41df4a258062007c11c4a159e8a14447a542278c3e089c31e4259a1960962115c22b058528462438996940f147c30449f9a2ae11ec24b84390b6d27de5a6896d188a2e141798fd2884701145fc8c47189609cc21186130c8527ce22189eb841a042a4f0c68f0de5277e0bf931927dd27762968e5292d311a473b91e3069205044b449bd82fe17ba4bcc469279639dc1198019017a347a4b4c4c50ca1259630d8c9692c3110c82749498a3a19e24a0c23925ae26f2499c4cf2411246e48d89ce917715ec45d8bc70de911b6232846d155524be3448c3a923704d45dc4915826a2f1247ec135177d23e609a894491a32a442a848bb8da21b4c5ca48a582fa270244bc17d249d211e33d817f243a09ea2edc443108d092e2ed84c10fb507fe199824b03fe48fc8d84895842e4caa448c5351a610dde02b8376910f08343194881a026377c27e4879a82630a45eb8b5690bf415427e427384e6311a42dc6e5272a113a41ec8d30c6e22bc4c9821712d118be423883d108e235c317893708a624aa423c847115e25b2317c2170c5e2674463899690b3302c5c2939b17e121369f98c4a908f4abc45789d0907b2d342298b849063016c11c482f89864822050c56d014220bc69d8df11a3d20be2b680a105fa0cc465442558dce2aac607837304aa425a185c54b013e0c2c9b5481b87f24b2a030c08300c11fc600e8a628fab2ac406e8f73013e4daa3e4c15925f902862b68f231be2347c7f540618142050423580608f8b3aac4c94259880209623ddc093224101fe869807e8f0f014c23b4785898e00da3c0c0f301d633e23bec3ef07da2c0c54d86c11a8d1ce605084768e5b152464e47158a92132427d82bf0d6102b60568c970d8e1b0464786fe8e0b15b49a046b58782006a299c5330d4d1a7e75f86e50dfa49d42f091a48d031b9412981448ca7465c6c9464d8b423fc209cd2a90271175610b894c8aab1834344864487c304042aa435786ae0f822d8c6c7265115c6313900a8a8f1b4c696411580ce0452266c0812269123630d908c80570124015447981e22ffa237c1af1cad106612e8fd087c30b5469b438b871a36b21c4ca931a890de66b286fc86c349642b68b2a86bf2bec9a8435181ce1cb21a7d2931da90d2668f91e2865f43b433c432d8cf243b4382432981b64132183d00526dd0be612f80b285bb0df413d836102e90aee0f48d6285370c1c148c5e30e050a0e2f181e30c11099e85f914884b70b2c20482f884a3071c06e4245977a2e5c2438b12825f07c4097423189564752117cbf9150208a64858a2284471c5c512420b87f24692100c51b0e05079e0ff917e837748fc42a419387da221a0b4c27d02bb12ac8aa415382a6288c36b8a3c82a71b6436d8bf082874c440b4413f929e026c5b54137983a076c57440d18b861692066ce17243902061da808081972ebc22d8b768103020432f808107720e2406680cb026e054c2cf80810ada49642d840cb877a0ee4065813f01a22254237916b0fe1032e0a9814323c6110c1dc8389077a4964068815d019643c41a8820d0c6e22520aec1530f0e02020a9c38901020ee40a980cd891a0ca437382531b7a4f5c0ac80cd080216c406d8b1a82a7054c09b859e82a7054c7aa8329077a04dc1c480810286476432e822310f220bc73e883082a704dc1dc8f65010104fe5838080826f0e2404083b9027e0ca4373825306e204dc7aa833514aa27e406682231b2232a209bc3b9010204fc37383290712094c1b88f55066a054c4fc80cd154604dc21d865282a702040a9865d02b9054e040813f04a60e241948dbd0dce0dc41dc8599066a054c3db89f31eaa19641de891915d2212c5298add15e206ec92d8abc82bb04fc1c483bd01021b9c19482531b7a0dc41dc8599066a054c89587b713e63d540c9865902ba06ec06087eb1072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ec1db83bb0f7618f4232866509ba18b402889650bba0ff4097cf8f008a3ccc7c48dab025e3d42028c30b00a20a464fe937880a30edc8b981c100a24b7c51f4051a47e014451f424b83920c2c32c822d01a60b0c0d28fe104f6042433286e904960b0c3dd829101ba0a2c38185dd0c0236ba125c749199205b451f41a5839208b406982c3021218f432c8f77076e475c150838306160694132817102ca05b41b78cc9147d06961c185f50102137413d8a6b0496318c73f935b02d6401433c81a514920dac27782db010e099c67e8ce51c9233e216dcd8b04b6365a125c38304f61f2473f41c9845a475c64c4109845a18f406983b70f7611948eb8c7d0cca196406d810905860aec20c82db0392167c1db80d901b60eec1fd82c3053e00c43dd8ab1049612fc951875885b7036406d859f1562092c25f83831c1a182215dc4c323a909fe1db8997162a33045334109845a18f427a84f301a60af48eb848d01b219647bb83b70776110c33286630b3e092c084415598ee2762084c0d9031e17d4332850101b608b432c84dd0542148c2f08603080204241c18e031f1e22ec2114109821209940b2836f28150426084815504fe3e6c15d841e84ff06ac0d88ea882ab339466f8cf1198e327c3508cb2821304246728cf104b632ca084cefb0212022c0aa8fa91f6a3ca451a8f8082ab454c5358247094239247bf41099ece3d8c7b084a1083d034e11691d70cca0bfc0698109019e03640aa41c98672387a084c659045a18f4232849b057e097c13a82770cca196426e82a1021200620aac59f057e0552069c25f04ea199415a867b045a18f415a83b70cb213bc04a82ff061211948eb8c7d03921b14733803701a61ba40ab836f1d824674304859e81a7025417f830901a61c0c16d851f0bce3dca069c6c30df6034c06c81c52711072611682b5076e025418486630cb2072437f86fd0a3e07347b941c98c7a13cc04a846518fa09fc84f83fd03923a2a13fc63d09e6025463e827f08da502a13fc0950c7a1b3473383711b22344c96f80451f1e38d476781991b5504260848cfd04ce368a084d27304ce366c3208d7481771bc42fe401982122a641db896d00322efc04089d111fa378461980bb15da042454c827f24c628f4331906d188a0114705427f92da00645df808113a223f46f08c331ab227cc639401981762bb44b6801905e63114501808113a23e0c7714019810227444b680bb15da00646198f831b85006613f8b850102274447884691cee0bd410682331f22006217ac27f27962e1213fc08112da02ec57684dd129a3e0c619866313ed05e625587b8821302ec5768179147a0f0c08490391845042605d8aed02f228f40848c470102274484c817702fa302c2ee821f19822efa0bcc0bb04fe05e46118109188e2bb4176d0390782453c661427f8102274413f8c331f06429a13fc6630212311c4b680bb15da311490a83c1078649d451e4109821226f20bcc1790b322efa0bcc08113a233041db8a98821302ec5278aec81770eec50380bb02f22e141d98a99021228f404082f51866282461182ed188e09fc605817d217a2fc217ac663017509fe13f80ad18850bb64858a47181505e605d8a031412308c0bc852d169905e60bc8453169905e6454896c817702ec04081790c5e30ca0bcc96d1412308c62280bb170a14c462780bb14122d340848a3d0102274418f8c23140e05e410683450256478c42c41799412308c4b68c4501762e14298808113a2026c475810b188613b47e986a7088a115417682f50d0e38e41d9866d153246fc5bd820f02f102ee5048a071846042451e8969186602044e8831f1f0631142ed83450256478c5f88c0b01762d324b4ca071412308c47883b315322fc44b4928d181528262cc8a0797e202044e88bbf11fa411213fc9d1063e15b43078f831bad042604083bb13a204246198f830766429c54c415d84fa05742d5410982fe0ecc54c8c430102274450383bb12da09fc084837d1ecd281e3848045140e0eec4b64a0787662a6485382171407198c619410987662a6413e83b913a204241e0914c82130dfc1d98c6307760dbc8a1810893bf19c435d8342937b02044e849338da61a1472048ad8c7611c220ac13514350fa62d992d287c3146c87d41298d8e1b2409443038b0611da17cc08b22d10aee57c8f96848f3ed467e84a11f59089613b8cfd0c82097c66741eb8b4217a20bfc3bb0cca186c9a3805706fa0ecc331870902fe07ac9758225066646bc1498247066646bc1498e77057617a48ea882f0bda280a15dc2931265091e0ce8a0883d70df430d83b313be4fbc1f3911d0213058c212405781020ecc2ce83bb00ae4d1c41c9309214e204202bc3bb03d60f9c1d9920903d207ac1f483e707d60df415d82f906ca0db41b48157048e18240b2851f0be616bc13d80dd10d6015c084424785f207ac1b683e9057607a41be83651af6055c1b483b3232602041dd859d07ce4bdc28b8ab10b220f84269827b048e472c2408a3e85f307ac1f482bb03d20df41dd83e707d602041d982f90a2e2ac464380850a9e05d42cc934d115a435426985b90d8e26f217cc6090a3e17cc06e84c9010a042498f8174857710540f5c37d076607ac1dd81e905760c0c17c8a5902b206749048c87140d0be6049809505f219fa52cc37d0766) (ReplayFast.packedGroup 6 0xff617280f501ee333c77490cd022e3d2400080111e8a0d547a1850505ca037c38c87210e461de43d483fd0a8203dc77480f91e7a045c7a482e501be24a47a6841f1e8e198c694441f859a01ac8d681d511a90ff607c8f3d022e0ff47a4435581f23cf407a8ccf022e3d247a282e501be010403c87230e3a1ea41aa83fd8d4a3d321aac1171e9203dc77480f91e7a141403582e501be4b642a08f470bea09847598089034e053e03d8f4c80230004064909d22ad0006064800100223d1424c93a9202d004606280c70192045c7a48f4b0bee3ba44e98d7501fa333c01d81031e7a0b9400885311e9a0b349508f4909ca3d0c79e82a105520a9478d8f3900be0d52008c0c5018e032408b8f490bee3ba44e98d75010e03f4667806502063cf428382e500220a8415482a51e363ce48de8f4d0cd60b343528c951156173489c87a68023031406380c9022e3d242fb8ee913a635d407e8ccf05ca492a001c4190f3500067a580011e8a000c6ba81171e92141c17280df1e9a0ff479e80ff199e00447a384e10a7607243d240119e9a0ff479e80ff199e040c774806b05ca045c7a48011029e107c442414f87fa3cf40818ee9035a03fc66781171e92141c17280df01921a2c346814f1e8607243d287ad0a76175c26e84018b4249e20e4c2e5083100467748087022e3d2417280110e3207221fec08700d6045c7a482e5059a1a949ba84790f4a3ba438e80fd0391000e0018f4a86ab18ec590400381f23cf408b8f4905ca002c07b8ee901ea333c08b8f4905ca037c1fe8002800300042008f4b00020d5466780ff06e1107e3d284198e3a3b6a1aac1171e92141c17280df0192106439187a906a910661728eda880335d41fec0f906e33cf41b5c2cd1e99000608b8f491e960b940008d7501ea03e407b8f3d0016333c77481171e920b9406f800380ca1e943d0871d0022000c03c435185ca045c0058f488003045c7a48f4b0a0e0b9406f80c9010e000473c8067036e1ed41b54001822e3d2417280df0192031c06080011dd203f48848ccf1e7a00ec03c87230f52002e9ba8f4c8003021c08b8f491e96141c17280c706e21e5c00880650002002c66780ff1e7a404c7a384e106a212e415082a9054a19ac78d91bd1e710dc617281171e92037c064836b8f420d5629d84e506a90d36702824b1e8d0b961a680c91e9a0b941aad1411e850b961aa8f4b022e3d2428480df0946333c07f80f501fa3cf46ba8ee90d4a139417285f70a7d0d5608b8f490a120d3406f915120263d0c7a384a3011a137c667817101fe03d40b28ee91e7a35d473c82e5059a019c0d4907e869b045c14593e086171cc417fc1a905eb059473c42e58f6209c478d428b81ea35d407e8ee904ff05b40844117822e3d32125c1971d6604641a64247832e3aca10ec01503c7057c73c411783c63d2c0808ccf01f635d40828ee9032e3acc08b914883c7041c79e82cd0202333c07d8d750076021c0828ee901be14540d690c683933b6c66741178e361c9c38c81171e86041c79e82cd0202333c03280fb1aea00ec04381051dd2037c0e4938d0f6a3d040d48e79023e078c27192c51e8d078e04e82a524563ce20e4c0c5018e0304289850f1e8a3d1c7cc85b31562407208bd14b1e8a144c0838f3d059a040466780fb1aea00ec04380df218e041477481ad0356069c0d48f4b1e823acc73c860123ea3a741f891928213066c70240d380664b948f184d2813f0eec1db80510c361b0404f822d2796196433280190cc6020437e85c104fe034c0848bc50d062f22084d28f0349034e028861d0cb21b0404f86fd22b20edc30d861f10aa08b49e586650102006431c860b054218b413f80d31f9e3cdc7bc804d03e608743a990770c86191c36c8c6f0485034e0698018813f0edc11686650cb2014431c861d0c361b04364866309ba0a843168045225e108c738809f0de9034e24381a4813f0f047c78c0f06a60e0c6318fa51ece3cb47d681f3009a10a410e87530eb641dc3c4905f08c23d34132881680a308b431e805109ea027c06991d7091a042432c8f770f7619943318081022e167c0b881730c06078c13d80dd05ca1c0c022824704fd0696540812f973233044db4117845a18f4332865923ae020408b80750032110c13f81a5090e129a08bc22d0c7a034c33286590032014427a84f3057a475c7bb8c7d010204bc9ad8c5b022e05bc221827f1c4629b404481a5090e3dfc7b08fa91e4e3a3c1638fb120fa33d2097c22d0c7a199432c805109ea13cc8eb83b7088604bc2cf86090b82072400c808104fe410c0d241c98aba16f470141a585162e62097c59f232618248b985df06aa48c48e081750d9a0e0c3744051845a18f432c80d31eee0edc1dd846523ae1994331808109ba18b416181c9034a014413c816f02e60bd44b2824b05fe13bc30085b70d8604ba17fc4fb13ae182217ac05101021994116863d04f205cc0b786591eee0edc8eb84dd05ea45cc12542f580a208b431e86590cca07240b9844323ae18242928e030af62c541cf84a485174a0c4db424b8542006495a88ed04ce0e7c0038135142226da028c659045a034c16181a50392042431e83b707761eec332866309ba18b41258051025e0a2c3ea81e30c120b6e2778678825f3f8409786fd07f904be380812e80a3196411682c31fc2)) (q (ReplayFast.packedGroup 6 0x3fcc7a44005813a00042cf8005023603d43308ffe81eb03d408d8005013a00042cf84430256195c330855905763d346c782e0823702742cf811d00ba218437591150696051a002c0f509ba02740b58ee902be39e40d4816d199e03a42cf811b1e8a3d249f08505000a163c7a5814910c2004c21a843126b23d1c2d08c971e421e5c3d0853d1e9a343421041499e8a03a42cf8661029218ec78d93070e321c743c581b31e8e47ac13082471ae906ce5a092f1024b1a2c7a640f582da02742cf811b088604ac23880f51e924f84330858115ed03d633085508077333c27a8d7509de3d1c07a850b085a038440384dd007612448a481a90e32121439e879702a212e436c86130d26191201dcccf01c200ec6e6411d813a2a6c2cf86eb0c72401208dc05d013a447c07e8f770c32401436f859e80ab047408d805481fb02049ad409d813a137407e409d813a3d242c38f4301fe15e40b68ccf0082466c38d875510fe117c08bcf450856002a07fc4a302da333a07ec5871e8602747a4857901fe3d140b69013199e3d1c25180412336137c21580fc81ff161c7a1809d1e9215e4000849d085205b425e8ccf1aea01048cd84e501fb4a7c38d40f789ca12f46ba409d800202742c3914521263d147a5816d0fc2247c2c781e281eb43d476d409d89ba027206fc65b262502762c38f4302da333c2bc800102d63ba404e87e10a32372c989409d81d2010403c871b0eaa21fc22f8f45084e08da02ad0171eed00460b18e78801f0a1c702400ba0263d1a000c0551aea03d4667806501f23cf40058f4b00223ba40d681171e9217dc007850700020b9406f80c501ee3ce404e82a1219a096c38c871f0e463d043a887a90756077c4428eb305de441207bc065035a141c91c871d2199027602a8d7501ea333c03280f91e7a002c7a580111dd206b408b8f490bee141c00086c90d8a1b2c06f80c7040e0a5c9ce83a91d663d04044840920dd015602a8e0500223ba400780c5032e0a2a02ac01103363ba2008c0c9018a031c4e981031aea3cf40088e0500aa0ff402dc1991d65015602a8729018a031c06489d31aea03f4667803b001e045c7a480df23124e4c04e8f431e8e137493c4055818a031c06489d31aea03f40e48cce8023003c0058f4b0a723acc0d980c5018e03244e98d75010e03f4667803b02063cf408b8f4900163d2c28382e506d64362007c00b00021b2c2d085b9022e3d240058f4b0a0e000406281252386062c7a083af03723ce40078d7501ea03e407b8ccf1e7a3ba439a85f708121d4499c400f8002470c7a08125018a062c1d78f3900163d2c0dc81171e92141c06f800f1e7a03fc667806503924e2a007c001024a03140c583af1e72022c8e18f411ef6002c7a581b9022e3d2406f8011199e03f477485f7001e10240ef4011822e3d240058f4b0a0e0b9401d9370801f002c7a581ad022e3d242fb85070e9a1eac2eb86f11e99002e0078f4305ca045c02d827f199e2b0c39187a91e9200446ba80f91e7a015480e85f5001501560088d7500b63ba41958eb3032a381402a80010236003c7a1827f06aa0b9408b8ccf15861c643cb8f49018216840998f47086e2adc187935c8657003c7a182e5022e016c13f8ccf15861c643cb80011e920314092818d0ff61062008c00f1e860b9408b805b04fe333c56187190f2e3ba40008f49018a065c0088eb31e8e04940c685a1026509fe02d8ee901ea09fc6ba400f80b63ba40078ccf00a603d46ba8001018a065c0cd8eb31c0a46442c38c5a854b06ac0d48f411c3a39e2008c19b00210a1e0ca8eb2801f016c77482871cf206a403a80650002045c7a480df22a23d14282834d01f23cf41a8871d24723ce410382a5011a02247a38eb3024a003a152c07500b63ba48a88f45069a03e479e8065050e39e40d481171e9214141a8871d029d0a1e03a806500b63ba400082e5022e3d2406f80c51c3a04840ad8f410666057c702803d22a201e47a287190a0a0d3407c800f1e7a07f67a3808d2719016e02d8f43018203240638a571e7a03144e98d7501fa333c00086c50d960b9408b8f491db61c643b481fd09ba13847a3843107d23a64759866b0332381408d805d006e35c41038f1b050e3ce20fec2e51db61c6c39380010d8a1b2c06380c124961ec415082a507fa3c6c79c8eb303fa017c266829703320ce4233832b21aa381202dc0c10192031c52b8f3d018a274c6ba80fd199e000436286cb05ca045c7a480df09ca108c759924b03320a841548e051e36046c02d8d71099a109c31692aa8847031406380c913a635d408b8f4909ca030452b8f3d01fa333c1fe87bd0e4a1e5c301901d04c210662d0841887fb000436486c50d96031c15082a507f910660998f4687fb4e7479c435185ca4332145c58d1d65092e0ca8e0480030a2c000401184963812000c3fd1aea00447a28001199e0d341a881171e9214142e082e501be3b6c39187a90bf614ea1a8c3fd199e35d4172841900020ff408b8f490182032406380111e8a0d347748a571e7a0b943d283510a62107e3588928869b35d466781171e92141417280df03921e6c3d2841f1e860d3429d819709ba138475992ff1e8d0d3608b8f490bea40742d0834d09c23d1c2d98246869b03140cd8f210699107e76d871b0eaa1c643c5803b09ca38ec0cd904510fd) (q (ReplayFast.packedGroup 6 0x10b4285806b011a001470280010a3618042a9855909ba01fc3f082ff0d5e3cf47a680ef059a1cc43cc84b903361f3c6ba804f057a028a03fcf4b0a3618040008553000a01fc70240119e9600147028001002202740028e051e960294667803d01d201e439187a90e321c74008800f1e8a3d2407f8d7500b2039473c81a9014d03967a5801101fe35d402c808f1e92247c0078f4500163d1c285842d000a38140528ccf007a03a403c87190f16123c36b87230f521c74035808d014e069c15281ab1d663d0408f91f506da445401b81ef252e1c1a053c00b1e8e142c216878b091e01ac04687b5029e3cf47a682f90d163ce4072853c814b03f40008011000a381404ec51b0c02154c03fc4f5022d00460058f47001e3d14216850b1e8601fc247801101d203bc1128f3c8023029428d800b1e8e003c7a2850b085a3d0c04e80110e360014702804b00d602340008079199e0bfc39882c5014e023c06e81c7050d029e00080a50a36002c04e84fd0aa502960058f47001e3d14285842d1e86027400887a30e3601fc247806b039e02347a48ac301e24b646678125061502767a1800b1e8e001470285f50c023d2401d809d199d01fe0058f47001e3d14216850b0f1a1e3c3d280110bea18047a480f109be14ea008c7550f320014702804b00163d1c00080251e92146c2a984dd002212da012c7550f32137c099801188c2168431680130bd1003e0008005001e45442908493087206cc8ab865f002100568af85e8802314842498439000a45442c4859e801f148430085590cba455a005c00b1aea004407f8ee8801707240088ee9000a38141438001001616cc3fd81c322e5002e00584f11e9200547a1849d0a0a004477480f109ba3d2c2fb853b0f4a01fc3c78ccf00aa38ea005c0111dd200547a180051c0a00040078f4901e2002c06c85010a3a147c7a28f4b1e9a12740d685f7032a08f40528eb3199e007c8cd919f00fe063438c88850b421eac34485d68017002c0088ee9000a381400080f7032a3acc2d983e90be6135c0198023087e329c14780a680170044774800f1e9200547a180051c0a00047a585f7032a08f40548eb3199e128c8cd87190016046c7a2400b9e9200540058f42801f00447749013001d00460128d750022145c27888bc80233d2400881c880b7168426d401180b60042072c4dd2459016e282805b002a3d0c0b88ccf23361c6439e871d01da01940008c651e96180c13082891d660b1404481af0e65016e0028e05021a0042012c0051c0a016c04380051c0a058c73c810d004a3d2c0db811d15fa0b148098f45142a163c84280e101ca333c0efc2771e7904760b18e79004a3d2c0028e05021a00547a18f49023a07268098f44823b127428280e798ca163c3a3879522c100560028e05039235d48098f45023a3d24073819b03323ba47598171199e4f845b1871902c639e400a80251e95047680985170239072602c800109e602920e1c01f0e5506f615f8f3c8367162402940f5800a38140de81c301e9064687a8078830b199c2cf4149885e167c2c1830f0d990476277800f117a3ba2084c001228a424c93f400f8a2e00040078ccf0aa6042411e8d74801f003c7a280051c0a01d408c8719033635d49608e5b0b2216cc3f08f4b0237005473c83b72325046600292431c09003e002800e822f066c6ba410981fe181c77440ff800a0422004c0051c0a00040cd840904b635d40ef82a1001207f43a640fd84ee3cf47a48f4d0d4a107a02ac58f05e9014e02a842f01fa014c23b86591eed03f67a48055085e404c7a380fd199e03b40028e05007a17d407f900921d21e9207fc0551e9210bc8098f4701fa3d347bb84930f6e03fc440847123aa195c0c240ff885e01646f740fd89ba138423980591ae903de0028e050382071c07ac2871dd101567a185f51e92015400580df82e2333a02acf430bea3d24774805520260014702809d83364e446ba4055999e002e005803ba336434c56a4005807601540028f430b0e10bc440924c800b00140b68ccf00aa35d404e8f490c0e18047748f4b01be3d1c286842b09c6065c75980f701ea1e6a07bc1191e8e12dc25c85a103220e9c3e740f58e3a452204ec03b02da333c04e85030015037e809803a80ab0004002816d199e415425e80df1e3600fc02a8f490c0e18042788ee91e963d1c15f82bd01d206b4286808d1e7a3ce416390c680ab000425e803b0a4a01542c38d2680ab149400084bd0076349c01d805501f9037e000908a807700140b68ccf0bea3d1401d8f4927c21414076809d1e86161c07a84dd0a76037c3d240f5813a3d0c07680050bea00048d4924d1aea10c476d8f470e4613849cb403b9e8a00140b686070c023ba47a580f51e86017472d85871aea057c73c858f0076493481390a51d0600bc1af83b50322091a07ac0050c0e3ba43008f4b02da333c0748f45093e010403c821d0e31027600285f5013a466c86990d680ff03c403f40dfa246333a04ec00109ba03da002c00502d63ba2002c16d013a00147a1811b022e03fc3f080f501be3d2208dc0051e86000426e84bd1aea139408d8f48822f247c0028f43023a10a408b411d82da333c0028f43008203a403c871b0eaa04ac822845e8237000426e84e31da22a4c6438f46813b02742cf40f5800a3d0c00080ff0fc2) (ReplayFast.packedGroup 6 0x2d840e68cc50d62152496583f3230101e601480950d8a0ec40e686fb198a1ac42a4918080e719746a683b500524df426284c1012a1b3419c807308d60d22039c1850a92177c9e2400b801617e459e402d80e61324262807926fa0e9432e802d0d9a48fc315402d876e01cc26484c1074e01e49be83a100fa199c32e85c10226131404986c100fe4b6c2f380130d6214942a684ef005a0d24005c5f900162f8c6448c1c80ff1324358854909de044c8c086e903962d741b7407d8cce197408980931cbe331413a923f0bce072c6364079876a00a2039c3a1074e16f42b6857300e613ec27e85490a8a11dc010807880e70edc1d383a100e6028c91080210a92151403cc5bd0d8e1b0c2dd8c970dfe4a1406b85f080e70e9c2de856d0d860e942a6876680ab2bd40ed8c2c80a71b4c2e4855f1a32411472986f30dee06ac078850905b24d8c2ca404f8b6a3fa2025d38307d100960c98d830dc6009201dd3810d62206c93a4025a5764c743e593a92601004601a80230471003e9398cfc8013002449e800f07762b02007c407004a2ebc0088bab0102003c4d140258cbe2eba004c08113462ebc004803b14e5002600483b3158100265d78009142602044d18d7d00210026203802514e62ebc0058bad05e602044d1840b07822dd45d58009002100965d780250077429c10b8010804b02044d140118cca2ea2007c009175a002e3338bae80132b0477188af042e24f44e2800900160edc539400b8432084c30688a1114642c45858449025a1c2c3af8e1317221b5c9dc40099dc6085c931800914e60f0c9748195081900261db893c800b3b8c3e2400386423622000c00b1e92000c00884930872126400780091dd2001400086070ab2162402a400b80163d1c0078f4308560014702804b199e00f407684a3233600ec26f92ab0e321c6c2fa862d0f2e00940098133267e3d2a008c00f1e86012c667800300163d1c28c85211e923d2c251919b0076247c38c85c3158d003e00780031eee193c325865f0291003e00780030b32014a007d14b000700247748163009639e47a2800b1e8e00147028ccf007a000c0078073258d003e001807d000a3814667803d001e39e4086800b1e8e3d14216850b00d60024774808d27c2181c7a680111e9606dc63291470e7e1d1c0f787990f2a12e4248866b0f9e1a4c84280eb01c23cf46ba82b71cbd00460028e05021a0024774800b1e8e0234000804f200213d404e8d7501c2421493781b51d663d0420b8c56800701f4667800f1cf2002c7a38f450a160024774858f1e960704301800327c2121c800900d23021a8c2d086ef013a3c847a681890f39000e0028e05007a002c7a38f45085a142c0018f4901da01e438c87230f161e5c3d492f1097201fc29e40039e8a0024774800b1e8e403400885a109ea3c840018d7480fb00147028ccf007a003c73c810d00163d1c7a2850b00123ba47a187e101ce3d2c0528f49201a1684790879b0e3a01f2052c00b1e8e142c8cd80ed0e321c8c8cf87970f523c1496c807f8d063d32008c0091dd20004027400f800a381473c810d00163d1c7a2850b00123ba400084dd00223d240078f4309c635d4047804b0fc2039c7a5851b0c0a262c2ab87cd1bf501ce3c8879520321c8c03990f2809700240b88ee8801f39e40088f4909ba3d14007804b1ae9013e30290928097002477480df01c20014702810d00163d1c28580091dd2023400086070aa2424c0848f4b036e0274842400f801e004626e800b1e8e002477484e109be35d46e88f428013000407f8d7500963d0c00484dd23510026004806700ca39e40b28cce801300240088f490bee03c40058f470a1a06b4046804f0e26004407f8d7500963d0c000805901463d247a686a50379013e07f8d7500963d0c7a682cd05a63cf405c8f388097004407f8d7500123d242fb800b1e8e00ec6678443272100460028e05050e0014702819b1aea004407480ef199e3cf415f8716802301fc73c8165009e001470280111e86012c0058f47001214340d685c1011a333c03287330e3a32ec03c85b70fc215cc11b407f809e0014702800b1e8e002428681ad011a0004086819b210a35d42c78f45046e00cc01184390e561eba02ac65b0b3d013e0528ccf009e000402a8f45046e0b1428c802f01ba01fc75980ff038a35d47a082cb1ef64d0c79e405580aa0022052c0750022002c05287e10a3212643278f4d23461e4c16c82d31e823c5479c40a5802201d416280051e8600240e78001014a3d1428c8237005e037407a8174814b02bc0058f470a1a467c7a6868b013a24a2027c0af000a38140088f430096002c7a3804f1cf2029466780a71e8a1f840c840a7858a000428c8237005e45bc7a082d91e9902961b581de809f02dc162800b1e8e00447a1842b000a381402580090a1a06b4046810d24e2451c39f8799014a333c07f8d7506e2013c0f7800b1e8e09a478d81f31e720adc916829909ba19ac25c40a5a0321c7c08c409d8d5e0dc203fc005049500460028e050336396c6ba400f9cb63d22004cf4b00163d1c04680051c0a003c7a2806b0a16004403f8f4927c203c424e82ff1e8609dc0b28f3d1cf204340048f4d059a1a9484087c70db6121c37b84ae801303c40058f47011a002429a8863271a1dc203fc0111e96002c7a3800f1e8a)))) (q (q (ReplayFast.packedGroup 6 0xedc8dc882484ff0a242cd82a50112021c15b808100a209fc08942b7851e1ecc15b42a5a3720a9215dc0810ff90ade0408812854b0a1c04082b6851f0a3c1de83b723720a1c15d428f850e0a941db828e8577209415bc7b30fdd0a961db8289054a03f41de87ed0112021c8e2859710510a96044808b23c10a3e044808b104a46fc1de87ee85130a1c4248089010e46e44708599116a47141524287850e167414782a4850f0a1c14482b7119e02347ef88c2856f020404480870b360adc40191c511390ade2cd828b811202348d98fdf11310a26144828b0766020415b82bb01fa20ec41589050cbe202215dc2b70f66044c40980a110010ade3338081056e166c45842b78112021c8e2880a85170a2c152c081101d0a2e0448087054a1fa48e288b503420a2c95942a58112022c1db91bf106d0a2604082870512203c147c3b30f6620da145c443011a021c045877311ce35ac234889285130a2404086dd0b3620043fe87f31d2e1fdc69a880b015a19844c988e510090a2604480870766166c3d991c510510a1e47080810226166c044808704ff4714004426981b620ba130d0530849096e1f39090826704cc4cb40f581ea044a12acabd03b62dda126c8a512f9092e04a8784848f3d647ba8bf8847b031c86042398c762232102c497093200d4102423791121bfa0a2c6e7028908d613b827510b9089604089d8843b178c677923c83fb037488086fe83cf017c26640a18b9220749d980a10b360892050c0a103fa4ecc86d8c0c814308740fe81e70726172436986ef0bea3c8c66a86f70de6151c1e083c90d0a08d432f8a4115e202841bf801f04a908d62e486d30de61a14112c54703fa089447980531789089632f821d843a24142cd8018843b241440481fd0d46172436986ef0de6151c0298bc683fb07f410e865f120a172420d859b1012436c0298ba0843b079c35186ef0bea132464b86c723a63a747ff922109f60af433e41fd83ce241400c92070b92436c8248b3083df493c0ca90b083cf079c32f85c90d4617d443c85f883cf078c4828afe83c7172482441df810226920e6c2c703e6483a0e4c665024905261e78df5081a0bdc0a441c388660c0a0e0c00b10a106f69aa82348367149c22641af807e431a0c8c6c30659062630d8474829b09f41554133824a04cc332814d0cc62d6c0c88929076e062449541918cb226220c4c3b31c162ad20a6c665029a299c0c3c321029f166443d414d8cc624a40a78b5316b61a140a68b3c829f05fc59e8ab516e240e2099c133024905363a7891e826719945024125968a199c0928b4502662c345a388690b3a247c0298b34824b049455683b9131e0c7c0999289161904ce2cd8b44824b2d142078125168e27fc45c8928824b02044c78b47024a293c52f412582660f045a3892918ea049459f4149863e333494a91e9205614540d692c282672d141d98aad168e24a41db89251c161a245ba8b3e824b197c5a2411fa1b6247a08ec8c708a6182c1a7411b876e03f208cc3f913f5044e4c689af138e166c0898c890011045e8b5800880db01b415540258dc61cbc01241138cca270a084c21705e60ac41a3819b190103f65478665151e2974545859b0012322453e40e7989a0f245794051a786014205bc9071a222462028c0e70bba1c0c52a80b70fa61b0c96d91f3038a16dc3608d8f246204240c5803300a219ec6a28db70cd1014605b810926ce039c2ee87d30d82020491880fd0cc6014447741098bba1c0c3e986c307464b6a07fc96f0d0625c207ec5dd0a2e1072073ca55016e039c17585dd010203f40df87d30d8616dc96d802907f6036c0148d1b1aa503f62ee870281cf09342ee80e70b6e1b0c37e40e7816e17743e987030d864b6c8f992bb01ce0e8c79f40e78102036c1f9918b0066039c26a405180a20efa05bc1e901fa0eec2ee83b324624f0c1bc870307de3b2c0c58f3b0a9e00c405b91f12576093207ec5dd0766036407e92310a2e1f6a07ec5dd082e1c0a07bc81513b103d69318a3080fb01f448340eb8a421bf2073c09f077d03963768f0081bf1f948db40b98a5a13b205bc389230d02be1d98a9c814f02044cb40a393261a3c4ed409d882a25da03fc6d10dae2fe203cc61d0c7901ce487897307922462005c00b076a0edc03984c9067e053459080111bfe029a039c00b076a0edc3318011015e01cc26089d726fa1974333807f0bba02740f38079164237fc2cf409d8d8a426c2cf407f876e002c1da8663015e199c32e85c100fe0cdc04e87c125ae4dca03fc3b700160ed43318011015e01cc4eb826b0cce19749be84c103ce01e41d0807e813b0edc1da800b066e1f0496b84ff0a4a0272039c3b70cc601cc00583b5002209ac12e80a70ada37fc0c385bd16420e8c05182e72595029e0538df309ed02be00583b7076a198c0088029264e028c053cdf3005b0ddc27e400b8cc600b419f800a814b3a141d84073803a4964531400b876601cc1db800b014713ec27b8059014603e4358407d962228e2005c66700e600b41db85490a9a1abc03e8ddb03da002c92c856d00764b2c2de83f323ea0b9c132826302ea161c42f400b8a9214943f892cb07e63c5c005407d8a92199c03e859e813b17e46f6407d8a9215141da93270ada0052039c02d076a025426084c5005216cc03c80730042) (q (ReplayFast.packedGroup 6 0x2d4c1718b0506822cc4843891e86832d4c1dc89970766299c19083bb125615b41a191990256487a171d0eb02850af61448b0483670ecc533411f823e0ecc04089970366198c09282e3125637842cc8b148367047c1db82bd12562ad459e834f166210fc040899706a621dc5ad85c50266076c10b90390bfa0d1c1a083d307a204c409686bb0d6e0c8c20886350de606cc1f3443f85c628143318125125602046be8996823f198c1a7801316b6299c08f8b3088674cd4092434f814e198c171892b024a37848448b1485c7029c1db8a670cc6004c5ad8a4f07762ad2141c2e3176e0a0c3338bb485c716745db42838506002210ec6dd0012199410e42ab842e0eec4b741fd83fa00245e282ab0cce2f0a155c62d0507000c10ecd35002507f6316916b0025027e37f88330dfa0b7c17186b10cfa2a4c2648e5c80db1524857821d062e07f2013c6170c2a1cec1af400381021b740138003133a26dc1a78e97132d000e0138003069e117c93686dd010201b44e689b71912265a036c0810dba26dc360866300da07a42199029088610fa036c081130602044ec809f1202265c03682aa804f009c00182830216110c36e845f00a2380c788834e85070834639834e849b02041df40278006117c3608ff50cf2009c2a480f7898646541418208804f1b74013834f099640a2013c6dd08be014470186e300321b943678a23196e2fb2001c6dd0dc61b941a78003004e0064230801323f63722013c08108aa2732001c6630dba1b8c00c80031892184c36e845f0cc6014404089d90dc6006470186e51956290a001c00301ee093436e86e30032027c4a780271255093636e809f12dd03de22f834f0dca020407b925518fe264a07bc6dd08be014470186e300321b94367805101ee09345158ea514190936309806281ef1a0c028808108e62702001c45f0dba1b8c00c866301021b94001897701ee09344c944739b0e2672126c0510102382c4c183b3049a2f7c4be400388be014436e86e300321b94239925514561a0c0018e0b13e9000e36e86e50766000c4f34473863e4a241a7c6dd0dc611cc331801917322f241a78bc5004e2c521a7c4730dba02044d486e514360d3c4a2845f0cc62f240288ba51c0611d417283b302ba29e223ac081135247a410682ab16290d3e36e80811352117c23986e514360c7c02886631792380c37180190d8231c404f844316ce2c5444f834f178911ce22f805101021b7437286e30d9e006470189a9143632dc5db446b8cc63122232d0a71539118630686131871117e36e859e88ab371c4c9444d9482111648a9262854b2a5410b897c85471f7415282a31b1510fe31e843784de3ee2219c3ed07de1bec546427984f209dc21241938f6e064c371854b1562178c58c42ab8216110c30d843323ae325c17992bb04fa0ab48ea84ab1c0610dc81482aa886f2e9464081970b5510ce08582f30d5a3f6c8ea8051242a0f045b6442fa6fa1bf201dc6af0075108e9e5859e8843179c661441f8f7600ea08cd27502321ac220ec019083a00642cd8b9522d6247a05dc0bb0d4d0ea666692950a2a0f3c18f840b081a47a481580ef035a0ea220ec66517cd106e1c3833481e703cc283836a88331b44344860d11ae2cdc32242e595961674552841915920024565841b158a0b944488acc8837197c56544198cce2b2a172c5f5154a1b74172441786861af42be407988ce01e220ad2590691103e55186fc829315bc88c4087810e0522029c08700a50ff60438b548367021c0d941af810e06ba03dc08700f500ae043802a87d3021c86343e7810e325205fc087017d04560438114877b021c3b243af810e41ca1d5c08725990ea604392c2874b021c3e34389810e48ea1bcc08711810dde043873086e3021c3da436d810e1cca1b5c0870e6d0d7e043871086ab021c3864351810e418a1a6c0870ad50d2e043905a867f021c82e432d9d8e3b1424f8c9e865739d44cd42918bc20a420aec17d02ba46fa187c94f17ea0c3c5f682ab8c360bcc640891f1fa62dac95d91d512ca09f42558bd905560ab4106819723ae46cc5cc430f97ea0c2e084894e860708c4036c20d00d90bfe6ae823085f34c2c00c42f5838a071c62e42eb8dde199c16542e78596199460242cb85ce166c1658ba285cf166c15b86dd05760b2c2ce82e59a6a0022165d16b05750b162cd82cb05ca020416289a11276197c9488ba0858b0aec64482c485cb0b2c2cd82bb010226fc5d1895708ae4aba165c59b07760aec55f8c89159d0b1e32f8bfc858b0adc36e82bb1a6a16745e742bd8cc6004a15dc2b7279a2cc215bcb33182a0adc60a859b17b632245d342b78cca3022152c7dd0f3e0a9c78f429b97da4a346034201853636b493382010d610a6e0f4829b0849094628d8250851f110c8d0428b8bb20232144c3211a9208c6085844304621ee2143c65d003109fe58d91d682374a2435e8c84811b196400c408b855a3a1c3394089933a026c4804087810e0204143859b0511021e043808904fe46e43ef4087810e022c8e3828904fe46e433388da81130a242cd808102360224046828b100646cc15d428b84fe046c1db828b051e1ecc416428b913a0a2c004428f811202348d94287850e022404387ef238a210213fc59d0511046e147811b04fe0edc41d411b84fe014408d827f050e) (ReplayFast.packedGroup 6 0xb9a08bc21d056e033408b8adc856f03340e4821d03c629340508ace843b078c0e4821d056e31ac15d42b783b60adc0ed8f8b0cca2a1210ec1db043a0b2c05dc40d002614d405d421d83b6087415bcf8b151108760ed82b7057614d45449249043a1b94515421d83b61ab4299840c83c707240668ad701fa078c5fd8c0318020b2c7f682c683c7199460141c9858a08740f182c5043a072460080cd15ae0204089808705950b160e482eb0439045e162811685d70334040832b05d62602195c0cd063e0bac94482ff8b360b92175c1db20720f041e782b705760b9c62e85350fad07260e480cd13de289c1758a28843b3044066821d15b90bae71e83b7120509b61db8958843b300c0ed83b7190225620e4c26d03920334175821d076e245a10ec26d043a072417583b712a108760e4826d05d60bfc1db89590c5a087217fc1db056e0edc4ac89530dc210341e0838516ea1d5c4aa823b0da21552175c2b7019a020417581131c7a2602175c0cd05d63b9408b8e3d10e6392c5fd42eb95ba38f4601426d819a2b6c60081db039209b42fd41c98dde07241738c108393072460182eb03c719945fd41c983c6072210ec66512a5078e1f883b703b61bbc15d8535190217f474f89588393033456e82eb022f199456c40cd8392033404083b30b3a166c009811712f6044c4d681e3137e0d0405082b6822f166c0098117043a18b433382fe843b0ecc2ce8117043a33045428661150d045e2ce859b00260ecc2038117043a0cac66080fc8657004c066834106560ada1a0c8c90b824122195c0130a6a39142ce86ef002614d420380cd0b36045c10e83810dc202042fc8abb0b922f5409a8657083a186c34483071c5d08762cd821d0011045e35182c522d6045c5ce904885ff2e8c8038c0483930eec1d981c918222a2417f8663180d0bfe4ac8081266a27020e4c9590102270406681c9180e05fc6068659003217641d98a888393085c46b90a700320f8c54440cd877607240668c07010227047728958819b072417f8b6f002603342348ba5088640a45ec40cd8392196400c8081138203346018599057b2e946458bd8819b0af40e483bb0bea14d444882b707661a9c3418c0d0216033495d42ff83920eec4ac82bd01360cac60182ff0dde0aec8dd84ab0cb2207c00c868323aa303217fc2ff056d0cae0e482bd077625642cc8ba51672004a15ec32b057a072460383bb06810d3e46c80128683072470d432b8392198c60842ff802627745ec42bd810227040e4c59d002602042cd81c9134226b464486651375078e4d08661191226ea0e4c1e3039219945e841c98392078c645821d8b362e7c5c786610cae2e8c5d0821d120a0ada0f1c1c90b36004c17582b704fe2e3c33381e3174509fe8b580128393166c0408113144e31fc0044007860e001a0d9c1010c023ffa0a7caa1153e1a1454e4125820607b2029c0530d1e1a0c61f40f3985e36546184053925e30da009c0530b3a004a029c0130b360cac00980f300a6197c5a74053802603cc554812506a603cc0d98b0f00a6247a092c1b301e628040928aaf06562d3c04083a9132104960a7812507ce03cc58783b9132237841dd8926829f03cc5008013029e166c07983b9132231fc587414f81e6053c0408990829f03cc1958b4f14022abc0098661057904ce2a88fb481e704cc1db80f3065602044cc8a69064202044cc80132512166c58b40f381e607240a789290d121b4409980810dea0edc5b440f3829e09fc49486890da204cc15088d71a621bd43798213037221d4354806905aa0d3c079808720ce090a0e4c3bb026704cc092832b06820724948892c8393049421987d10682072400981110cce24a417f86890d5231d44e282f708320f4c833836a82231b443068063199a498c1e790e3252a10346fa81110d361a642c583a488670494948834183920204195899911fe004c333887312510726195801306820ee40e489990da20f9c4c38133024a18341c78433130a18cc457820d0886199c49486891a621aa443a852505d208ec700827a886734f448f43e78b36004a0e4c01302660494333892903921f44195892d069f1a2436886f50d4e1bcc0dc88750d520b541d541c980264a440e44341922604cc0928081252225fa195d3cd00250bfe30686890da2190c288929c85c71bc470542bd810e24a213fc133024906ce32f8012829f199c00941338cca004a08fc32b0225029e80986790c422752009c013014d021e45c8086802704cc0098b5b0366293c55a40138266004c0a78b53023e2cf40288b31123e061e2b1815c823f004c0a78b530c3604cc08f8929030e0a2464b8b04830f047c0d98929156a38f449581db029e2d4c0098133166233048238b15025606f415e414f802604cc19081b3156a047c494866b25122c541a1812b02862c140a789231679053e0c3813394ce25d40d98ab5023e24a4084814f140a0cf48368132829f0edc495811f036624a455a8e3d167a0c7c0a741b38772265c13f8b15026a42c40d9427f877624ac1dc89970766299c21983b9132e0ecc5338321023e24a4171827f0ada0d0c095817f23be28142cc8b0505fe2cf213fc2e30c360ecc53383b9132e09fc1dd892b160a026c1718ce30766299c598817d023e0e346a8818f25de166443c8d9e85c70ee44cb83b314ce))) (q (ReplayFast.packedGroup 6 0x14441f8d6104ae080422f80db121247fc79184150983110c31844bf8cba3f8433d86c10c52358225ec6630166197400c823b2522241c36c835889670eb44f34359921e0c8448380b706b112be4bb897d1202232c4c144a79c6224020dfca9321fd01b62cc89a880a3167403680af0cc602cc25380510886234a028c013037e15240368051211e408c11a44a7a15e06fa249c6430923121c00943019d5602ba0dfc5990b3a198c0598081092226740df8937042e16740408b6718e626720dfc051019a16740df849106022dac2b185c1076e4994538430180a216740df849101022674066830107820edc44b8a70860316746c1801900a206fc2488081133a01b405780cd19862dac5068563256106fe86e84b3037e01be2cc80030e0101b603683bb00de42bc1db90dd09660c0479f406d89220144066859d0cc602cc040806d133a2dac42d8563141a124c9b086ff089e0e8465144938b3a1b8c07bccad003101b62a4806d0d8203dc33c406da48a4d84036449189221664001859d00a2033405784b11c0615a437e449189ba01be028859900061bf40378b49052111ae4ce8217126d1196296801288a7198c0594417801240e417243db84aa103455e41bf861a06fc358439990a6004a0dfc399037e0eec08281ec8733181c35841298252219a155c5c1264e0f6a057cbf3015e0aac5788c4b0da60e6420b8fc515390e6605783991099105e1db841708a61664613445392de0aac57884531c7a3122229c96f010211344c94417978a02044c98915082d113633184459dca02ca176cc7501190aae1dd8081132625bc15580b3042e0ecc23242ab876602044c982ab122a42c454e42ab8cc60ecc54e80af189631242cc8c2701422fca057c2ed15e202bc5f98399184e0aac94680cc855711141c98399184e0aac1768af111ea114c1dd85c112de198c8e68c49095638e45c3814308d23c8c73b8d1e888b1114040844d1325114e1cc8c270556004c331904918911116176870915e10e66040899317e616645e2891520890aae1768af10102264c05982ab05da2bc40578081214e264a05cc45301710bb61cc906d05d90e660408993148211145208599184e0e641db82ec873302044c9896f075a0e644b743ad863e3b6405943999c7a11aa176c2ed184e01440668bf30ac601440668a9d02fa02044c9832124ca170484c83991a3a2902176c2ed03b62a749248a40861325c44b7868512e50ade4ed82b713b103861d6837d06a60c2418a88790aa23e5c13b825f04d633e40008f2905aa45d407480e11e061dac6cf43ad86fa097c13583ad1a5d04ce43c8132875b11a42cf40f3875a3372029c05301e5123e2b680cc891b0cc436644858e0a033223cc135172511d6105842101b911ce8f180cc88c313ec39c84f688af12ac228c5b7019910fe10f80cc85df0bbc95643e786aa1db21f1c45100250e9653a813521690a2e72691e2826f264c480897d05162762059c38107c6166409b83e7152a31045f680b321b60332059c0b316fe2fb409b8c1d18820dfe4ee801281670f9c54a8c1d17da04dc62080a1187a172436983a515d20eec21f8a3906fe42b41e080b31872278414340b38992325c33e87cb016510fe1f38a95026e151c62043e7887e0e9609b83a48537350c00941378536115c09b8c1d07ce2dfc69f801288af0f9c2cc8081139a2edc265928287df12b42b443e787ce01440668bed0ac602044e683ef190a2eda1f7c59907cd0fb61e0845d19850f9e14d8c1d07ce04dc00983ed18d230f21f6c29b15d2002c54a92490bf610347448a3887cf033460e8bed0b86115c00c8013224e197429a8c3c85370ecc54a846107de0a6c1d98a95010227341dd896707da30f41f380130a6a2fb494680cd0bf215b42e091d3043e4e9c61c429b8102273414d83e387c62eda14dc3b305362a52230c081139a33045db429b87da0a6c1f7c59918390fb6230890917da0fb4360867909560fbc2a480ad183a3f7c06643ef88c20fb43608909077619e4255852512ce38dc5bf43ed88c20c5432e801900260eec5f6848712124c4c47486ff0dfa0f941f783ed0efa146c104898b241203ec5bf804b21da3a5c47692f3176e04ec0a0886e88c319741dd83b3127e2a544b38081139a00643848a3917da1b5c61c8613278e49dc5ef8675019a1574695445797da158c5f68455a086004a21fc3b315d10e96620843f010227341d28455082e2eda22ac599087f101c60e81371a322fb2219c0311f990a6e61e8b7f053610cc25593b5239910ce04089cd0f72110c87591e28833072475a43e7976e02044e683e3826a24821d2c1350b322eda1c0c08113990d064698f1d17890cae7d18f9f0b463b1217fc2e7208a0b92148c0510bc60a4217cc65f27a10b9e00982e715a22b4c8b582fe85d734c420e42e78cca2b4a165c05101990b1e61e8f5f1d550b1601080230c550af644085191cc10aee42e8012856f1a144c9426d8d02189210ec4530025078e34482f8839314bc00940cd819a16640f182bd0391078e2ce80cc83930204066859d1381045e22b8012822304441d440cd819a199c08b40cd819a2b7460181170cc6301c0e48a8904da020477289c0839302044e090a7022e0724603821712b20c340ed8dbf0d61072633181178392078c08b8c11150e033456d81db1f16) (q (ReplayFast.packedGroup 6 0x4e8c00c416f8016243c4b98a4f12310536371872e828b0f241db897c8233094c0a240b981ea4cc408940ad90e6006204fc217029a4c2a028c08113b5012e8d180188077076c48c4035822e22ba00fc34f0031002e0258035003e002c04f8051015a00ec00940ad8cce198c1c040518102199c4ce403b8102014404f8113009600d400f800b007602e43338088813f198c01d804b006a007c00586670166027c1a78937014b35f4506409f8cba199c00c401f8cce198c32e8013003202cc04f801f014a0144025803507e60fd41e0803b023223641ed92cb0d62331418b92ce813f012c01d8081013d029600f804b006a1bf436080ad074219ea00fc703003e062402886ff0d8219e413a816f0bda1ac200fc01f019a012c01a803b0cba014404081890cc61bfc25f80a5206a1b0c360845f052a006433c89410956147c2f581cb002606340c287c314623f7c511418d9c42044a0c4c667015b198c066803b0102046432e8051003202bc0598eab002602b40c2c0b3042e258c8e8894e80e33b84059401f803e014437f86c100e1007e0e3818d0066024401d80512022397480e801f04a2488200fc1c7031a007c2c6809100a21bfc22f86630865046602583b30069012e01d808124ea1c24517403b8cba06440dd8119262606440e086fd248a06ec08c803b00961b1c197404b832206ec83681c10dfa06140fc804b0232491401d80510dfe2a8c009938107c203ec28d90e1037e198c9918d170cee1b341ae832d2812065c537418580960ae40c881c10dfe49140dd81190dfa00ec02881bf0d5e061433c90ed0d9a0d747984185809606440dd8119248a00ec02881c10dfa2a8c83686c70cee4b9c00f818900a20612025c19103760464922803b00a2070437e86ff1546004c9c083e101f6146c87081bf0d5e198c33d82c30cfa4c1412e8b4b00963754363826f1ae2055c93e411983821bf492286b102320ad428f867c832306440e0c6e5037506460c881bb876e00d20c8c2010cc60edc33380b303f627b41048eab041a087c0e080c50322396423892e5239e062c14541918402198c1db8667016607ec4f682091d56083410f81c103221974110856d0376021416180fb0405088605984cb0681087e18687ba8413198c1db8f230412007492c8a60841300ec08c42018402198c33380b303f63aac106830d083d080602886630cce02cc32e8019115e110c20782008407292c009838310b9080632e8a4b002608d435841fb8cce02ba0e0c6e513da4e0423a419186221b944f6820b084227ea0b7c45f0d864af2056c113136e32e44c1409f81661fac4088d7d1045018e19d917e806b199c32e8051010200641008063015e198c92280b3013e00d40e080ad0d8e1b0431486fd0dfe27b42f38013198a1ac498a90931602104c13d88d912822dac6448b66815b0704028867b015a446c14b8a930d6102b633c84cf0cf60704922866300a207ec05686ff0e06064422f85e7198a44fc0b740ad8cf60a4c0188679038202b437d90ed260102b602886fd08be48ac10f4035813e018c05780ad089e1b0433d86790406082401a869d25a6134c358870301b24832104c051052e40bc72e8702840701444848e1724221a72056c063015e491402880ad062a242470b83190a8a08243be838a815b093404fc063015e080402883bb061a1ac40568203013e1b0c360845f0cf60b6c15c816e840701447688a9307f62a8c38140ad80c602bc00986630166197400c8051015a080c46c8b768407018c05780ad061a004c35885250776198c059865d0032236408acc551579018e040865d00320454031800313521bf42e089b702a7157c22a40638102054c33180b3022a19ac85a80510226018c18a865d003208044db801323a2236424380cd133a15b44fc8203221e0a74484803125ce13bc0b74203871a3d8208ac01302a6088408a80630402197400c861300a2258c33180b3062a197400c82030886253c8e880cd0ada221c0b742038cc618c40594115822a198c0599335096504560a986630166251405bd0070025018e0a982490cc602cc140832100c63b64483406384920a0404086630166054c32e80190c26014435183ad016e24644b186d906420d642538063214e4cb4924823f043207740ea835b1fc6080c08a8774850302040a984ae8493054c040897d121e08866bf845282a7004c32e81530cc602cc00c80810776184c100805104c609241108977146220844fa832118aa326c35f88af0c6614dc29485cb0aca159c22c821305020eba110c0b30cba0064040830d0c26014419391fb0692044c4d488d923a222bc44f899d019a110c2ae8f2304410d2632e80190c2632ac059865d00320c341dd80510829088690d816f04420d2220ac55d0c2647ec755820d097a105400444bd8c26220c1728415898205be2c4816d02de09ea124c61312fa279c47288af00c6334453c42018cba0064028823b0cc602cc10083bb02a609221cec321063e279a124c0130492121c131c2e714462f8c4418a80849318343244201897e004c131865d003202047f08201216a26dc10282488403198c25f80af002602cc32e8fe10476006425e820100420e74825929111b2234c49b84430dfa16c4328439d8026197400c860d0d9e4a449dc894e8403098c1ce866304be197400c80b30c1a) (ReplayFast.packedGroup 6 0x43440ce86b48147006c2cc8081077602a41d9819912fa0e040578071074a198c0598ee10102028c14343818102166402b809d07aa1b5477b80cc838b045c8144199826a006a054c13513b5006e1d9859901020eec0548bcd1352006c1748a79070206640e24381810216641dd89952152466404e8057015d07164ca82ad056209f41d28217257602ca075c1c90d5902a600d83130b3222dc1dd812b0596000c1d980c5031e06742f080eb0f6e0fd41cf80a911d9006e04085991352006c1d983c114f2071444b82ca838b02042cc89a9076629e4190801b07820eec4ca8bcd038a055492080af00ae453404e827d03c64cba0e2d369010216641dd89951352198c0598217003604ac8578dcf015211c42658d551ade071451288de818b036406285e307010fd60018cbf1e761c042a18eca87e727640e4899c87cb4e1c5c443e19f66168c76443db98523f7c5fa422f845e2f8a1d6c40319d615621d5c51b23050d7670a8b511859096e04081b1043a18c20d8c99d1dca24da0c9c48f1c11033601489830632033412d835d0362064c1c589b68327150c79d881103262c0c00c9313136e07a42488f068717276c3698d0306b61bd21c0cb0300dd06c618c825b0112267429284ed0b3206c21aec5251202198c2a480b3133a0bc610e88a884b700a465f898280e30adc038419fa08a26da066c319033e02244ce8029130603344ed81cf12020d7445484e9095606c44db8d030423123c22841b1933a068e1f189a8833f00a44c180cd039e204479d8db70c1214942a1810f12ee096c0cf82e91ac5067e35689d8821f276c36a86f506b644c41d9897c819b23244bb82cb00de0f94868897c80530c644808029019a267408781cf0b3218244d4852507c622a2087c10f065e2762087c319005202244ce8901101a002c33189db01660e040cf81a3081a05dc08783c103620f241e783d112fa25dc669841104fa0bc41578049042208746b584ab095a09ba1c0c319019a198c0598029011226740e7821d09da0d7629286088053033401489d91b6e073c20882e9215d00a618c8901005201b6776870280530c6448082f30d4600a406689db00da0adc0f1827d055a065c640406d9d6a14948e48c808053033418c89010052276403682cb1c160d6e4ed89d9056e1a2400c821f8492468a036c0cd00da03341ad89db043e494a1adc59906b3000c37e432f863232044804029819a101c18c800b1b6e15244ed81cf033e025c27d84ab077e00a42d689b6819b044c0ed835912fa03341ad91b7012e0cbc112800b13b6479408980291b7e13ea014c24900510d6e0898319120238444ce40cd82ee0d644be811303b60c64480835b06ba10fc4d4826f019a09242ae86cb005215f44ec8199246e471c1e0827d07610d86457801886b70c6408981db02ee267404481a306ba10fc08989b71de634641ad435d822632e44db435b93b6002c0aa43598226076c18c890106b23e2c4ed43598726044c0ed800b030a27644ce923705e60c141ca8e1086930b2c089800b276a27621a0c23f0402433a18cc3bb023a0c6400589d913060cbe089832d83b60c9e14985fe863304741db897d05960eec0be8983136e158c93285c1213245ec4bb4013894a004a18bc47f00250c56241801286231274009430d8a6e004a176c52900250b6e295801285ab127c00942b98942004a15ac4a300250a5e2248012852b111c00942938a6a004a145c5a10aed0a062d084d8831f16840c742758b420ffa066c5b9019909be2dd80cc84a316f4066424d8b7e0332124c4c9019908fe26780cc846b16bc066422189a20332104c4c50199080e2f380cc8403179406641dd8aea03320ead34712f10526233814883971b8420d41bf85062ee20a2c1db256d04761db89db0776260c4be811d0226072c1e481bf0ded04764db897d023a276410089db077605144c183c90166340c0668715133a007c08e865d13b1051608e89d90776260c4ed897d0792080405980af0c1e05144db86d31f161bdc0e785c11b6e16644ce9269135105164ed811d0776051434b869513060f24150880d02263e2c20581dd03aa0d2a0e5c22113b505161dd89830396276a08ec01313b61a8c08e82b7040202cc05790650956207c4698e4512c2267208ec9db0402082405981450c42004c08e899d04060edc2648f230d4e25f4292932f0ab613ec230897700b20d820a2c9db040202cc150880d00321b4430686891a62191494e9227028a1aa2110c6d3136d082606689db044202bc10486890032468c2558d0b136d08864ed80cd126626da10fc5d1136d082606681f983f2276a101c6a313b61a2415b92070031051616a81b9028a0eaa100c3b712fa276c33183bb13b2260c1e482ec83f7044c4be89db130632344db41f99c8e26da0e5c9b70da6051437a41c18c321b9c2464191822606440dfc5c9136d06464ec8113253a00643108191031b325c0664185830a044c0df80cd031a26dc4d4902908863a443638c96837f276408981918322004a0ddc113030a004c4ec818d019a064629a9127136d063690387bf0032110c23488af016506164ec897d015e061434182b700321b8c0c687090dfe25dc1e083272481063608989d91c7a260a0c2c9d902261fd40094071a16a02bc0c280af216a196403841898a6226720c2c66b056e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c03782cb001608541c1838d041e0acc614896301ea0b46570823f19010ace107806f0596002c14780d3041e0acc01d8ef28567083c03782cb0016074471e89f50676498a107c06f0596034c0058b89126e083c5bb42a595e62b8455e8e39123108561c180e10766055604080d300de0b2c05c8155074a27d20aac08103a2034c005926302aa13144ca406f81c241b403741f3a52202ca037c2a501a6002c03785f503a207cc16882150566246449b8487129d0ace1798abd05ce07a475890bd016606546bb42158bea085415942d181a6002c5c480c507ea0f6a10ac53105e62af20f9c2a50bea034c005821503e614c410782b283e7034c15285f5042a07cc09f8eb1032e42f210ac00b15e6316420841f3854a034c0e881f3126e083e71e8abc83e7020400584e9095612c4057830f23aa3ac405985d500750746005808113b205144ce406f854a0204069806f1202260c4ce89b70ac6020400589d905e600a418285c104fa16947f784ab015e45548b180b3003222bc26f8fe480df0a94069800b041e283448389f51486288c4108a310ac60bcc4a68215060a07cc90a8411064a0f0416881d103ae0fbc037420f854a0204069800b070230a45bb8ae112c623745f180f5242a0bcc8f483cd0ac604c409683cb0822083c0ca81d7095a16aa1c0c5990102034c152831f00160ffc1e0834302aa265490a9364800f000c040861b19c6001a152c3b301c107a60b483f51c7103860708a7101a6243c0058a9f03d2072445484e9043a12ac2588403016503ae17980ea81c302044be80d314e2002c1658a9f121e03f44f484431c7a294c231916d068e0e041be83eb054a073c070842488c704ac239848288b7123c9da8450867708fc779429ba3d2241a069c0d3076e29c400580af067603f454f8531053602bc32c80b307c30874469433b80162a7c16584b110fa006437186fd1d862a0214dc18300310a3e614828d85362bca11fc12b091e1624221887920e102e604080b881a70edc1dd80d314e2002c54f8a53150208fc24380fc847f1664538808112fa034c53c856109060a3c6f580b281a7002c16580d3076e08b454f8a71046203f2069c0b3076e29c4069834f0d020062069c0b3076e29c40698019047e29e4040897d091e279c45784430c46162211fcd3d1501034e05983b714e20b2c07e800b153e1b8c31091a3051a08fc25580d314f2116c3dc40d38102123c366833b200a034a11fc23f0cf1052611093df02910e1e37f81ea86670f8422842bda0260af427b41e787c22cb415c81cb9f563b1c2d18fa680bf18ec02f859d0dc2135c36581e70776072c73e8aaa8397135c2ce846304ba072c1998b2f070e1b2c198808109f64d6c3d78a7f147d135e31d805f0dc2166c8ae44d58aa2137491a810701b60c6c1508266857b0af42a844d389a633cc15c8f9c89a70c4415a8cf48147028c71340a997f22f34054904489a3020408e44cf810226a2266c24909ed13261a38e4313bd131619e92631c7a4d92260c13516cd02a60548bcc897f09f44ef44bda42e02ba259cf9305aa3e52257c9710526258a253c8a91201061600582170309129657a82f312e5128e00c804504ba066400744a1810225dc4ed929513050a764ed898308aa3bdc01440d581663d7c4ec80d51485081e89582070539127e7d08cf905aa3ea21dcc081077111762cc8154882731cc2cc8bc8818b03145798c2910f23152062cb8912e2026c0628ce308030e3443c85511b3d03160628971055f4cd405940d18aba0344247429184160dba0c8c2cb0d3e042c06380c9080248220c0c2af05c901b6036810f803642c2036c06d082602ba036c4dd0726475495d810f0b3201b2087c6e5030249d2036c3ff00062c0414886fc803f015c4ce801f00ae26744ec8901080e0bcc0368ddd022501b61c982cb04da496c057405792020e4c02b81850b3201b202bc9d91202276c02b90b71305015e1c9807103220e4c03889db00ae25dc1ea810e80db26a44808393030a0b2c657806d1306006c6e9406d92020e4c0c282cb08ba01b44ec40cd92020e4c0c284a10b82127c00180cd0e0112860468901072606144ec849f094202bc85a8e6e89430b2c657861b25261694165449f92020e4c2cc8184834726a44db855f034615ea24ec9a9055f0f8c2bd4145930600a42e0814482d308c41068e3902d20aba1d2ca31013a0e9465a44878b860512241c13514f10a3e1a3820d076e042c1478a7888ff32bc22e44758dca356a0c4c1890225119e1738bf508bf48544a740b187c602c2065c0cb115d02b632c80ac88b3313490a8af487733c4c4ec4189831227620c8c3b90322276a22ac977079e260a229c28b0d99113e05689d8861f0c3c17344498102260a223c081136d10ce04089008607241c5218303146110c64b1929102250c3e18789b688432b847ef82e6860727d41818a0c883f21e4356441b8b8628c220acc4d0a6230b21f0c3e11f5d104e341808c881f188494983da8807475405743ff80061bfa1fac4b1015d0e96483809b14190d6e1ad86f2873f48840118431152d07a60f4890e870342c44878db914e107a604d8a7083333e9416a8fac818b0ecc54f40a398f60b54714401b83d2167400d81350102166405183b3102225f4384809d018a01bc066c3c10199031606282cb0bc2) (q (ReplayFast.packedGroup 6 0x3be450d80cd14f20fb444b40cda0da0132044c08126ca0bfa026c0cd009a02049b2904505cd013606580cd011201340708081056d038602880e107921be42e0808b810200a2026c0af01161a14026408b99822a82026c135068e022c1e483d1106a4a2494183252636277c35d804d0cde10ac387835f0e961dbc8fe86b7238a229c379410f85ee075c208408ba22e1bd2044c081019a02bc06583b7011602241f28937133a04d426440898102032c1db80cd015e043c059808913b60adc09b4089822a02241854115821225ca044c08908861a143698e4720ca1bcc25585c104de05dc25491c4821f020406680af0196043c0658115025e04de01489b703f21704369835a825f0edc09a90450992253a08acbf91916276a087c659008903360578bcd0196308406683b705ca382c4a2408b819602bc0458bcd05ca308406683b708322512066ca79010202661728a4f1351022e05780cd0d0a043c0458835010225f4944848318e64a0c19286bd064604bc4ef804d08960d54355876d0399022e08a80cd015e0edc04588430da6117a045c115015e03343428ccd021e0f4404081a3076e137404581770132157c09f91c48133026475a8135025f15fc1a186bb267902663f388f9238a0d1c2bf83252636277c04c91fd08960f9a045c3c1076e022c47c8907097e334a045c3c105e6022c13e83b1063a4a2208ac2e70abe0602087c0cd021e3304224410f815e0e4c1e488430da602040d240cd815e2bd40668aa11a9e25cc66084d0819b2bd41db897305e6026c182827d019a291463f83b513b50336198921507820ed41d88d5713b502b605680b2803f020400f80cd016503de05783c323d23f8c93182ef242a012413e90e5261603da070c08112f9032e0878081001604545e689a9019625141db80e08197045404089a90cc602cc06592ae822b032c0408115205226da08ac0cb2505043e0878a530102260c66082e4821f02044c180cb076e198c48c92af0165032e08780cb05c9043e065810f0102251422689a8821f020400583b70632032c5e680e1949e29e2065c663022e02ca05cc1db01f9022609a8870805b092430d863d005a1332037c24923a901b68538483068d001e065806f000e01b405c808101120e4c005899d13520c642af857d1a7a26540598169026d032e00380b900da0224065800310d9032e5b384c1208902e6005806d00de02044ec8c77216102260378081025e01b6003806f0016020404489b716d62fd4036813f129e46ec25580b901661dcc94881f504fa00648b180ae817307a422d40898112158c00385c324ca01ba036c3bb00d9022603683bb011201bc00385f5001602e449b8971067642c205cc06f0112002c00385f50172032c427819b10f217fa065c06f000e17d400582a7237e05dc0cb843f0b8221e42fe40b9891e36cc03680070bea002c20040b18f5e0942044c081000e17d400589d9133a02c42478319067602240d091bb02ee12ac12840b18102002c003899d1d5e2762036c00700da02e4040814500de0c8400380b9016201b41a1812b01960b9c40e8eaf0b82123c2398451088605e2065c0070172248c03640b9800e17d400588790229004e248801281630204003806d017226744d4849d01620f8c2ae834908ae1ee205cc0070bea01b40058879017202bc06580e112460b92070c3e32505032e5b380cb0306023205cc06f064202e42608342819702cc2658f1c8173001c036806f0512001c005806d09961ee489e866880db001c005828d1711001e003800b010230a403789d908ba42c2003c007015e01bc03680b90166032c16584b120ca1a0c00c8d830b8205f42d440cb81022674065806e817301bc04080b9133a032e8588599098102e6057808d1d4a0b2a036cb77000e02bc00583e10166196400c8683021d00960898d7f12c5007e0058081003e260a003c06d0102001c089802515c201bc858812b017202cc065930b04fa3f8c07040cb8032032c457848f1a9502e6012800b0c36001c0378081022642c40368ae111c62ddc998823f0292123c76f9249017101b60378081000e044c190802500da00645f186d70ac61fe40ae80b2821f21e4353406d80de2b848d1930b0c9a09f49cf8fe304a628c2003c025000e01b4340813880db001c040831900320b2c037806d016622bc2cc84ca80db1664657815c804b0eec003c06f00da05540878963055e01b40aa810f12c62ddc00580250032061c1a08ce30136001c0a48be30936154443c84911b61001e4b18b7701364cc4003418780da05540878be300da05540c3806e821f043c03741558102044c00d82cb010201bc044817d034101b603680810016260c48080d387e63f92036c06d01a62b82070c6811461034e4b182f30016107a05cc475146101b605c806f01a601b455e40d38172034c179934700de0e4c853932d041a03ac0c88a0c81a701bc49b806d80da072435340b980de0e4c04080b304da18ba037c0e1076601bc83680b880df074403782cb01c20ecc005828f01c208541d980d300324c94159815481a7074429880d3030602ba0e8c0e10766083a069c06f059603841d980d303a2002c6ee834f0166186c118934723aa083411984ab04420a9499b82f303ba11d414d40b9841e01bc165808101a6002c614896301ea0b4405c42158102) (ReplayFast.packedGroup 6 0x1433591a30956092408c856300e2169420780f708350016003800b000639f405980810632015c05780050c1e083403890b1025618c422180610b120af448e86c71d7101c654f80fd01720c9a00fc00700160204011801f12f9015e1db80230102001c001800b016601c436786e30032015c2cc8099061e10c42488ef481331b040c6405780e21b0c02b40718166000c03885990b0602642178003000e13dc247800b26920eac37e40998d8e002c0408023061e4a4c001848f0046020400580d108420f6c089810912c501c60058007000602cc2cc80571cfa01c46fb858905fa0ce422186cd0c420d82038c587027605044358651066e092a02bc023000616640058081016602bc46984430b1204ac83680f501aa0a4c2ff803b1fca3aac10b89828047008c32c83b30166020402b800700060eec005809d1ebe16640c280570776258c00584af0fce01c405784070bfe026435681d903a61a1c052c2cd067d0276059830100e3015c1dd8023029a2c1a02bc0030b3202ac03880a500ae2f8c1148bf880af01c41ae8057016230b404e8c4c816302ac052807100ae02c451883d51a0502c61ae85f90526242c52140a580e20d741d98057153e03f404ec2930bf101c61d980ab00ae008c04080030776027400680af00e20e74052844308d2234c05940a580060034057848f08e604ac1a2813b041a02c469284ab0166419410b8308813b0eec02b802310f204bc32c80a4802b123c108931d00290036006809c8267000c054812f0d0a1bcc2e0835d004e084404d8e9a8263394c09f84ec825f31345fa8e53185103fe25580e1809602ba06fc0b3042e11ac0c484a6814b020405980df015604bc07f80e1014a2672097c0810166044c5188d7d12c5038607080ff9ca6253a070c0b3043a27a206fc057171a25cc20a82f081570ecc05540cd9dca253a055c057015621e41be80ab00461b9c02b8003019a123c2a880df042200a400a931d015e4e8414240df8006008c1be80cd0dce094c9758335031639b421f40cd80ae02ac1be85510159032e7f780ae8123123c5958091234e10fa056c35d03d63eca055c0230cb20eec0598057015625cc4a78963095e394a055c0570006020477281ba81532e345b58e5316ed01be2478eea80af1974011c019004602bc044806f00160eec0548973129e015c4b140a98152198c03740a9810202cc011808900de002c00c80a92522276a054c0af0166000c005807f0d1e1bcc9db82ab219101be1d9808900460064040800300de001c1dd8669028611a49e5812b028205ac1068651086e12ac1f580a903760e741a240a9815e184c07f866e813312bc353406f871a0224011806f0cd2000c23493cb057a09c4251406f8112008c022838d0265008e001859900de000c04c83bb076609a4005866301661a8c01184970032020404e835d03d602a41be8fab092226dc94887e28153000c037809900160eec1d98269013a08bc00c849103d60d740118497071a3eaa04ec48f04920054046409980de000c0ea8668811b092410840898b32000a037c0030b32001c03788790aa2008c24b838d003202242488fa881132fe46988bf480df198c05980190c1a0eec12d40238c4e19e41dd8003071a16642638007044207ac1ae847b004600640558fab1b42124409f406d815e0a041ae81eb1fae1bcc2588b8c80af1a3c3a74027804e258a014c0d7207d009e2e4894e800700a403680270d460204001800700ae01bc4be400380060ecc0368081135226dc2af80270d4600a44be80890166015c6fc899c811300a4040806d12fa009c351807113b6000c0bf89770daa0f5437a839703c5012e344804a80db01b4037c3b3000501b60368a79090604f2036c32100da0d0c001801b266101b6036832101124a240374089867a02a2037c02701422e62036c003077601bc0468089000e0c84920806d049202ba046c33d128a2654822894e81130f0401386a3000e01bc2fa8e7d06b2080400182030b820e340ce92a5084901be23f835880db0c848a6924104fa02bc8b1915503e60062013c0810006009c1dd8663016601b44d48945042e167c00d83b3109e29e2036c0270cc609fc059404d81023d7a014c3bb0007032c00180279792089463b904517e9000e0018027123200a4172804d25063784639844313d602ca013c029067a000c9b290b12005000e014811b00da009c00188650815009e0138029179a0edc4a28109015901b601382f3076e2512013c029067a29e48588027013a0f0c0f79248804f00a419e8a7901322f3403682f3009a0d4c0038003216204c409690a7064222cc3408b9900321b5c0138caf0aca0b2c03780090166105c1e08409077a1ffc43a40278d7e1fe4013406d88164cb466b83c114360024661847f059500a626784490102013401485c1033e01b44db855f011a0cba036c31912020bcc01485c113b64a7494a801912ee18843738c81216e06540cd897d24a60ab4246823504fa19fa026c08100da26a44db9045009a0224040806d13520c644db855f120200a42e080cc811b02040ed808c819b020471e8c81011b044c0ca85a7059501b6057806d0c1e02cc309808c80db013405780890006046c0668009082e076c71e83c10822251417487ff076e19c453c806d04fa0e5406f40cd823601341658caf1732))) (q (ReplayFast.packedGroup 6 0x340448025016606c410e834f0c6218dc00c86b3009a19741e486f701be009a00ac00501020474012800d0166005432e8019069e2e345278a70802b022400680050166000c43c80a9043a0d3c46984e7003202bc2558014804b008c002806b001b00340028023004a00ec173859315e900ee01d80810096022400280b3019a01844b98d3912c501860408445009500ee00283b7007601840378bf907922a02037c005076e018401d8089004a01bc616928d154101be1e48d3901f901860448005004a0d74006802305ce3db457a403b876e020402580250112018403740258102000c0028025076e012c24780b300763c4c4b9403b800600941db804b091e0224059807100763464789894e807702cc0018089091e008c01283b7009601c4789803a80e3000c78989628097022400280230226276c4c18d39136d009604480250102012a012c005004602240128af5185a40e4002802517f20224616802300aa2a8447d8af501160a8403886a3078e0f142fd8cd718aa171c186834a804b008c044802501fa432452980b90bf5009601180050006123c04480b3004a0f047c783c907b20f5c42282e715c20234057824904a2464c33c838323b5023636983210c1e394c85390b10d7e0c341768213043204b42b283ae804b008c04480250da60b9c81c8be2804b00940bb924e811701c40598003091e008c789816e80e30cf401183bf0542008c00280890116018403883c901ce30b402a832680c3103403080b88117008c04c82e680e700141db806f054201cc087808d0ac6022c2d2926509562a8449980e11c8d02365fc8a4f1501022e0dc80b3000a3b8c10985630b9e174447d8aa102fa33841e280a50b5612d445f4073800a0edc03780611542340c540406f800a008c1738af521b6294a025c005004607ea006c08100460014006804b00d72bd455e802305ce02241bf8ae08097012c002811d00d601bc0028a4f0cba09ca037c04b00d60edc0588a8080d7001402583b7016601bc040811d00d62a8454f8a8102221b4c4f380730dea31d40a78119003101ce059810f07a20f4c04582530c7e0e0c00081f7062a0d42035c00500d6293c5fc8061062a0c5c052406f804600141db82e715ea2bcc52980a100af0224570404b801a02cc011806f00ae01cc02580811dca260a025c0810166023404d82170212104c02580c5015d026e1e48023078211544be8e0f089d023600280b3189a04544ed40738046001402b806f078202cc48c8073129e25cc4b883d107a60f3c4838331010224046c9808b80d600642458489013901be0068005016601bc5c68973009a0874045404d800a25cc02680b2811702cc25e808b0032183431a408ba34612ac6b5406f801a01bc01180b30006022c1738abd0da6340c04d86f70b82087410884ab09d5022e0019039011616645f1408b8166000c3698d030dee123c2e08f13011501be0118003123240e4028c59912c5013610b80508097000c5c48bf51cd2123c1dc400d8166000c006804b0156023404f80af01a23c345fa804d044a340c03740d1800a008c22c409f811a008c00280b301a22bd45fc8273189a027c040838a81a3008c00180d105ce48545fa40d18da6340c24286f6811b0014001894f12e61b4c68186f70dea170404683088157003402bc0b301a2197400c849111ae085c223404b801a012c18880ab01a202cc4698057015d02ae02583110a0a003403580b30046001446980af0c62184406a891912e625c41e883d3015503560598057915e006401180051dca02044ed811908a9012e025800d0166015c77280d1929e02c6248828680af02040018023130631542cc811280970034059804b12e23b94112404b81660034011804b052e001403580571232253c4b983d107a60c54055c09d0865015e01180050166015c6988e450d4e3b9400c80af0de204642504057804600147f28af4809702cc46980af0c6218dc0268023000a1ab425286b90d4e1bc402584ab0b4a0922006c005076e01ac00680ab15020c540408057023902ae0068005000602cc040811d015619a444b821f015e234c0c990b0815700140558081023a197401180190922293c17340ab801a0014268800500462bd4030c1ef08190036011800500d6020408e800d00c22bd45fc8273062a0c5c32e80a5878a0f1c00280b3004602740734061801a0014001802307920b9c24880190cba039c050859915c10036002800300460edc040811d00d602cc5298a8115420f442488315062e0f4c00c8061015e027454f872d234603f400684ab1fbd027677182130432043c19283ae80c300141db8a810922006455080b311a60c4432e8e45153d015e00283b715422a041508d03000a2a840018a810da6008c52980b300ae023410880af09563aac8da86f70816103410985d31031015e0028aa115021b4c77b402580063bdc21f4005801619a402b800b010202cc011800505ce26dc5408bf5004a2c1c4a78895015d00960018007150223140118081136e0b9c77190b1041a04ac6fb808900c22f8c1318aab0ca5001602b8003000a2c1c0578599010202cc012802300ae007c059809d052635fc01d85fe813b020400582c6800b0224150800b000a0266011884515e62b8414985f90d5a1a9c2ff85cb0b8e03bc0524005800e020418c80570016) (q (ReplayFast.packedGroup 6 0x4d402685ff0011013e01d816b02e231ec001804f0076181c002816b020a15642a8865f009a01f416a83bb1c5e09a4170404f8076041430380050ab214640e788cc8077000c333805700fa15449a4803b09de013c82883bb084a090491a918704d209bc001865f01020134375866525c62a6c9ab828b00c5013e0018551007639f427a93490dc2013c31c846d0d9a016c093818a809f013454d818b009d016e040804d009e18e41838a3e809f02040268a9b26b628fa01dc551007604042ac80db0776088a01dc0030cbe013c28c847b0075013e001808d00fa013c37088d1020e0982027c3bb0aa2012c046934900fa13f446884ab0a2e013c063810721de0f04202805b0492081c037827b05461f640ba812b0122022c4a590ad12bd024602a90b11221022e71f8d7312d501be1dd8081009a2894240808a80b701f420284ab07760204048930100de025c008805a812f0eec04081ff1062022a037c3bb00fa013413d82a30fb236340ba812b012e226c037895a812f01346e9894681231b1c21e884700b502369a48eb701f600ec7ff8519230e006600c826e809f063c02782492065022e6aa88ed05aa4ad2044cd6104f501fe7938f2505aa331a03ec0030cca01fc026800b00fa0ecc53b83bb1286015499a828280ff046c02a407d80e20a4c00186dd1a6501e61248341007501ce36c86830c26124a038c0030b3a0ecc07e804d0012330402a406f80060134004865f006a2572036c6d10da6107202ac0030cbe0152035c5c302a50186248928a80ab000c02a80610cca000c2ce808102261b7400589cb052634ca030c00500aa020402b8113009626c44e589c9120a273a02bc59d00050156002800301021674089805504fe000c040804d133e0a4c3758e531a6626aa02ac081009a269c08b90291369014663d82b91c5101362cd80028097199400140459612000a01dce630aa1006600c832a805b3ffc8ab82ba804f125c15d4025a6ae0aea011d193231605d200fd34914fe508200ccb2d05aa072a00bca1f17ca22e45f040158dfa0e1c8969182801b28cc61a89c91862021c57140078cbe000a002c6670007000c2cc8023001a001c37783b70006001404a884b118a469c41c8d230421001604080050cc60054002800d0006005c03c80190b0e089c68f401990f2154400c8443003e003400386ef023a008c1db80030152139c25582110b8217e45708a4f01f9007e01180070dde38540f58e4f015a05cc78c907104a90066002800300f2001c37784732266042c738821b00d9005e006822d0009005600680070dde001400181bd010204ac00f811c800f00140068015011230b400c8006802b17d4002800d002a005c00cc22d0845005e0038b8c802b008c2fa84dd08ca001c02a85fe801b0204011800d0006005400b8af30b32008c1738ae10526449a00ac00d0046006457a80050006005455e8469130611cc165812b003f36d421140198046003400a8abd002e2bcc48c8005000611a44c182e70032123c016847302ce02bc095930d0d0a390c1a340199266391c07f8d0a802b0014331800d004624640118af309ba001c57a82e700ae00149d98169015d00360448017002a21e400a8003001a123c0038023000a009400c8619004e052476f8091048e0a74097801f010e0c0a013c015000e009c057803b0da604ca013c027129d00ee00a800712e630b471e8c4c804b0054003800d0046000c31f807f004a02bc02286130cde12ac10885c11bda1bcc02a85fc804b00540038025136e2764089890513b500960628d31003f001c7f28972802b003400b80050006123c8ef812b0112108c10683471202276471e8112801b0054003801f000a003400c807f002e00945fa8c4d1a16174437984ab23aa086a012c019000e21cc012402797c638f45fa400d802a007c006802701a62762013c6550009003631f8015003e001c0068005004e2fe45b583a9144607042ae803b0b4a3fbc25591a3015d00ee0118015000e2fe400f80050cc6119c1718bf4804f001c00280270ba22e3433180eb1899009e2b180070b4a12ac0138e47171a468c06540278956001c00291d5015e440c32a83e4803f001c002894f126e25cc2b185d10b4a3fbc2558402802b005c00a8003129e32e402840178cc6001200ac01500062fd465c859918510056002800308d200541068d250216006475080ae802b0bcc002800305623f9404b85251eb90036006801512e6243c4808017000d00560028663001a005400f89db189a005c012c0eb1719007e003801f001a005400bc321000a000c1a193bf214d0056002800315422a044be800b000e158c54f9215078200542558fdd0b821c0466187430d86279c00c816719550056002800307361e0a006c0050dde003454086d30ac6174437985a509564754331814e801b008c00283c91a46198c2334005800a005c05980890102005400688d3015e047445780190cba01cc207400d802e00141db8015001a0094059821d16d62e346918a70802f02040068089000a00541ae81eb004a02cc0d8821d069e18dc00c804d252a01f432e82530aa221e47af8f5b09da005c3564015811200340598003091e00541db80810362087431b804d004e01c408940278166087400684650261005604080150006123c059802712fa3c4c4874027802a) (ReplayFast.packedGroup 6 0xea066c5c300c5017e2ac92351415017602e8a9b028d007e066811701a5004e009801e802b004c00a400d80260032001c05f0005044600983ac821f004c26a410b9962000a084c0130249041617c800282072a44001410185ea000a07fc013065103ce00980f281fb004c53f40f79572000a07ac01304b103ae0098cfe81cf004c9ff40e5a7a2000a070c0132465037e0098f5281ab004c66c40d38026278a068c01313c903360098a828197004c66d40c79ce6000a062cd8f000502fe62e80028177004c82040b9a06a000a05ac013077d02ce375800281631b8400140af8dba000a056c01315c902ae00982e68153004c17240a7802607b2052c01315cd02860098ade813f004c18d409d80260fea04dc01315c5026600989f0812f1bb4001409180262baa021cbef0b8a2f7201fc013270900de009827f15c500ae00180810b3600ac04880370cce00fc24f8665115a4d5c96b82c100bd00fe138802a806f00ac9648003012e3e0401f803700020b24015859b0cbe1ddc24c91571f4214047d9804107d206dc0d68042812300ac1388003012e0244015859b01021bac32f866509320aec11c93571be64b5c1db934a812f09ac01540918026000c28080d901b600ac2cd80811f0202447cb8ceb07f61b74332865f04e2292c15d9357076e4bd2048c03f006e0004164806901220dc41b6871906ae3a4c0b2815f02c633e471592431e0502460da81ab00873a4c0b18f02807f1e0407781711e0500de12e802b8006199c001859b012e197c332802b1eee026c7da402b8006004c01b823b01323ca467c803f04f602447d781f10b3a3ea421680431e06058c0b581031d2638ac9bb802b1f2d026613b809881373e84053808a8133000c0b28e9302da38ac0868f29009205c478181a901223ebc01b81f100d23e0416480ef0cbe05ec7d49157092e3ed46b68427075d025e00180911f5e3ca401b81f10dba197c5258fa9012e05940b6817104ee3a4c7158f031f0206a4024810d01de0b240bd40978006004c36e865f14963ca401b81f10476167467c827b007e010c7818103157207b2021ccf91f5203a402180768123404c7d48f29006e07c411d80911f0209ec0b281711d263c0c0d480ef07fa3ed2048c00320263ea4332827719f20aec6948d9f2292010e38c907700863ed201bc00104ca000c794859b19f20194375825f0cbe19947c0878126421c6438d87970e4e02447d482bb153611c49ab84dd0f62367c04780591a5200dc0e18faf084e10d428584b9012e3f8414240978cd6093c246829f050902468098205092a3ed47d7824f02960d8c16691ad1d2606d47cb408d8b0a13fa045c053022e2f1a03ec265000101c61498b8a80df000c37680e519620b5477f40638102044c026811b004500ee0728002804f000c9e8849101c9008e01180570076004c01380088077004c00180630016020417280570012076c02a804b050600ec4d38a19063e0e4432f806e80c7004c02b800905ca016e0ed8003064e199c5e540558006167400980030cce0b9400481db00aa016c03183271795018e00180090cce02043328283076e00ec4a18ee5134d016e009800300aa0b9400481db0cce0e14040805b00c6269c5e583210cca197c5da806fa7a209145de8ed91e020d3c7a99233157205c44e98cf504ce366a031c013065a0b9202dca7b007629da02ac0090046004c013cd3905c9008e00180230b3a0022011c0231736004c01382e503b600ee001829314b5009e0118b9700162e6a011c013000a0b940ed80bb172d006e00982e5172e283c043899e8027000c1c780050026008c08b8027003601540258c7f146d009e0098023022e01c4013804d00fa0204025891b208a2fba011c00300e20eec026807d0046009c4a3803b000e01f40268bc125220152013c293000e009c1754023809a00141dd800700b60152009c3bb000a013400380550046004c02dcbbd1286012c9488bb4802701340118071000e01f41498013083a34c45cd401380e20a4c011804d00fa001c0138013178100ee33281be804f0a4c7294023a506015200dc3b30076009c04680230776006c781805b0e2e4a0202dcf0324a205d200dc00300360ecc01d80230cce1b8402b800703ca05c40f0802d093e125c23d849508724704199401b8776000c1d9803b004619940269357011a006c333807d00aa020497a8f2900b6022c10b806f1ca6246a02dc08d026a0152011c003011a006c333829300b6018c01181cf1a31008e0018027011a006c14980970766199402680911536008c9ab808107764bd416e8313016a2bba048c08d00360a4c04b809109a5025e001808d0036199c031805b0b921b4c0b88d6904f10246001808d0036199c149806300b60ecc370800708fa455c24b847b093210e421d80d92382164c126408d804e0ecc01d84071c56023471382b518f605c40b282771bc6370470c8e2f0352019c05f408d80060ecc01d80271c561994003804d1eee11c402880850f0e0eec1cf402780060ecc01d86650102013486a8861000e020402690d502da009a045c9431272251c050890c80ff3c942218cc700fe0ad49898f2880df0154026847880c701f402a804d026a2f2a02dc04d00aa04d45cb401b8036015402681350011013e7158e2d22ae014201dc04f0076181c0e7852500aa)))) (q (q (ReplayFast.packedGroup 6 0x66c64f8c5f00b2457419891c0802f012c070804d0102017200ac00f001202c40b28015003e02ea00ac165002e0022009c009000a3a747ff802b234e00a406e911102c205640e392a704ca00241a98cfd196633c46498c9f0a1203c416c846e801f004c138801319f633f4025825d04d6339400a800900020b2403480b1066a33f467d851506a605640b18cb301de06b41bb834d0f32003c8098f77092e12549898cf719e6109c198802b09be12dc13a8b28802700240028353002609dc6638cfb19fa097c28a800100d207c416b82430ec61d8480c802102c632cc0d6836d01e2038c0158c5f047a0afc04f4021801202c41a98c9324fa17bc1b79079091a0b7c0658c9e802700241a9801319fa3e147db8f2d02ca05b474a8e2f16ca1d148338b3700f9004e025800901620d4c0098cfb04f6339428a82cd002a058c1b383691966125467880ef035a29ac204836b0efe0f7a00ac005009a324c00a8cf3011619ac010849913aa2522010c00919e606dc033851506a60aec67a85510852163c26e81510e7e1d043cc88f70972317c99d8cf6802b06dc03382cd0a2a00241a98f7708e233d42c781510e8223dc1b68c5f09ea1e02009c0130e2e0a84042817102ca0024058800506a60994000927d0bde0dbc16b848d01fe018c2ac885700563294709830d05264082009c17102da05940258005009a004c15082a3004200ac01280930106059400480b10045004e0428083009600240588005009a004c00a80270aa208f4468915d0f0e0edc05e8e1e804f05c40b68005009a00ac04680258102047c02d800900aa28fc09a80f318f10056049817102da020c0b280090162001402680150042008e01187cb06f63a2a011c00901620134198915d09fd008600480b1000a08f49a4801b003f0cc413283748037002405880f52601004e0b8816d0096001402682c30026005200bc265254d00562388551002a00ac069811a80270204161817102ca012c00480050026036c127823d0932000493e802b1faa19ec013883d00a5004e042817102da020c0b28009000a013400984f9002a022c33d867d23b604a42619106802b389c6cc819b1dfd004e002804d0f0e15c4029827f178d00460cd8d9a801b008413a8450801300140598009000e005c00d8057009a057c0258011001a4d2411e80130246048454d86cd20620edc04e80150232007c0684015802a01e2006c0090096001c00b801b009a020415d8a9b18a24a6c05f8025083a008c00640258012012c0268007002e006c01582bb1536058c628803b004a000402b92990bee018a008c04b0062012c0048007002e009402b804d00360204019827b02b600449a48df3057500c60048007002e006c02b804d01ce00fc0ad923515360aea012c0070012081402b804d0036012c018815b01ae4d2401282568063012c1028057009a006c0188a9b04ae08f415d40338102012c512827a8043079c126401b82ca002200bc497093200cc06c815a8013012c02b800700420024002801b0dde107400b80ab006a2fac510868905260f3c01581111f3500d601a841c802f005c055401b80ae00840028009000e01b400d8037022a071408e88b9183500de00d85c900c207144d98a328037006c01b81c5013500de48281c50149006e0e280a08013001401086ef009a015c0548009000e01b4040801b010e17244828d151431009e03483111d1e3c046cd8f7f1e4e06a4272804705920aa43ae82db21050086026802100ae009c01b800b008200ac9a4804987560312020c04100d5008601b80af0016015c024802b269208f401080ea80bb01740ba402180ae00dc0058049005601cc11e8007015e02041db80fd013e05d402e8079245e051c24080210111012602b8027009201ae004827f17b90126013803700ae0106149800b01020f745cb80b717d5009e01b800701ca01ac248800b00ae02047478067009a01c401381a9009215449a4807302ea33d4095805d01d23e7427c8041008a01dc7bf871d01220eac03c8fad00f61a4482281fd17650246062803680e7002c0d980c4809301ac2488037000e03947478071004e06a402b804d00ce002c040802b01e201cc041826504ee09c40b680011efe3c9c71481f10592012408680911f3a026414b82950505026616481f107120ebc3b882ed05b6044c60d8ee505f502469ab8a9b0f0e2bec2138c251f4d01ce026808102ea017415d4071809a00dc00380e50016015c0b880710aa20e62038c04d02e200dc00380e500d6124467a80f7015e002c02b808109ba03f406f80e102120aec4e993571b363584133827b05424b5a02dc0630aa201c40154037806e2fbc026827f173500de02680371476071450e403780ae00dc031805b18fe02044e7804d135607144dc406b800e01cc20e806b146601340e28a1680e702044e4804d04fe2692035c04d004631fc5d8402380d6045c011406ba052008a01bc0ab013200dc0838090806f001c035804d006e02a2035c057009a002c05481c5014202940358293005640a4221807900e602b203cc00b00f2154204cc099020f01340e280a8813f041c04f411d84fe28b208dc931052624d208cc4b319e1006e00d8b9a810f02a450b8bc103be021c5de411584fe305a085cfad01163e72069c3e308ca0022068c0d1115e034a01dc10b0572) (q (ReplayFast.packedGroup 5 0x46007801d005e012c0268476801f001402b800b001e023c04a80c1019e13e42ac802b1dba222c149888e801f00140828009000a00341fc8057001e0aec02480130012003c15d801501f6001402b80450016154400683f100f20314008800500120fdc1f880b109fa0b0c11a93a08027002400782bb002a03ec064800500ae01140058551001a0fdc1f883f90162097419a8017230601e483a80130456082427e401380120014009800c802f03140024015800e003c0028057001600b4062401387e2004604080b4801f00340b28005001202c4041808504ca082c93e85ef06ea031c22080d4801b02e4002c057000e003c006801100560ae40098f771f5a003c03a804b009a003400880131eee020400a85c1000a00e401e847721aa013a002c00f0012012c006801100263ddc00a81eb00561424026847109ba0ae474780ed056a00141a9807721fa1c64763879701863e9c25d866b11a6014a00ac02b0a12002415c8e8f01da01341a98fab036e005400b90fd07d23b1c16980f31ec1005e0158075010200e401e847721aa014200ac02b0a1203b415c8009254e3e5412e82d9035e3c9a009c02b01da0ad4004807501620aec7468499092a455c2808fa506623e8c07f81b7254e3e4c12e82d9035e01fa008c00d0012003c03a804b016200149899349230200440cc801500264cec00c918706620e8c1b9401594a2019403a810f22921c6438e873d01fa01bc00a8e8f1f563dfc0db807a802b00241a982d51f463a342c78f8c8027366416a8d9a80231544026844326ae13d427780111a82366c0049349230236840db83530026163c630879a8023154427784f509ba4d2411e8009021e099c00182a105460a6400d86790742476a006c009001e01d4025800502b2057c0b1800d262615448c084dd002a110c27a84ef104e2d7c38c87970022004c087826700060a841518a3f04f60e9c3e540138aa213740098da11b3a10b479084b9019a234c02140119c5200447804015801a0024002855109ba05648c0931302c6057c0ab800f00ea012c026806f0146490c38c87970336004c00a810b1f3a366c335933b224a3e9a00ac4dd00ea0b546cc933b1f3e006497c8f2080271404528855901f6368a006c16302be003c03a8009016200ac15a80ed001a0aec7138eff093212548ab92430a020d9c70e8fa30e3a00041bc8f92801b003c01582b902c6057c004815702b201d4025804d01623ddc238803b00a21374921819b0e32366c3cb805909e611dc0e1915d1f4e109c1988503096e07ac006400f801202c4002804d001e3a7400980d9002a00b4025801702be058c63d8cb3032a) (ReplayFast.packedGroup 3 0x3c026935708e2015c00580b104ca0d8c8ae91150ef60164062918302ea400400b823509f5005e00480b10d9a0944124862a8003013400280170a36003c00480b907e2031c238800104d202f42304001800a0024003804d00ae005c28d802b001e02e41f8850101b2032400a93570162215400e83631c3a000400d80a70031006e078801a803b001400b8201001e013454d80090162457488a82c508a5006e034800906a6007400d81a70352395200ec00906a63a0475e8f6705ae11ba00dc2cf2141006600483531cca3bc48948ea8802b003c0268a9b000a002408080b907e2062a009c0050012059413280850521))) (q (ReplayFast.packedGroup 2 0x2c40018e2502be000400a8011046e040c06e80f9147d000e00480170bde001400683f9001e001c7bb8001002a0134238801100ae002c009801904a2460c0f384f50006017a00cc0110002004c00b800500120034105800f009a2a6c9ab80b1165e41a413d823702e9005e0028009001a0fe40038001002a) (q (ReplayFast.packedGroup 1 0x413d836722ba01640b18a3e800b001400480b100060054007804d15364d5c008805717ee2cbc365836504a20e1c05f400782ca000a000c0050012) (ReplayFast.packedGroup 0 0x4b804b000a001c007800302be005402680090162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38652 : (runProg 6 (evenMask 217) (s38652,get4 s38652 0) p38652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h58 h61 h64 h76 h78 h84 h94 h100 h107 h108 h116 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s38652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4279 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z5449 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1603,Z5820,Z1603,Z1603⟩,⟨(R u108 Z2485 108),Z7095,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u84 Z179 84),Z4514,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1038,(R (R Z5557 u60 60) u107 107),Z1038,Z1038⟩,⟨Z1768,Z6742,Z1768,Z1768⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7228 u28 28),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5206 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5659 u100 100),Z1212,Z1212⟩,⟨Z1977,Z6849,Z1977,Z1977⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7446 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z618,Z5344,Z618,Z618⟩,⟨Z1427,Z5742,Z1427,Z1427⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6970 u119 119),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3613,(R Z7692 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4361 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z5475 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u94 Z1644 94),Z5843,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2544 121),Z7123,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z292,Z4561,Z292,Z292⟩,⟨Z1076,(R Z5586 u60 60),Z1076,Z1076⟩,⟨Z1825,Z6771,Z1825,Z1825⟩,⟨Z2850,(R Z7271 u119 119),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z427 65),(R Z5250 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z5676 u100 100) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2021 71),Z6887,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,Z7517,Z3357,Z3357⟩⟩,⟨⟨(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),Z5374,(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z677 14) u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1475 94),Z5763,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2295,(R Z6998 u28 28),Z2295,Z2295⟩,⟨Z3689,(R Z7743 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4431,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R Z5504 u60 60),Z935,Z935⟩,⟨Z1706,(R Z5862 u60 60),Z1706,Z1706⟩,⟨Z2632,Z7152,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4614 u60 60) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1119 94),Z5610,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1899,(R Z6792 u119 119),Z1899,Z1899⟩,⟨(R u121 Z2955 121),Z7345,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z481 76),Z5272,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5694 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2055,(R Z6907 u28 28),Z2055,Z2055⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z740 71),(R Z5395 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z5782,Z1553,Z1553⟩,⟨Z2401,(R Z7043 u28 28),Z2401,Z2401⟩,⟨Z3866,Z7779,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,(R Z4484 u100 100),Z87,Z87⟩,⟨(R u84 Z1004 84),(R Z5527 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1735,Z6722,Z1735,Z1735⟩,⟨(R u116 Z2703 116),Z7189,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4667 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5636 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1928,Z6821,Z1928,Z1928⟩,⟨(R u121 Z3048 121),Z7402,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z578 76),Z5295,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1375,Z5712,Z1375,Z1375⟩,⟨(R u57 Z2089 57),Z6937,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3501,(R Z7645 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z790 76),(R Z5422 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1579,(R Z5799 u107 107),Z1579,Z1579⟩,⟨Z2435,Z7071,Z2435,Z2435⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4295,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5454,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1614,Z5827,Z1614,Z1614⟩,⟨(R (R Z2504 u110 110) u128 128),Z7100,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4526,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5564 u60 60),Z1049,Z1049⟩,⟨Z1779,Z6748,Z1779,Z1779⟩,⟨Z2830,Z7240,Z2830,Z2830⟩⟩,⟨⟨Z386,Z5221,Z386,Z386⟩,⟨(R u84 Z1219 84),(R Z5664 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),(R Z6855 u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3318,Z7456,Z3318,Z3318⟩⟩,⟨⟨Z644,(R (R Z5354 u100 100) u107 107),Z644,Z644⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5750 u60 60),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6977,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3641,(R Z7704 u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4383,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z5485,Z899,Z899⟩,⟨(R u1 Z1663 1),(R Z5850 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z7130 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4568,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1088,(R Z5590 u100 100),Z1088,Z1088⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z6776,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7297 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z5255 u100 100),Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5680 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2035,(R Z6891 u28 28),Z2035,Z2035⟩,⟨Z3375,(R Z7526 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z5380 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,Z5768,Z1484,Z1484⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7006,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3696,(R Z7749 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4463 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,Z5511,Z943,Z943⟩,⟨Z1715,(R Z5869 u60 60),Z1715,Z1715⟩,⟨(R (R Z2637 u52 52) u179 179),Z7158,(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5614,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1905,Z6797,Z1905,Z1905⟩,⟨(R u121 Z2962 121),(R Z7357 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,(R Z5279 u107 107),Z493,Z493⟩,⟨(R u94 Z1319 94),(R Z5698 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2070,Z6912,Z2070,Z2070⟩,⟨Z3443,(R Z7592 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z5403,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1557,(R Z5786 u60 60),Z1557,Z1557⟩,⟨Z2407,Z7048,Z2407,Z2407⟩,⟨(R Z3939 u107 107),(R Z7790 u119 119),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4491 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5531 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1755,Z6726,Z1755,Z1755⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7194,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4688 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5641 u60 60),Z1182,Z1182⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6831,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z3069 u107 107),(R Z7413 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u76 Z584 76),Z5303,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,(R Z5719 u107 107),Z1384,Z1384⟩,⟨(R u57 Z2100 57),Z6941,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3517,Z7652,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z803 76),(R Z5431 u100 100),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1585,(R Z5803 u107 107),Z1585,Z1585⟩,⟨(R Z2448 u107 107),Z7075,(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R Z4247 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4308 u60 60),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z871,Z5465,Z871,Z871⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5835 u60 60),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),Z7107,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4546 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1060,Z5572,Z1060,Z1060⟩,⟨Z1791,Z6753,Z1791,Z1791⟩,⟨Z2837,(R Z7251 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z396 1),Z5234,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1224,(R Z5668 u100 100),Z1224,Z1224⟩,⟨(R u7 Z1995 7),Z6866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,Z7465,Z3325,Z3325⟩⟩,⟨⟨(R Z650 u78 78),(R Z5358 u100 100),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5754 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2209,Z6985,Z2209,Z2209⟩,⟨Z3647,Z7718,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4408,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z5492 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),Z5854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7138,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),Z4579,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5594 u100 100),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z6782,Z1879,Z1879⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z7313,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u14 Z457 14),Z5261,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u121 Z1274 121),(R (R Z5685 u60 60) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,⟨Z3384,Z7534,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z5384 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z5774,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z7017,Z2334,Z2334⟩,⟨Z3756,(R (R Z7758 u28 28) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4471 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z5516,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1723,Z6714,Z1723,Z1723⟩,⟨(R u116 Z2649 116),(R Z7166 u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4644 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R Z5619 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1914,Z6809,Z1914,Z1914⟩,⟨(R u57 Z3029 57),Z7370,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z518 u12 12),Z5285,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1338 u122 122),(R Z5702 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2077 u100 100),(R Z6922 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3472,(R Z7604 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z761 14),(R Z5410 u60 60),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1562,(R Z5790 u107 107),Z1562,Z1562⟩,⟨Z2413,(R Z7058 u28 28),Z2413,Z2413⟩,⟨(R Z4205 u100 100),Z7803,(R Z4205 u100 100),(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4501 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5540 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1759 u100 100),Z6732,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7205 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4704 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,(R Z5648 u60 60),Z1196,Z1196⟩,⟨Z1954,(R Z6839 u28 28),Z1954,Z1954⟩,⟨Z3231,(R Z7424 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5310 u60 60),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1389,Z5732,Z1389,Z1389⟩,⟨(R u121 Z2119 121),Z6954,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3545,Z7660,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z5437,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1592,(R (R Z5809 u60 60) u107 107),Z1592,Z1592⟩,⟨(R Z2452 u107 107),(R Z7081 u119 119),(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,Z5470,Z884,Z884⟩,⟨Z1637,Z5839,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z7118 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4555 u107 107),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1072,(R Z5579 u60 60),Z1072,Z1072⟩,⟨(R (R Z1816 u100 100) u107 107),Z6759,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2842,Z7258,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R Z5245 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1228,(R (R Z5672 u100 100) u107 107),Z1228,Z1228⟩,⟨(R u71 Z2010 71),Z6875,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3351,Z7480,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z657 14),(R Z5362 u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5759 u60 60) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6993 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3663,(R Z7738 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z35,(R Z4416 u60 60),Z35,Z35⟩,⟨Z915,(R Z5497 u60 60),Z915,Z915⟩,⟨(R u65 Z1700 65),(R Z5858 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),Z7146,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4590 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1107 94),Z5598,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1894,Z6786,Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z7327,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5268 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),(R Z5689 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2049,Z6902,Z2049,Z2049⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),(R Z5389 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5778,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7039,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3823,Z7769,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4475 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R (R Z5523 u100 100) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1728,Z6718,Z1728,Z1728⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7181,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4662,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5626,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1922,Z6813,Z1922,Z1922⟩,⟨(R u57 Z3033 57),Z7398,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5290 u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5706 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2081 u100 100),Z6932,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3495,(R Z7622 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u14 Z773 14),(R Z5415 u60 60),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1569,(R (R Z5794 u60 60) u107 107),Z1569,Z1569⟩,⟨Z2426,Z7063,Z2426,Z2426⟩,⟨(R Z4218 u107 107),(R Z7847 u119 119),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4506 u60 60) u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5549 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1763,Z6737,Z1763,Z1763⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7217 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4724 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R Z5654 u100 100) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1973 u118 118),(R Z6843 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7437,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u14 Z602 14),(R Z5328 u100 100),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u84 Z1422 84),Z5738,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,Z6964,Z2136,Z2136⟩,⟨Z3550,(R Z7672 u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5445 u100 100) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1598,(R (R Z5816 u60 60) u107 107),Z1598,Z1598⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z7087,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5451 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1604,(R Z5821 u60 60),Z1604,Z1604⟩,⟨(R u108 Z2487 108),Z7096,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4516,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1041,(R Z5558 u107 107),Z1041,Z1041⟩,⟨Z1770,Z6743,Z1770,Z1770⟩,⟨Z2826,Z7230,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),Z5214,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z5660 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1981 7),Z6850,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z7448 u28 28),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z5350 u60 60),Z625,Z625⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5743,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u108 Z2164 108),(R Z6972 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3632,(R Z7694 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4364 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R (R Z5479 u60 60) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u94 Z1646 94),(R Z5845 u60 60),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2547 121),(R Z7127 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4563,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1077,(R Z5587 u100 100),Z1077,Z1077⟩,⟨Z1831,Z6772,Z1831,Z1831⟩,⟨Z2878,Z7278,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R Z5251 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z5677 u100 100) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2024 u119 119),Z6888,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3359,(R Z7522 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),Z5375,(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z678 14) u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1476 94),Z5765,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2310,(R (R Z7000 u28 28) u119 119),Z2310,Z2310⟩,⟨Z3690,(R Z7745 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4451,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z5506 u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,(R Z5864 u60 60),Z1712,Z1712⟩,⟨(R (R Z2634 u52 52) u179 179),Z7153,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4615 u60 60) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z5611,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1900,Z6794,Z1900,Z1900⟩,⟨(R u121 Z2956 121),(R Z7353 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z482 76),Z5274,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5695 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2058,Z6909,Z2058,Z2058⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),Z5397,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z5783,Z1554,Z1554⟩,⟨Z2402,Z7045,Z2402,Z2402⟩,⟨Z3868,(R Z7781 u119 119),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R Z4486 u100 100),Z88,Z88⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5528 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1743,Z6723,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7191,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4668 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5638,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1931,Z6824,Z1931,Z1931⟩,⟨(R u121 Z3055 121),Z7403,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5296 u60 60),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1378,Z5713,Z1378,Z1378⟩,⟨(R u57 Z2095 57),Z6938,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3503,(R Z7647 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z791 76),Z5425,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1580,(R (R Z5800 u60 60) u107 107),Z1580,Z1580⟩,⟨Z2437,(R Z7072 u28 28),Z2437,Z2437⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4303,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,Z5458,Z859,Z859⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5830 u60 60),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2507,Z7101,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4528,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,Z5566,Z1053,Z1053⟩,⟨Z1782,Z6749,Z1782,Z1782⟩,⟨Z2832,Z7243,Z2832,Z2832⟩⟩,⟨⟨Z387,(R Z5223 u100 100),Z387,Z387⟩,⟨(R u84 Z1220 84),(R Z5665 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1990 7),Z6858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u78 78),(R Z5355 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u84 Z1435 84),Z5751,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2202,(R Z6982 u28 28),Z2202,Z2202⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4387 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5486 u60 60),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),Z5851,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z7132 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R Z298 u78 78),Z4570,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5591 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1871,Z6779,Z1871,Z1871⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7298,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,(R (R Z5256 u60 60) u100 100),Z440,Z440⟩,⟨(R u121 Z1268 121),(R Z5681 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2036,Z6892,Z2036,Z2036⟩,⟨Z3378,(R Z7528 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),Z5381,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,Z5769,Z1485,Z1485⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7008 u119 119),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3750,(R Z7751 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4464 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z5512 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1717,(R Z5871 u60 60),Z1717,Z1717⟩,⟨(R u116 Z2642 116),Z7160,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4630,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),(R Z5615 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,Z6801,Z1908,Z1908⟩,⟨(R u121 Z2963 121),(R Z7359 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z512,(R Z5281 u107 107),Z512,Z512⟩,⟨(R u94 Z1320 94),(R Z5699 u100 100),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2071,Z6914,Z2071,Z2071⟩,⟨Z3446,(R Z7594 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),Z5405,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1558,Z5787,Z1558,Z1558⟩,⟨Z2408,(R Z7052 u119 119),Z2408,Z2408⟩,⟨Z3947,(R Z7795 u119 119),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5532,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1756,Z6728,Z1756,Z1756⟩,⟨Z2719,Z7195,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z340 7),(R Z4701 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,Z5642,Z1184,Z1184⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6833,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7415,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5304,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1385,(R (R Z5723 u60 60) u107 107),Z1385,Z1385⟩,⟨(R u57 Z2102 57),Z6943,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3519,Z7655,Z3519,Z3519⟩⟩,⟨⟨Z804,Z5433,Z804,Z804⟩,⟨Z1586,(R Z5804 u107 107),Z1586,Z1586⟩,⟨(R Z2449 u107 107),Z7076,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4311,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z5466,Z873,Z873⟩,⟨(R u94 Z1633 94),Z5836,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u57 Z2518 57),Z7110,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4547 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1062,Z5574,Z1062,Z1062⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6754 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2838,(R Z7252 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),(R Z5235 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R Z5669 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),(R Z6868 u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R Z7467 u119 119),Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z5359 u100 100),Z651,Z651⟩,⟨Z1447,(R Z5755 u107 107),Z1447,Z1447⟩,⟨(R (R Z2210 u44 44) u171 171),Z6987,(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,⟨Z3649,(R Z7733 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),Z5494,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5855 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7142,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4581 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R Z5595 u100 100),Z1103,Z1103⟩,⟨Z1885,(R Z6783 u28 28),Z1885,Z1885⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z458 14),Z5262,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u121 Z1276 121),(R Z5686 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2045,Z6896,Z2045,Z2045⟩,⟨Z3385,(R Z7538 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R Z5386 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5775,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2336,Z7019,Z2336,Z2336⟩,⟨Z3757,(R Z7760 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4472 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z5519 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1724,Z6715,Z1724,Z1724⟩,⟨(R Z2665 u119 119),Z7173,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z328 71),Z4648,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R Z5623 u60 60) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,Z6810,Z1919,Z1919⟩,⟨(R u57 Z3030 57),Z7377,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,Z5286,Z519,Z519⟩,⟨Z1341,(R (R Z5703 u60 60) u100 100),Z1341,Z1341⟩,⟨(R Z2078 u100 100),Z6923,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3488,Z7607,Z3488,Z3488⟩⟩,⟨⟨(R u14 Z762 14),Z5412,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1563,(R Z5791 u107 107),Z1563,Z1563⟩,⟨Z2420,Z7059,Z2420,Z2420⟩,⟨(R Z4206 u100 100),Z7809,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4502 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),Z5544,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1760 u100 100),Z6733,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7207,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4715 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,(R Z5650 u60 60),Z1197,Z1197⟩,⟨Z1957,(R Z6840 u28 28),Z1957,Z1957⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7427,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5312 u60 60),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1390,Z5733,Z1390,Z1390⟩,⟨(R u121 Z2126 121),Z6960,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3546,Z7662,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),Z5438,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1594,(R (R Z5812 u60 60) u107 107),Z1594,Z1594⟩,⟨(R Z2453 u107 107),Z7082,(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R Z4267 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4336 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z5471 u60 60),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1638,Z5840,Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z7120,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4556 u107 107),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1073,Z5580,Z1073,Z1073⟩,⟨(R Z1817 u107 107),Z6764,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2843,Z7262,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),(R Z5247 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1232,(R (R Z5673 u100 100) u107 107),Z1232,Z1232⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3352,(R Z7491 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z663 14),Z5370,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5760 u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6994 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3665,(R (R Z7740 u28 28) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4419,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5498,Z917,Z917⟩,⟨(R u65 Z1701 65),Z5859,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z7147,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4592 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5602,Z1108,Z1108⟩,⟨Z1895,Z6787,Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z7332,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z470 76),Z5269,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1282,(R Z5690 u100 100),Z1282,Z1282⟩,⟨Z2052,Z6903,Z2052,Z2052⟩,⟨Z3413,Z7570,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z733 71),Z5391,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5779,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7040,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3824,Z7771,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4476 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R Z5524 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1729,Z6719,Z1729,Z1729⟩,⟨(R u116 Z2697 116),Z7183,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4663,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5629,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1923,Z6815,Z1923,Z1923⟩,⟨(R u57 Z3034 57),Z7399,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z545 u107 107),Z5292,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5707 u60 60) u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2082 u100 100),Z6933,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3496,Z7624,Z3496,Z3496⟩⟩,⟨⟨(R u14 Z774 14),(R Z5417 u60 60),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1574,(R Z5795 u107 107),Z1574,Z1574⟩,⟨Z2429,Z7065,Z2429,Z2429⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4507 u60 60) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1017 84),Z5550,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1764 u100 100),(R Z6738 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7219,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4729 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5655 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6845 u28 28),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3256,Z7439,Z3256,Z3256⟩⟩,⟨⟨(R u14 Z605 14),Z5332,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u76 Z1423 76),Z5739,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z6965,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3606,Z7679,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z843 65),(R Z5446 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1600,Z5817,Z1600,Z1600⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7088,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z5452 u60 60) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1605,Z5825,Z1605,Z1605⟩,⟨Z2489,(R Z7097 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4518 u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1044,Z5560,Z1044,Z1044⟩,⟨Z1771,Z6745,Z1771,Z1771⟩,⟨Z2827,Z7233,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z369 71),Z5217,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),(R (R Z5661 u60 60) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1984 7),Z6851,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z7450 u28 28),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z638,(R Z5352 u100 100),Z638,Z638⟩,⟨(R u84 Z1429 84),(R Z5745 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2171,Z6975,Z2171,Z2171⟩,⟨Z3633,(R (R Z7696 u28 28) u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z5480 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1657 u128 128),Z5847,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2548 121),(R Z7128 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4564,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1079,(R Z5588 u100 100),Z1079,Z1079⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z6773,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩,⟨Z2888,Z7293,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),(R Z5252 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R (R Z5678 u60 60) u100 100) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,Z6889,Z2030,Z2030⟩,⟨Z3372,(R Z7523 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z705,Z5377,Z705,Z705⟩,⟨(R u94 Z1478 94),(R Z5766 u60 60),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7001,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3691,(R (R Z7747 u28 28) u119 119),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4461 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5508 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1713,(R Z5866 u60 60),Z1713,Z1713⟩,⟨(R (R Z2635 u52 52) u179 179),Z7155,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4616 u60 60) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1129,Z5612,Z1129,Z1129⟩,⟨Z1902,Z6795,Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z7354 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,(R Z5275 u60 60),Z486,Z486⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5696 u60 60) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2059,Z6910,Z2059,Z2059⟩,⟨Z3428,(R Z7590 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z745 71),Z5399,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,(R Z5784 u60 60),Z1555,Z1555⟩,⟨Z2404,Z7046,Z2404,Z2404⟩,⟨Z3915,Z7784,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4488 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5529 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1744,Z6724,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7192 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4672,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5639,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1937,(R Z6829 u28 28),Z1937,Z1937⟩,⟨(R u121 Z3057 121),Z7406,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5300,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1379,Z5714,Z1379,Z1379⟩,⟨(R u57 Z2097 57),Z6939,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3505,(R Z7649 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z801 76),Z5426,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1583,(R Z5801 u107 107),Z1583,Z1583⟩,⟨Z2441,Z7073,Z2441,Z2441⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4305 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5462 u60 60),Z864,Z864⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5833 u60 60),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),Z7102,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4530,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5569,Z1056,Z1056⟩,⟨Z1787,Z6750,Z1787,Z1787⟩,⟨Z2834,(R Z7249 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z389 1),Z5225,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1221 84),(R Z5666 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1992 7),Z6860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,Z7462,Z3321,Z3321⟩⟩,⟨⟨(R Z647 u78 78),(R Z5356 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5752 u60 60),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2204,Z6983,Z2204,Z2204⟩,⟨Z3644,Z7709,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4391,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),Z5488,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),(R Z5852 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z7134 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z4571,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5592 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1873,Z6780,Z1873,Z1873⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7299,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u14 Z446 14),(R Z5257 u100 100),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u121 Z1270 121),(R Z5682 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,Z6893,Z2041,Z2041⟩,⟨Z3380,(R (R Z7530 u28 28) u119 119),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R Z5382 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z5771,Z1487,Z1487⟩,⟨(R (R Z2321 u61 61) u173 173),Z7009,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3753,(R (R Z7753 u28 28) u119 119),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4469 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z5513,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1718,(R Z5872 u60 60),Z1718,Z1718⟩,⟨(R u116 Z2643 116),(R Z7162 u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4642 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z5616,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1909,Z6807,Z1909,Z1909⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7367,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5282 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u94 Z1326 94),(R (R Z5700 u60 60) u100 100),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2072,(R Z6916 u119 119),Z2072,Z2072⟩,⟨Z3469,(R (R Z7596 u28 28) u119 119),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z5406 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R Z5788 u60 60),Z1559,Z1559⟩,⟨Z2411,Z7055,Z2411,Z2411⟩,⟨Z3955,Z7800,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4498 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z5536,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1757,(R Z6730 u119 119),Z1757,Z1757⟩,⟨Z2735,Z7197,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),(R Z4702 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1186,(R Z5645 u60 60),Z1186,Z1186⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6834,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7416,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5305 u60 60),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1386,(R Z5724 u107 107),Z1386,Z1386⟩,⟨(R u121 Z2115 121),(R Z6949 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3521,Z7657,Z3521,Z3521⟩⟩,⟨⟨(R Z808 u78 78),(R Z5434 u107 107),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1588,(R (R Z5805 u60 60) u107 107),Z1588,Z1588⟩,⟨(R Z2450 u107 107),Z7077,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4322 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z881,Z5467,Z881,Z881⟩,⟨(R u94 Z1634 94),(R Z5837 u60 60),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u57 Z2521 57),Z7111,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4548 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1067,(R Z5575 u60 60),Z1067,Z1067⟩,⟨(R Z1814 u100 100),Z6756,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2839,(R (R Z7256 u28 28) u119 119),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z402 1),Z5237,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1226 84),(R (R Z5670 u60 60) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1997 7),Z6869,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3327,Z7471,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z653 14),(R Z5360 u100 100),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1461,(R Z5756 u107 107),Z1461,Z1461⟩,⟨(R (R Z2212 u44 44) u171 171),Z6989,(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4413 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z5495,Z909,Z909⟩,⟨(R u65 Z1695 65),Z5856,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7144 u119 119),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4583 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u94 Z1104 94),(R (R Z5596 u60 60) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1888,Z6784,Z1888,Z1888⟩,⟨(R u57 Z2940 57),Z7324,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z459 14),Z5265,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1277 121),(R Z5687 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2047,Z6898,Z2047,Z2047⟩,⟨Z3386,Z7541,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z5387 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5776,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2339,(R Z7030 u119 119),Z2339,Z2339⟩,⟨Z3818,(R (R Z7762 u28 28) u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4473 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z5521 u100 100),Z958,Z958⟩,⟨Z1725,Z6716,Z1725,Z1725⟩,⟨(R u116 Z2693 116),(R Z7178 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R Z5624 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1920,Z6811,Z1920,Z1920⟩,⟨(R u57 Z3031 57),Z7378,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z520 76),Z5287,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1355,(R Z5704 u100 100),Z1355,Z1355⟩,⟨(R Z2079 u100 100),Z6924,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3489,Z7609,Z3489,Z3489⟩⟩,⟨⟨Z768,(R Z5413 u60 60),Z768,Z768⟩,⟨Z1566,(R Z5792 u107 107),Z1566,Z1566⟩,⟨Z2423,Z7060,Z2423,Z2423⟩,⟨(R Z4208 u100 100),Z7834,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R Z4503 u100 100),Z141,Z141⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5545,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1761 u100 100),Z6734,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7210,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1198,(R Z5652 u60 60),Z1198,Z1198⟩,⟨Z1963,(R Z6841 u28 28),Z1963,Z1963⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7434 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5315 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1391,Z5734,Z1391,Z1391⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,(R Z7666 u119 119),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z5441 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1595,(R (R Z5814 u60 60) u107 107),Z1595,Z1595⟩,⟨Z2454,Z7084,Z2454,Z2454⟩,(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z5472,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1640,(R Z5841 u60 60),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z7121,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z270,Z4559,Z270,Z270⟩,⟨Z1074,(R Z5582 u60 60),Z1074,Z1074⟩,⟨Z1819,Z6766,Z1819,Z1819⟩,⟨Z2848,Z7267,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R Z5248 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5674 u100 100) u107 107),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z6885,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z7502 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R Z5371 u60 60),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z675 14) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5761,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6995 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3668,(R Z7741 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4422 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,(R Z5501 u60 60),Z928,Z928⟩,⟨(R u65 Z1703 65),(R Z5860 u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7149,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4594 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1110 94),(R Z5606 u60 60),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1897,Z6788,Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z7333 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z5270,Z476,Z476⟩,⟨Z1288,(R (R Z5691 u60 60) u100 100),Z1288,Z1288⟩,⟨Z2053,Z6904,Z2053,Z2053⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z736 71),Z5393,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5780,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7041,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3825,(R Z7775 u119 119),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4478 u100 100) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5525 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1732,Z6720,Z1732,Z1732⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7185,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4665 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5630 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1924,(R Z6817 u119 119),Z1924,Z1924⟩,⟨(R u121 Z3045 121),Z7400,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z574 76),Z5293,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1368,Z5710,Z1368,Z1368⟩,⟨Z2083,Z6935,Z2083,Z2083⟩,⟨Z3498,(R Z7633 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z778,(R Z5419 u100 100),Z778,Z778⟩,⟨Z1577,(R Z5796 u107 107),Z1577,Z1577⟩,⟨Z2430,Z7069,Z2430,Z2430⟩,Z4224⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4508 u60 60) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1023,(R Z5552 u107 107),Z1023,Z1023⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7222,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4732 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),(R Z5657 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6847 u28 28) u119 119),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z7444 u28 28),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),(R Z5338 u60 60),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u84 Z1425 84),Z5740,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z6966,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,⟨Z3609,(R Z7689 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z845 65),(R Z5447 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1601,Z5818,Z1601,Z1601⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7090,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4294,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5453 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1606,(R Z5826 u60 60),Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z7099,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4520 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z5563,Z1046,Z1046⟩,⟨Z1773,(R Z6747 u119 119),Z1773,Z1773⟩,⟨Z2828,(R Z7238 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z370 71),(R Z5220 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R (R Z5663 u100 100) u107 107),Z1217,Z1217⟩,⟨(R u7 Z1986 7),Z6853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3317,Z7454,Z3317,Z3317⟩⟩,⟨⟨Z641,(R Z5353 u100 100),Z641,Z641⟩,⟨(R u76 Z1430 76),(R Z5748 u60 60),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2177 108),Z6976,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3635,Z7697,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4376 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z5481,Z897,Z897⟩,⟨Z1659,(R Z5848 u60 60),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z7129 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z4566,Z296,Z296⟩,⟨Z1082,(R (R Z5589 u100 100) u107 107),Z1082,Z1082⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z6774,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7294,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5253 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z5679 u100 100) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2032,Z6890,Z2032,Z2032⟩,⟨Z3373,(R Z7524 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z5379,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1481 94),Z5767,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7002,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3694,(R Z7748 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4462 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z5509 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1714,(R Z5868 u60 60),Z1714,Z1714⟩,⟨(R (R Z2636 u52 52) u179 179),(R Z7157 u119 119),(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4620 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5613,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1903,(R Z6796 u28 28),Z1903,Z1903⟩,⟨(R u121 Z2961 121),(R Z7355 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z491 u78 78),Z5276,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5697 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2064,Z6911,Z2064,Z2064⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z746 71),(R Z5401 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,Z5785,Z1556,Z1556⟩,⟨Z2406,Z7047,Z2406,Z2406⟩,⟨Z3931,Z7788,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4490 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5530 u60 60) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1746,Z6725,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7193,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4687 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1177 u119 119),Z5640,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6830,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),Z7412,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5301 u60 60),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1381,(R Z5715 u60 60),Z1381,Z1381⟩,⟨(R u57 Z2099 57),Z6940,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3506,(R (R Z7651 u28 28) u119 119),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z802 76),(R Z5429 u60 60),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1584,(R Z5802 u107 107),Z1584,Z1584⟩,⟨Z2443,Z7074,Z2443,Z2443⟩,(R Z4245 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4307 u60 60),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z869,(R Z5464 u107 107),Z869,Z869⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5834,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z7106 u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4544,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z5570 u60 60),Z1058,Z1058⟩,⟨Z1788,Z6751,Z1788,Z1788⟩,⟨Z2836,(R Z7250 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),(R Z5233 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,(R Z5667 u100 100),Z1223,Z1223⟩,⟨(R u7 Z1993 7),Z6863,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,Z7463,Z3323,Z3323⟩⟩,⟨⟨(R Z649 u78 78),(R Z5357 u100 100),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u84 Z1438 84),(R Z5753 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2207,Z6984,Z2207,Z2207⟩,⟨Z3645,Z7713,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4396,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),Z5491,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),Z5853,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,(R (R Z7136 u28 28) u119 119),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z305 7),Z4576,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5593 u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z6781,Z1876,Z1876⟩,⟨(R u116 Z2923 116),Z7300,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z450,Z5258,Z450,Z450⟩,⟨(R u121 Z1271 121),(R Z5683 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2042,Z6894,Z2042,Z2042⟩,⟨Z3382,Z7531,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R Z5383 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1490,(R Z5772 u60 60),Z1490,Z1490⟩,⟨Z2332,Z7011,Z2332,Z2332⟩,⟨Z3754,(R Z7754 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4470 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),Z5515,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1720,Z6713,Z1720,Z1720⟩,⟨(R u116 Z2647 116),Z7164,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4643 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5617 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1911,(R Z6808 u28 28),Z1911,Z1911⟩,⟨Z3018,(R Z7369 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5283 u60 60) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u94 Z1331 94),(R Z5701 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2076,Z6920,Z2076,Z2076⟩,⟨Z3471,Z7597,Z3471,Z3471⟩⟩,⟨⟨Z758,Z5407,Z758,Z758⟩,⟨Z1560,(R Z5789 u107 107),Z1560,Z1560⟩,⟨Z2412,Z7057,Z2412,Z2412⟩,⟨Z4200,(R Z7802 u119 119),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4500 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5539,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7199,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4703 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5646,Z1191,Z1191⟩,⟨Z1951,(R Z6838 u119 119),Z1951,Z1951⟩,⟨Z3211,Z7418,Z3211,Z3211⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5308 u60 60),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1388,(R Z5730 u60 60),Z1388,Z1388⟩,⟨(R u121 Z2117 121),Z6951,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3524,(R Z7659 u119 119),Z3524,Z3524⟩⟩,⟨⟨Z811,Z5435,Z811,Z811⟩,⟨Z1589,(R Z5806 u107 107),Z1589,Z1589⟩,⟨Z2451,Z7079,Z2451,Z2451⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4332,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z5468,Z882,Z882⟩,⟨(R u94 Z1635 94),Z5838,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u57 Z2522 57),Z7113,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z247,(R Z4554 u107 107),Z247,Z247⟩,⟨Z1070,Z5576,Z1070,Z1070⟩,⟨(R (R Z1815 u100 100) u107 107),Z6757,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2840,Z7257,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z415 65),Z5239,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5671 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2007 71),(R Z6873 u119 119),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z7474,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5361 u60 60) u100 100),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5758 u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u108 Z2280 108),(R Z6992 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3661,(R Z7736 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4415 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,Z5496,Z910,Z910⟩,⟨(R u65 Z1698 65),Z5857,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7145,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4584 u60 60),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,(R Z5597 u100 100),Z1105,Z1105⟩,⟨Z1893,Z6785,Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z7325,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5266 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5688 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2048,(R Z6900 u119 119),Z2048,Z2048⟩,⟨Z3388,(R Z7551 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5388 u60 60) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5777 u60 60),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7038,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3820,(R (R Z7767 u28 28) u119 119),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4474 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z5522 u100 100),Z969,Z969⟩,⟨Z1726,Z6717,Z1726,Z1726⟩,⟨(R u116 Z2694 116),Z7180,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4655,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5625,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1921,Z6812,Z1921,Z1921⟩,⟨(R u57 Z3032 57),Z7380,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z522 76),Z5289,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R (R Z5705 u60 60) u100 100),Z1358,Z1358⟩,⟨Z2080,Z6925,Z2080,Z2080⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩,⟨⟨(R u14 Z772 14),Z5414,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1568,(R Z5793 u107 107),Z1568,Z1568⟩,⟨Z2425,Z7061,Z2425,Z2425⟩,⟨Z4212,(R Z7841 u119 119),Z4212,Z4212⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4505 u60 60) u100 100),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5548,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1762 u100 100),Z6735,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2764,Z7212,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),(R Z4722 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1202,(R Z5653 u100 100),Z1202,Z1202⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z6842 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7436,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z599,(R Z5325 u60 60),Z599,Z599⟩,⟨Z1392,(R Z5736 u60 60),Z1392,Z1392⟩,⟨(R Z2131 u107 107),Z6963,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3548,Z7668,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z825 1),(R Z5444 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1597,(R Z5815 u107 107),Z1597,Z1597⟩,⟨Z2463,(R Z7085 u28 28),Z2463,Z2463⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4344,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u20 20),(R Z5474 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u94 Z1643 94),Z5842,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u121 Z2542 121),Z7122,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z289,Z4560,Z289,Z289⟩,⟨Z1075,(R Z5584 u60 60),Z1075,Z1075⟩,⟨Z1822,(R Z6769 u28 28),Z1822,Z1822⟩,⟨Z2849,Z7269,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5249 u100 100) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z5675 u100 100) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z6886,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7512 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R Z5373 u107 107),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142),(R (R (R (R u14 Z676 14) u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1474 94),Z5762,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6996 u28 28),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3670,(R Z7742 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,Z5502,Z932,Z932⟩,⟨(R u65 Z1704 65),Z5861,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,(R Z7151 u119 119),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),(R Z4596 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1116 94),Z5609,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1898,Z6790,Z1898,Z1898⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7336,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z480 76),Z5271,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z5693 u100 100),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨Z2054,Z6906,Z2054,Z2054⟩,⟨Z3424,Z7583,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z739 71),Z5394,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),(R Z5781 u60 60),(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R Z2347 u125 125),Z7042,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3854,Z7777,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4480 u100 100) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5526 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1734,(R Z6721 u28 28),Z1734,Z1734⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7188,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z334,(R Z4666 u60 60),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5632,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1925,(R Z6819 u28 28),Z1925,Z1925⟩,⟨(R u121 Z3046 121),(R Z7401 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5294,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1374,Z5711,Z1374,Z1374⟩,⟨(R u57 Z2086 57),(R Z6936 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3500,(R Z7644 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z783 u12 12),Z5421,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1578,(R Z5797 u107 107),Z1578,Z1578⟩,⟨Z2431,Z7070,Z2431,Z2431⟩,Z4227⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4510 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1032,(R Z5553 u107 107),Z1032,Z1032⟩,⟨Z1767,Z6741,Z1767,Z1767⟩,⟨(R (R Z2770 u118 118) u125 125),Z7224,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5196 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),(R Z5658 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6848,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7445 u28 28),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z615,(R Z5340 u100 100),Z615,Z615⟩,⟨(R u76 Z1426 76),(R Z5741 u60 60),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6968,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3611,(R Z7690 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z847 65),(R Z5448 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1602,Z5819,Z1602,Z1602⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z7092,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R Z4278 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38652 ok38652)
