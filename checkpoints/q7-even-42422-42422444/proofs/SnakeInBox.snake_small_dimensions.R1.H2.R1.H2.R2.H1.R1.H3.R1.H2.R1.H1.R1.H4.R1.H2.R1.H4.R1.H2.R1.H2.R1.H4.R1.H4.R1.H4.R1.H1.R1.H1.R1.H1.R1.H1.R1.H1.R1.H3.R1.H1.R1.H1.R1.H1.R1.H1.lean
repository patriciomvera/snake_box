import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s14406 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 105565935485086) (lf 2056419) (lf 16845668388)) (node (lf 14161207443) (lf 14631395522) (lf 3195179) (lf 828753600028393480)) (node (lf 14966579351) (lf 136904298930389) (lf 8412724189696705167388) (lf 8191327230915257237530)) (node (lf 6936768500368374268044) (lf 15504023779) (lf 1130496974085505032) (lf 8781587024572645507120))) (node (node (lf 10000375941) (lf 14161633475) (lf 206716307144808) (lf 16845717546)) (node (lf 14564139145) (lf 16040730831) (lf 3490145) (lf 7010429357724455305228)) (node (lf 11476983971) (lf 122610245066955) (lf 123159530176596) (lf 999903577189629984)) (node (lf 11879702699) (lf 9003074085041039229092) (lf 1130507969470382092) (lf 8191291221909447508030))) (node (node (lf 94568470126724) (lf 1026937276495052932) (lf 2056381) (lf 16845881406)) (node (lf 837756402579759250) (lf 696403) (lf 3424633) (lf 12349177868)) (node (lf 385063) (lf 14832853205) (lf 8265006138411358617658) (lf 8191147092427720228900)) (node (lf 105564995960976) (lf 66527500738633) (lf 16845553686) (lf 130855843250256))) (node (node (lf 5436219409) (lf 119310502109321) (lf 3195139) (lf 972891876573773904)) (node (lf 8117414155484147122316) (lf 9003002018649834406084) (lf 3506559) (lf 792716001010778134)) (node (lf 10994520702001000833058) (lf 1843297) (lf 123159530176596) (lf 8191291208715307974694)) (node (lf 9224218816401005428890) (lf 909415) (lf 137999715434528) (lf 9224218816401005428890)))) (node (node (node (lf 1335443) (lf 175926223028272) (lf 1859763) (lf 1130496976098770982)) (node (lf 14295408787) (lf 5436432397) (lf 3522881) (lf 12349145096)) (node (lf 53330676293661) (lf 16711885013) (lf 1409068) (lf 792724797103849504)) (node (lf 8707709974640019669132) (lf 15504007331) (lf 1130514566271811592) (lf 13960151120))) (node (node (lf 13221666949) (lf 6778691653) (lf 141303956054201) (lf 1130534359763107882)) (node (lf 118759605043336) (lf 1071978771065200842) (lf 3424613) (lf 7010456379322219577356)) (node (lf 15235113123) (lf 9224371956933029609626) (lf 123159932829786) (lf 972891874627551264)) (node (lf 11745452199) (lf 1612349146718330978) (lf 1130525561656688652) (lf 8560289153779092930622))) (node (node (lf 1695889) (lf 57729796874309) (lf 1941725) (lf 1130525565012131902)) (node (lf 981886983952621714) (lf 14295916739) (lf 3219847) (lf 6051225691885624573972)) (node (lf 15436464295) (lf 14832803997) (lf 8043681238323460374586) (lf 999900283352629284)) (node (lf 12550824083) (lf 136904835916005) (lf 1130534358420930582) (lf 127558247841886))) (node (node (lf 11879456905) (lf 1044953874766045380) (lf 3383707) (lf 5460866824533992112136)) (node (lf 2214846487) (lf 9003002018649834291348) (lf 109961632350236) (lf 7674638250666331865110)) (node (lf 102266259734699) (lf 53332287299617) (lf 125359358771296) (lf 7969849217236121141290)) (node (lf 12685107357) (lf 131407076245678) (lf 16845832224) (lf 12685107357)))) (node (node (node (lf 872488965) (lf 9445602264933595545776) (lf 958565) (lf 1130511269750145062)) (node (lf 117108525670533) (lf 1695823) (lf 3244369) (lf 118756383326216)) (node (lf 10625756967207516225552) (lf 1794139) (lf 126455380754476) (lf 1071947978161569824)) (node (lf 4228259887) (lf 13134604255219359170596) (lf 1130484879725854732) (lf 15973417070))) (node (node (lf 1188989885118226436) (lf 125908377215173) (lf 9187586568371679461560) (lf 1130517867491098672)) (node (lf 10404368998033204142098) (lf 123709085573321) (lf 3457387) (lf 738667307118886924)) (node (lf 125905692565667) (lf 761947) (lf 125359358771296) (lf 1044957166320730144)) (node (lf 16040452263) (lf 1071984270166999206) (lf 1130496974890811412) (lf 130855037943876))) (node (node (lf 113261375897744) (lf 57729259970569) (lf 7449862207) (lf 16846028880)) (node (lf 15944730714125) (lf 51133264076869) (lf 3441021) (lf 7969687075554907602964)) (node (lf 7046832167) (lf 794719) (lf 119859250413626) (lf 828759099599880230)) (node (lf 16711688377) (lf 128108541542600) (lf 138001058578458) (lf 8191327260602071187536))) (node (node (lf 1204243) (lf 8560262142083443753096) (lf 3211535) (lf 666607513789169672)) (node (lf 6375596059) (lf 6510288981) (lf 7084387479601361141788) (lf 127553416003606)) (node (lf 26941055131685) (lf 1013431976714764496) (lf 138000118751274) (lf 107763951239216)) (node (lf 4362592315) (lf 811091) (lf 138002668584992) (lf 4362592315)))) (node (node (node (lf 9463472261) (lf 1153027620096901296) (lf 2007253) (lf 1130525563401519142)) (node (lf 12416376981) (lf 7449731147) (lf 3359067) (lf 7969930263337716285448)) (node (lf 11208532131) (lf 12765570287955625001034) (lf 123158724870216) (lf 118759604551712)) (node (lf 7449468971) (lf 130307766132901) (lf 1130493675819008012) (lf 122058542137406))) (node (node (lf 9887652997286160605188) (lf 1026937276696404162) (lf 25502318684) (lf 138001461477438)) (node (lf 102814874558611) (lf 114912791167120) (lf 3391859) (lf 972854491231813644)) (node (lf 1026915284114751620) (lf 761941) (lf 1884262) (lf 93469494558756)) (node (lf 11215908654132681342992) (lf 1908841) (lf 1130496975025029142) (lf 130855440597066))) (node (node (lf 3288473609) (lf 57730333745161) (lf 17249018081) (lf 1130517869235929162)) (node (lf 846763051944411276) (lf 121510330785989) (lf 3383707) (lf 936830091722489876)) (node (lf 7046832137) (lf 123160269373598) (lf 125357211287616) (lf 118758396592166)) (node (lf 102816351084699) (lf 199018987405386) (lf 1130514567479771162) (lf 102816351084699))) (node (node (lf 12013707411) (lf 6107553867) (lf 3391773) (lf 792708304429383688)) (node (lf 10671579287) (lf 8120967257) (lf 8412580074508629049372) (lf 10335027226)) (node (lf 97318390292645) (lf 1153045214430691536) (lf 1130488177992351752) (lf 127555160834096)) (node (lf 864796144299262110) (lf 2056439) (lf 1130496975964553252) (lf 864796144299262110))))) (node (node (node (node (lf 1204357) (lf 105015844126878) (lf 2056403) (lf 1130514568150859812)) (node (lf 14161240211) (lf 119860593516738) (lf 3260721) (lf 91268592222216)) (node (lf 14966841503) (lf 15101272277) (lf 105564659515436) (lf 747687700647411744)) (node (lf 8707709976289488486564) (lf 15369789635) (lf 1130500272620437512) (lf 972881985465417790))) (node (node (lf 11074117765) (lf 1613893) (lf 206716307144792) (lf 1130514568553513002)) (node (lf 118757323341960) (lf 14966972619) (lf 3514795) (lf 81373255860236)) (node (lf 12013854883) (lf 122610245066907) (lf 125358553464916) (lf 1044939574134423584)) (node (lf 11879702695) (lf 9003074083391570215076) (lf 16845471756) (lf 8191327250706466537534))) (node (node (lf 1216014783430770704) (lf 1026937276696404100) (lf 2105581) (lf 1130514569895690302)) (node (lf 981871590655615122) (lf 6107603027) (lf 3449251) (lf 7969849200743446724620)) (node (lf 843815) (lf 14832853149) (lf 8412580091001303466042) (lf 8781442902787499622436)) (node (lf 105564995944592) (lf 8121032805) (lf 1130514567211335702) (lf 122060286967896))) (node (node (lf 9731940489) (lf 128106595131529) (lf 3219847) (lf 1130525566220091472)) (node (lf 990895282651824268) (lf 9003002018649834406036) (lf 3539327) (lf 1044917583901622294)) (node (lf 102816082665643) (lf 53332690018385) (lf 125358553464916) (lf 8560226090190170095654)) (node (lf 9224227823600260169882) (lf 909391) (lf 137999849668640) (lf 9224227823600260169882)))) (node (node (node (lf 1597587) (lf 175926223028256) (lf 1728691) (lf 1130500274633703462)) (node (lf 117108525670547) (lf 5033730061) (lf 3547567) (lf 104462731952136)) (node (lf 10625612834976808796176) (lf 15101272265) (lf 7084387488397454164012) (lf 936839987327189024)) (node (lf 8707709976289488437388) (lf 1035953273856082082) (lf 1130517864806744072) (lf 14497022040))) (node (node (lf 13221798021) (lf 117111478853827) (lf 136904835801273) (lf 1130507971886301232)) (node (lf 1269787) (lf 1712209) (lf 3457383) (lf 84671790792716)) (node (lf 8338730055520019054755) (lf 9224362949183415074970) (lf 125358956118106) (lf 1044949469739221024)) (node (lf 12819226795) (lf 13208364209916567371814) (lf 1130488178797658132) (lf 114362363281476))) (node (node (lf 1433759) (lf 44535120437257) (lf 1941693) (lf 1130534361105285182)) (node (lf 1286173) (lf 14295916691) (lf 3375485) (lf 7010456383720266088468)) (node (lf 3288653861) (lf 1826911) (lf 116560715481146) (lf 7969930278730879074340)) (node (lf 102266595197074) (lf 128108608659657) (lf 137999044313114) (lf 130856782774366))) (node (node (lf 14026940553) (lf 972891882211803272) (lf 3178761) (lf 5682227753418909384712)) (node (lf 4228128799) (lf 5973368855) (lf 123155772080156) (lf 104463671476246)) (node (lf 102266125508770) (lf 12986944728738600517712) (lf 126458870415456) (lf 118758665027626)) (node (lf 12953559213) (lf 16040706222) (lf 138001460477984) (lf 12953559213)))) (node (node (node (lf 1409359877) (lf 1153027620231151800) (lf 958549) (lf 16845684774)) (node (lf 954848892909928580) (lf 5436465227) (lf 3391829) (lf 122054918258696)) (node (lf 1335331) (lf 51133398212635) (lf 1523770) (lf 11811553312)) (node (lf 7449485359) (lf 13134604255219358924836) (lf 1130485979237498892) (lf 107764890763326))) (node (node (lf 13490004101) (lf 117111478853765) (lf 9445854496202495295672) (lf 1130522265537675312)) (node (lf 10404369013426501156891) (lf 123709085524113) (lf 3285391) (lf 855760899175350284)) (node (lf 125905692565637) (lf 6510321749) (lf 1835104) (lf 828753601907441700)) (node (lf 16040583343) (lf 1108013067185963174) (lf 1130500273425743892) (lf 7969930296323065118788))) (node (node (lf 1187857) (lf 57730333810761) (lf 25636487262) (lf 16846143582)) (node (lf 18143888187405) (lf 102762974726248130400632900) (lf 3473789) (lf 738671705165398036)) (node (lf 7046750217) (lf 778331) (lf 116561118134336) (lf 96768163708966)) (node (lf 16644571321) (lf 7449894987) (lf 1130507970409906202) (lf 8560262142076933308496))) (node (node (lf 1812127763) (lf 1663051) (lf 3260687) (lf 693629111553441800)) (node (lf 4228112407) (lf 5973385289) (lf 8043618171436002656284) (lf 130851950936086)) (node (lf 26941055131661) (lf 1153045214564942040) (lf 138001460928574) (lf 114361021104176)) (node (lf 532543) (lf 1666395640378834994) (lf 138003608223776) (lf 532543)))) (node (node (node (lf 10000343173) (lf 13624713411) (lf 16712130791) (lf 1130534359494672422)) (node (lf 12416376969) (lf 7449862223) (lf 3391835) (lf 8560226073697495678984)) (node (lf 11476967587) (lf 12765570287955625000986) (lf 1638472) (lf 12751192096)) (node (lf 4228243495) (lf 128108474179749) (lf 1130494775330652172) (lf 127556100358206))) (node (node (lf 774704907479523460) (lf 954873085387358340) (lf 2105595) (lf 2056376)) (node (lf 120407060603027) (lf 123159329751184) (lf 3252619) (lf 90169349013516)) (node (lf 125355399856260) (lf 6241820701) (lf 2031736) (lf 828759099465662500)) (node (lf 864788446912544912) (lf 7047274597) (lf 1130500273559961622) (lf 118761215164496))) (node (node (lf 5435957257) (lf 119311039013061) (lf 17249018049) (lf 1130522267282505802)) (node (lf 990878240020267148) (lf 121510330785941) (lf 3408255) (lf 972858889278324756)) (node (lf 1400875) (lf 1008928926708908190) (lf 126456722931776) (lf 122056931524646)) (node (lf 9224227824150620029098) (lf 199018181902378) (lf 1130517866014703642) (lf 9224227824150620029098))) (node (node (lf 14161191059) (lf 119860593516738) (lf 3178785) (lf 9127067656)) (node (lf 12819095707) (lf 8120901705) (lf 105563585773596) (lf 936833390257373210)) (node (lf 97318390292621) (lf 6913040483) (lf 137997836353544) (lf 7674755358550294872112)) (node (lf 105565935583406) (lf 2023651) (lf 1130500274499485732) (lf 105565935583406))))) (node (node (node (node (lf 1335429) (lf 1581121) (lf 2056371) (lf 1130517866685792292)) (node (lf 7748434236364146507923) (lf 5436432453) (lf 3309873) (lf 828759097586614280)) (node (lf 999903581552459926) (lf 136903762026697) (lf 119858310889516) (lf 792723697592205344)) (node (lf 8707655931444491223180) (lf 15369789603) (lf 1130507969201946632) (lf 13154844740))) (node (node (lf 13221601413) (lf 5704851525) (lf 136905775456441) (lf 1130517867088445482)) (node (lf 118759605059732) (lf 16040714443) (lf 3375461) (lf 7969660049559096819724)) (node (lf 15235080355) (lf 9224371956933029675210) (lf 1736788) (lf 14496235552)) (node (lf 12819243183) (lf 1892455) (lf 1130514566540247052) (lf 8560262132181328658494))) (node (node (lf 1302673) (lf 1646665) (lf 2105565) (lf 1130517868430622782)) (node (lf 981886983952629915) (lf 745555) (lf 3506553) (lf 118756651761676)) (node (lf 11678310562) (lf 15101305045) (lf 8486367067296275890234) (lf 12349374500)) (node (lf 1466419) (lf 8121032777) (lf 1130517865746268182) (lf 127557845188696))) (node (node (lf 11879456909) (lf 128107668971721) (lf 3318163) (lf 1130534362313244752)) (node (lf 1302559) (lf 9002984002601856041108) (lf 94568469331996) (lf 91269531746326)) (node (lf 102815948431523) (lf 53332690018337) (lf 136353669906516) (lf 8191327237512327004198)) (node (lf 12953559227) (lf 16040902862) (lf 138000118136864) (lf 12953559227)))) (node (node (node (lf 1597603) (lf 106115691389105) (lf 9224480056518695862450) (lf 138001058676774)) (node (lf 14295474325) (lf 5436383245) (lf 3457357) (lf 107761266884616)) (node (lf 10625756950164884652048) (lf 16711950553) (lf 8043618180232095678508) (lf 972868784883023904)) (node (lf 1433647) (lf 1876069) (lf 1130525561388253192) (lf 14899675230))) (node (node (lf 1122313) (lf 125907571876035) (lf 9445854497302812360920) (lf 16845766704)) (node (lf 50029725442067) (lf 6510223433) (lf 3228009) (lf 7674539165976971395084)) (node (lf 1351717) (lf 1810525) (lf 1785946) (lf 999917870841004064)) (node (lf 16040452267) (lf 131407277777063) (lf 137998641659924) (lf 118760409858116))) (node (node (lf 1695903) (lf 57730333745221) (lf 1810621) (lf 16845930564)) (node (lf 18143888236565) (lf 14698569875) (lf 3391869) (lf 84672327663636)) (node (lf 2617548809) (lf 6510338139) (lf 8265123232001670463546) (lf 8560226089090658467876)) (node (lf 3422871575) (lf 136904835915977) (lf 1130496975293464602) (lf 130857453863016))) (node (node (lf 14027202705) (lf 1044953874296242312) (lf 3178765) (lf 630578716770140168)) (node (lf 6375612447) (lf 6376071191) (lf 125354795368476) (lf 7969849206241004863510)) (node (lf 102266259726498) (lf 123710025212113) (lf 136354475212896) (lf 12349472816)) (node (lf 12684992669) (lf 131407076245678) (lf 2056224) (lf 12684992669)))) (node (node (node (lf 2483101701) (lf 1153027620231151792) (lf 2040053) (lf 1130514568285077542)) (node (lf 10604437650) (lf 7449747535) (lf 3424597) (lf 127552476479496)) (node (lf 2885984291) (lf 52232909840411) (lf 125357211287616) (lf 936845484885409824)) (node (lf 3154468903) (lf 128108474425541) (lf 1130488178260787212) (lf 114361960628286))) (node (node (lf 109960827576452) (lf 125907571875973) (lf 2056411) (lf 1130525564072607792)) (node (lf 10404369013426501148690) (lf 123159329751240) (lf 3482023) (lf 9395503116)) (node (lf 94569074278532) (lf 794717) (lf 136354475212896) (lf 91270471270436)) (node (lf 1450033) (lf 1108016365787996326) (lf 16845537300) (lf 118760812511306))) (node (node (lf 1140957193) (lf 48933703852041) (lf 25636487230) (lf 16846225512)) (node (lf 10478164982626875818004) (lf 119311307530437) (lf 3506557) (lf 855765297221861396)) (node (lf 3288637449) (lf 123710025195727) (lf 8265123235300205346880) (lf 12349390886)) (node (lf 34638576115739) (lf 7449698347) (lf 1130511268944838682) (lf 8560289163674697580624))) (node (node (lf 10134659219) (lf 6107521091) (lf 3293455) (lf 738665108095631368)) (node (lf 6375596055) (lf 8120901717) (lf 8412553052910864777244) (lf 738675003700281370)) (node (lf 24741897609229) (lf 1153045214564942032) (lf 1130480481410842632) (lf 118759067680816)) (node (lf 516155) (lf 2056437) (lf 138004682096672) (lf 516155)))) (node (node (node (lf 11074084997) (lf 14161584323) (lf 2039929) (lf 1130500274902138922)) (node (lf 12416360585) (lf 14027448523) (lf 3440987) (lf 8560262102494514708488)) (node (lf 12013838499) (lf 12765570287955624935450) (lf 136352864600136) (lf 936853181466918944)) (node (lf 7449468967) (lf 130307497435301) (lf 1130496974353940492) (lf 7969903271426765963326))) (node (node (lf 85771571798148) (lf 1026930679425286276) (lf 2056429) (lf 138002266783818)) (node (lf 120409073885339) (lf 123159329702032) (lf 3375481) (lf 93467883945996)) (node (lf 1026915284114751620) (lf 761885) (lf 7822284280641524072506) (lf 96768029491236)) (node (lf 105564995961004) (lf 8121032807) (lf 1130507970141470742) (lf 122059750096976))) (node (node (lf 3288604689) (lf 128107132035269) (lf 17248821441) (lf 1130525565817438282)) (node (lf 990895282651873428) (lf 117112149942421) (lf 3441023) (lf 114359142055956)) (node (lf 3959791659) (lf 123160269275294) (lf 136352327729216) (lf 127554489745446)) (node (lf 9224227824150620029082) (lf 15906676909) (lf 1130525562596212762) (lf 9224227824150620029082))) (node (node (lf 10403111059) (lf 13826089154) (lf 3211553) (lf 828752500516749320)) (node (lf 14966579355) (lf 66526963769429) (lf 116558702215196) (lf 972862187813208090)) (node (lf 95119232770189) (lf 827491) (lf 1130493675550572552) (lf 7969930285327948841008)) (node (lf 105565935583390) (lf 2023635) (lf 138001058660388) (lf 105565935583390))))) (node (node (node (node (lf 1597573) (lf 35738356162593) (lf 1859795) (lf 999889285082234916)) (node (lf 1220629) (lf 6241787979) (lf 3408193) (lf 96766150443016)) (node (lf 35736342749213) (lf 14564368585) (lf 123156845821996) (lf 101166075904032)) (node (lf 8707709976289488486540) (lf 15504007363) (lf 16845438984) (lf 13557497930))) (node (node (lf 11074183301) (lf 6778593349) (lf 141303956185273) (lf 1130525563669954602)) (node (lf 118759605059720) (lf 16040845519) (lf 3391845) (lf 6051225687487578062860)) (node (lf 12013887651) (lf 9224371956933029675162) (lf 136353669906516) (lf 15570108448)) (node (lf 16040468655) (lf 61029942616103) (lf 1130517865075179532) (lf 8781623061066245931070))) (node (node (lf 1433745) (lf 48933703852101) (lf 2105533) (lf 1130522266477199422)) (node (lf 981886983818403986) (lf 14698586323) (lf 3187075) (lf 8191327223218675843084)) (node (lf 15436406946) (lf 15101304989) (lf 105565599039546) (lf 936849888569327652)) (node (lf 12550824099) (lf 13282196222757368004680) (lf 1130525562327777302) (lf 130856380121176))) (node (node (lf 14026940557) (lf 128107132035209) (lf 3514795) (lf 1130534363252768862)) (node (lf 2214846491) (lf 9003002017000365523092) (lf 8043555121041219354652) (lf 96767089967126)) (node (lf 95669055742114) (lf 53332689952801) (lf 126458467762266) (lf 96768432144426)) (node (lf 12685107373) (lf 16040902830) (lf 138000520839200) (lf 12685107373)))) (node (node (node (lf 106663500726404) (lf 869299194305118384) (lf 991349) (lf 1130507971215212582)) (node (lf 14295408773) (lf 1495245659191197708) (lf 3178833) (lf 114358336749576)) (node (lf 87046201075363972919820304) (lf 16711885001) (lf 125355869110316) (lf 999890383049900064)) (node (lf 3288719403) (lf 13134604255219359170628) (lf 1130534357481406472) (lf 15570763880))) (node (node (lf 4899086345) (lf 125908377182403) (lf 9445854497302812229816) (lf 1130514568956166192)) (node (lf 10404224882845128286226) (lf 12396644407632502259728) (lf 3391851) (lf 7969687071156861091852)) (node (lf 6778363941) (lf 6510321755) (lf 136354072559706) (lf 1044953867785797664)) (node (lf 12819226791) (lf 1108016365787996386) (lf 1130494775867523092) (lf 127556503011396))) (node (node (lf 1695919) (lf 48933166948361) (lf 9445858999802391134396) (lf 16845979722)) (node (lf 18143888236557) (lf 981901281160872082) (lf 3416479) (lf 7674539170375017906196)) (node (lf 3288653833) (lf 6510338139) (lf 8486484160886587736122) (lf 8560289139485441769508)) (node (lf 4228177943) (lf 136904835899593) (lf 1130500273828397082) (lf 8191291228506517274698))) (node (node (lf 936845489248239752) (lf 1044953874766045320) (lf 3162383) (lf 5682263782215928414216)) (node (lf 4228112411) (lf 1777753) (lf 1277980) (lf 8191210135125922136086)) (node (lf 1417261) (lf 9445746397716005191888) (lf 126459138850916) (lf 972878686393663536)) (node (lf 1564735) (lf 131407076245678) (lf 138002265882656) (lf 1564735)))) (node (node (node (lf 4630585349) (lf 1153027620231119024) (lf 2007269) (lf 1130517866820010022)) (node (lf 10134659209) (lf 6375989323) (lf 3490133) (lf 130851011411976)) (node (lf 2886000675) (lf 50033349713947) (lf 1572928) (lf 1507360)) (node (lf 4228243499) (lf 125909316706469) (lf 137998104789004) (lf 118760007204926))) (node (node (lf 3020136461) (lf 125908377182341) (lf 2056379) (lf 1130534360165761072)) (node (lf 120407194837147) (lf 1008921229322158224) (lf 3359091) (lf 936825693675978764)) (node (lf 125355869642914) (lf 6510321693) (lf 1867876) (lf 7674593222366639472676)) (node (lf 4362477613) (lf 1108016365720846502) (lf 137998775877654) (lf 122059347443786))) (node (node (lf 2214731785) (lf 57729796874249) (lf 25636356158) (lf 16846274670)) (node (lf 86322065875085) (lf 119311307530389) (lf 3359103) (lf 9932374036)) (node (lf 7046733833) (lf 123160269373646) (lf 119859653066816) (lf 114360350015526)) (node (lf 34638576050203) (lf 6644391979) (lf 16845586458) (lf 8560289168072744091736))) (node (node (lf 10403094675) (lf 745547) (lf 3195163) (lf 747672307484590088)) (node (lf 6375858207) (lf 6510288969) (lf 8043645193033766928412) (lf 855768595756744730)) (node (lf 26941055082509) (lf 1153045214564909264) (lf 1130485978969063432) (lf 122057602613296)) (node (lf 4228341807) (lf 2007219) (lf 1130494776941264932) (lf 4228341807)))) (node (node (node (lf 13221568645) (lf 15235326147) (lf 1693419988130267224) (lf 1130507971483648042)) (node (lf 14564139157) (lf 14966989007) (lf 3408225) (lf 6051198665889813790732)) (node (lf 15235063971) (lf 122610379350171) (lf 119860995244116) (lf 972881979022753824)) (node (lf 7449600047) (lf 9003074085041039229124) (lf 1130500272888872972) (lf 7969930293024530235454))) (node (node (lf 94567664820356) (lf 8412670170696942895236) (lf 2056413) (lf 138003608961118)) (node (lf 120409073868947) (lf 1728595) (lf 3408249) (lf 96766418878476)) (node (lf 125355869642884) (lf 15101305051) (lf 8043645209526441345082) (lf 7674638258362913259556)) (node (lf 97318457409680) (lf 7047274569) (lf 1130511268676403222) (lf 127557308317776))) (node (node (lf 5436088337) (lf 114912455598217) (lf 3187075) (lf 1130534361910591562)) (node (lf 990895282651873420) (lf 121510330671253) (lf 3473791) (lf 118757188632596)) (node (lf 3959808043) (lf 122610177917086) (lf 8265123246295321624660) (lf 7969930279830390702118)) (node (lf 9224227824150619963546) (lf 15906668716) (lf 1130534358689366042) (lf 9224227824150619963546))) (node (node (lf 12013723795) (lf 14631420107) (lf 3277089) (lf 90169080578056)) (node (lf 12819095703) (lf 123709622493385) (lf 119857237147676) (lf 7969849208440028119066)) (node (lf 97318390243469) (lf 843875) (lf 1130494775062216712) (lf 8191291214212866113584)) (node (lf 864796144299262110) (lf 2023603) (lf 1130507971080994852) (lf 864796144299262110))))))
set_option maxRecDepth 524288 in
private def p14406 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x85442b84370bc206dc2a3815d03ea187a2f0c14110ae013402583eb027e168421d8441042a035c07285e1086e11942a383e310ce192a2f0c207028205542f0462b9062195a2ffc46f008517ee10381d70a15178632a85fe8b43063c0c8861e8283013402583eb028203fc2d0819d8bc206740cf860e8bc3186c0cd864a8b43195c41d8653028203fc2d0887710f2012c0a7814d0bf5168606b85d710ee16842f1814d0bc1168614d887501ca010c43b846f098e11b40a080ff08a2012c21b861f02d205ec0b7862b0b4121e6228860e90ef050407f804d086a09fc22883d50c8521d6025805700b2015402d85f50bce165c2f8817b106617941ea85ee828305042e0485588020fe41db483b828204042e04141828217b225cc4cf09720fca306c11703ae11f60b78160843310d421b81f50a7d050642a847d02820864417860c843311f442a8141009a012c1f5883a8283040c439821908fe12cc239805701ca01340a781410c6a010c14b88270c5d16ce0a7862c8433039402b810b022210ec21b8125088221cc10c810301ae053c2e78635019a0d942d9809f0c6521ce417863a88fb11f4309486b809a012c1f54855886e0814092886b08fb073c320410d886a11dc264847d10aa0432435c205086e04940f9860e8c5700440678038831f065c0c7862a8b5f065c320415787aa197206bc15710d5004e00880130b36035c2d7486b90d6184a438c19f0c51055e0ab804d009610d40a2800d0506193a0abc85702ae21be1ea86208cab012c40641578096051408c865710de18040ab865490df013402583ad07dd17862f2816b0bc121ae435886d90321702435c1cf01f61902434c2970085210e31581cf0b75208e21b81a5108517ee21b85fb10461872433c8670bbd05ae08d816a90cf075c31448658236061a0bdc43702f605a23f8c1a707d505e602182af0fe211ba0b5c43702f205aa431c40107f20eca430c1d7015d217e19782c5069a0c6a42dc04b10b5108620784208377110421f8435086e068c0dd804500ca03140fd807701c521760f8820890af10dc42b485b808a070242cc43f086a10ec1ab835f05620de20bfc09b0af100ee032817f0075215e09081a902d921561b0835690a7068c0a248518842213e21c84bf099e1332426c0030032038c063410f902e043a425c441087602741094849834e20fa24bc1d10425119e2338496908f068c40644c3886a10dc06480c5088210fc004800300ee04d40bf80e28937133c24d44c1898613022dec5d3103216f2249c4cf092521161a88456908310dc420484381f6080a420c16b02d2002402581fa903303e440c40d7886a10dc03b80d7018d20fe15083ea89af136426b8456907b17341ea85d886b30d642bc4815854e0faa2fbc1550bed16b608c81348b57011440a45918b5a16ac2c880cd0b2916ae06980cf0b5516b62d685cb01a2165a2fcc04d07d516662fc85990b3915f60a5814f0af917e60bb81730bf120ee09f86129073017402c857a8b3305c42cc47eb87e610e43f584b6906f103c234c46908ad00ee011803a812f025c41ac0190075025e220843f012e0372070c441087e006400d80e090670a7441348318532193a413c43504fd121621a835e827f195c242813e89cf018414a846488bf0a74028413f904e04fc0d78441087e10dc21a8203028a0134072810301f6003408c80df050620c422f85e70b9e167c2fd861d0c6a18bc067831502ea139a22fc83307aa064c2f785a50bb2197402e80cf0536117a419c441087e037c21a859d0bf217342f286230c4e05dc067831509cd20c607f813f106616e2242c1af101a20c223ac3e10ab511960218475037211942424831906206bc0a24833801a10d402680ff05060f542e14831800a110421e81af1062060c409803e906310dc090816c905f10dc1068124905b069440d482b835e080a414c3cb0275209e220843d086e061c0c581ab104520960c58823823605b2410c2a306bd207e23d810c903b042c40bc043102e11ea231c437086a031222fc073008611bc238845f08c611ec23b810d069a02c240dc437040504fe21b813e89b7017c33244af89b6133c2574819886e10d440c413f835605a209bc137000a04fa40cc07d0191205e263846e902b008401d4813886e204602280470405203e0d7880d82320512405c007001a04d2265c01f04bd131622a846989ae11a40fec4cb087107ee21b8435019104960fe804b03f5048e09181250819119e23384c4892b130c24a449989b212621c5c43703ba077c0e38166857b0024005838a856b0ad402482bc9013105c1cf844905c1201e001800b0475201608e811b1001200e40186908867116421948038ffe1a3a0f0c43703ce0782400c43703c11ffe12986948ffb040404a44a9887212a426184d0823f047408f840c859f01ec16747fb883610c23fcc26700691fde20a84328feb01a401a47f384c600d23f8c4c7091d1fbe0d383ec86b3162418a858c84f7086c13d435786b201341ab425f80d6097c01a427b853a09ea3f6c4390412133426784868fd7136426547e9881e10841c887e7897e129e26784a685670ac415980508fcb136426b47e38106030a3f0c40707fa0ecc1d787df836205123eec2f905ea1582211c40f08451f6e16482cb001d1f66197834d058a0c6220fc40f083d) (q (ReplayFast.packedGroup 6 0x55e0ff8619039e171a082c3150332073c30c40138c42004c08240558cce10fc21d8054820b193c05ac3d50cad01561ba8665086a10dc0eb84510a9a0d9c2fa403b8002161a009c849007601542ed85cb00be004c3f840558fe22124310803b054e004c02a8105016a17cc02f81f6820b196402f85ee816b075c21d843f06ea0c540ff40558c8a017c2f5403b8076065c0ca860e807702d430f4013854e0a44021801300760152038c3150c7d015602481a7038100ee424843b087e0a9c1ba80010882084c0bf80010076026c2c6403b800200ec04d8584807700040eb809b06b207fa009c471099211dc30f86230b9a189c18a807080030154000803b086e20ac0098001020a06ac0d985dd0cae16cc1ea815c820b10dc01d82030001004e0828001800200ec21a84370026174c064800b02ae0a0432141578002004c2e98435086e00ec06480090b72183c42b861f07aa1f7c32b40138026015621a8001007610dc2eb80c900160a0201cc2a504e9004e32785a10026215c43786568027055c40c801301e61702009c0550b5616840ce805502ae05ac00982990cad004e420816f0076118c06585a31032010c23784c708da08340a780130072166c0be85f6841b16ec0e7860a82d705ac10640f781ee17222eec62f0c3a0f5431b45a18b4209d430985b9829e015431645b38c3a053c30445a180aa00ec21a8437009e055c06480090c5a053c0a28612831f063c2d0861c82d720641ea816a841b206410645af87aa18922d3c6130aa3073c2e0454f82d608341ea85498c2a0ac60e785c2841b17240cdc1cf0c3505ae30481cf0b71055e00085d681ef0f542dc40558c8200042eb88190b8201540e78612816b066c3044055800200ec21a84370bae03240048852805f03cc07b85c710321772000c0b500b218b400080b500ae05aa000c0b500b2015c2f380b50002015c2f54001807602d402c805500b61544106854f0346206c2d3805303ae195414f800108a2055a000c03b016a016402a805b0aa20834029854f0caa0a7c33380b5000210d421b802f0a920ac40ff454f8c8210dc21a80010b4e075c2a8840107f20edc2a7855107c2050c30d45a7816a016402b85e7016a015402b8600841b18c432286650b4e114433183d50cb20a8c10645518aa20a843f880b50b47016402b85e68aa302d402d805500b2014c01d86310c8a169c0d381d700a20a9c0fb80b5000210fc21a843b086e00bc2a481ff06160dba10cc2070a7d04fe0f98218816b02d42d18551027e15440d985ae8aa300042d9864103ae15422d9c5b310ae187c05a80010bc3110421d81f3042a0862073c0ef01ce17aa2d9c0b50b65168e05a862c8aa310d421b85508acf10d41f08566841b209c32c41f7854e0a84331415f8696057c2f040b5816a068c01d8437040607da0ffc435086e0d442a641f78c8202d442b8001086a10dc31081d70aa103c607780f10c91057e155843f08760d9c1ba8435086e15340af81f70c3d05ae01d81a5086e07fc10685e8816b02d4082c03b105902d63208105016a20840b541058b4620c405a82a10ca102d632080b505220a543f88656816b041401d8435016a0d7a306c1a100a102d608282a7033a184c077804308e2132424082a3016a193a082c641020a168e3f88830820b04143204287850e1faa23ec02b0479041641880ef05220a9432786130336010c23884c9090202d60cd8049050a0a2432685a3021a0094310860d007d02c6304810d0b3501c604a80ef009e10dc004807100ea05b405a80b103ae11f2000c105086a00ec000835e9067019432a463b886a0a0a000c001020a0a9c320863b0c5a04fe09f814f0c2518ee01d804f086e18ec000c00100ae17b2410c29f0ca119560d180508c03179408685968b4f169c0868624800310d4082803b1042000432a83d50c9d12160d183ea88c30a9c13ac1b107d5067e15387f080030414000843500762082000c10504ea18ac325800082d700ec24240018caa067c0778621000216ca089c04f06bd00060218437034205ac086816902da05bc089864f08e21324230846f098e11b430085a3002a000232ac10504ea195a2d8c1910336182a13ac435007605ee153835e820b0414329410d834205ea056c3d30fd5000601c8275015a0002082c105021a16c432a813f0c811956082810d0b62068c41d410d821a195441985b38b66184a419c833107700ec21b863b8c8207fc106863a906704142d8481b853a01b40284655886a013c13f45b5809207022d7c03b103504163298105009e0c5421a827f0362069c2d5c62f02bb053c30a414182e617ea082c105021b0c543274105854a0faa01dc03b00ae016c2f888330bde050442b85e510d6035e1ea85f48077035c2eb8105021a21ac026803b104e18aa01dc83b0282041408185ab02ba039402184710992120432081d7007506662e383150b85043608081030282215c07285ed021a06622d5c5af0c9506662e086210c8201cc43041158caa066201dc0cb0bda033406785b50b4600ec2d581150c0120ee0a0864b90ae1882082c64b02ba035c4398104906316c4329464b81fe21ac32986410b63114432b41998c3e0664325447d8bca03342d84115822a11f22efc83d0bbd19560cb88708bc30d9c0bc415d8c5a17b421d84410282013402583eb027e) (ReplayFast.packedGroup 6 0x218c13180b1039e185c14286108163171414285be812f015403481a7088210f40b040738026130c02687f080ab2064000857f039e15da009c0130bad00be08c87de8027190421d8441005e08540098857086e015431785ef0c46081c08b4055802600bc21d8441042a01cc04b80550c96075c05880b300e6075c058806b10ae11041fa8401087a097c01a8267073e03840c1803e81c3046409d40b38882215c21e818700d60fd4200825f006a099c1cf80b307aa110421e8187086e18dc2fa85990bf502ce08c8138815b0a4c14c866480ab004c017843b088208540398857012e02b40eb80b100aa02cc21a80b5808a01241af40b390ae10ec220821500aa10fc21a803501ce10d41858356815b10d421b861d0c5215c42f282070aae02b42a3405582fe01540eb86350be6081c0894097802606c441f8096816310d421b801b003203842c8827709e5025e00981b1005e10ec220821500e6215c13a8049009a0a9c04b80b30032215c07780b1048a00d2058c0b10ca619442f6831500c2057a039c85700e61184082402f82ae004c00080b50b1203dc01780b5000216240788012816b055c0178013016a03c407bc0690346215c220843d037e211c07b818882d3136c2fa40f180d2068c220843f086a10ec0e080f1042502d6000858f0002215c05a4157805e004c0d1881481630a4c328402f8c82004c42b802f0cba188c0eb817b0cba17bc21f8435087610dc42483750cb20d9c1a9854c805f004c017815700d2068c42b8441087a211c05880f702c306240df40f780d2068c20083f9003200d413383af029102c6058866707aa189a058c05508a218a2017c0130346215c424802f00d20704220884700d2068c42b843f087a06fc0c480191096037401e402f800216040eb80b0802700bc00985d30b9e110421d82150b96081c07b85d2805f00bc320410f803a00d207bc437015f07d42a3402f805e043c057861502f6197408082b0815f043c025843b0882004c10a802f086e02bc08080f702d205840b7813f0b6203bc0b5820700ba09e4232416b9086182a0b0c5e3039e16da07bc0f703360f540e78608822710d421b853f062a0f54333410f802600bc2d880ef086a044c30a862f0cbe17bc103816b02f619740b0862f0bde017421a85a50282033c027835b07c60d84087417b88a2197a0b5c62f0bde081c21d8441042a10dc311811783ae151a089c43b0882004c10a802f022e18b405781130bda16c4103816b0c3610041fc83b708e905ae10380ef086a195c0b0c35f086e013c14f816902de05f4273814b0c0902be009843b088208540578652822710d40898141888210f421b882502d1045e21d844100260854017840107f218b41db811703ae10dc1ea85f5040e151a08bc6290bca081c23a41058002163c05ac3d50b0100be0178437035a05b408d8013016a1854317814b0c0502d6009802f035a17e421e8441035a10dc0b4816d0236062c0008105054e014403180b50b05041621d8441042a10fc21a80b3016a018c02882a106ea041430b85e302d61862082c43b0882085408b8105027d045e0a5809b0bf902d6000857d0afd02ce000843f086a10ec21b85830bce18d4031831500a20a841ba863106ce15540f8854c805f21ac009802f0c46075c3178441086a10ec10a85ef040e05ec21a84370a7e0d4c32e402f805e0a8421a835f08761104009821500e6178418a8105013618fa057c315027d025e220843f087a10dc0c380df012e075c05780b3062a17cc0a085a8816710d421b853f0a1a081c0b98596815f10d421b85e70b3e18d4067831509e5025e21a861d0b3a179431380cf040e0c5427b4073800210d421b85810b0615ec1ac81d7043100be017860903ae004c3058441086a10ec21b82150bc6081c29f831502f61862017c013005e16c422084350876085405a817b00c603bc0bf81d7022e065423884c908ee12040b0816f106a025c06580b3015e01cc0cc4195832a18c42f8866300ba21a20cac2930086018402f85e6812f018c04b417f887610fc1ba84350c3a1794313862502d7081c18a83670aa902d621d84410026085421f843501be05ec220843d030e10fc21a843b086e0dd40b581d7016a0c54279854d0a7e143401b81090b2d05ae2ce82890c4900be000858103ae10d40bd80b0802710dc009804b005e176443585df021a05b42ca8005000215e414582890baa097c2ed41578002163c228858c80ab0c54228805481e30284073c37906ad02d62d482890cc502c621d843f06ea000421a843706b216342c5857b06ce1532017c6410c9e169c00984410876040401d809b042601c409f40138bae190400981a1016a00bc073864f02b6154405882890c2d00be3278437002606840b6802f007601a402882a9016a00140828035056607d40ab40e780da0a7c02840b5886e004c0d080b502d900be32088490026068421b816d021a00bc05a864f07f21fc4024810d109210dc0d0816d000a056c20080e707ce00d41d98263039e1844058828d0c2d039e2e282890b2500be000802f0b1102d60048094805f00042c582890ae9004e009802f01ce177a017c0b50ba6067c01740b5833e03c2009c64f0c42004c05a415d83e613c2056c1d5062e0c4c05640138bae004c3108641033e21240eb843f08760dd40ab81050c9d))) (q (q (ReplayFast.packedGroup 6 0x77a0e0c0690381077612b869b03ba1a72041c08306450616031818489670b1c08b44ad81fa0dd224ac389001d0f9e24a814f09590f96272812f09d906461f2804f07cd05e60c8806102f112c606980cd0d5d12b60a6873c84b30934346425184a21eb412c87ae84a3093c12887c487f30fe4210407181d2044201dc03b00e1095e256825504ae1f12256c7bb04b21efa0b5c16b097912ae1c0815e876b0e6c14443b1876a0fec1d844a389461be406886b48947034c06686aa894312843388669019e19ba250c4a10cda034433944a181a60334335449f87ba113a24ec2c103b5125639a81550ea512363ad87c9074e1f2a104c1f308ae08240cfc19f09c5122e0a7814d0e7512261c083b2890b079c0ab44818692039a1f7c049008e0fba191c323019111fe091814488f7086c014800e8103020404a447980c600d223bc237004e03da139c273022911d621b81e5089d07561be81d48783089c1e081d48423112c22480df042203721e5c38107950c66197834f063108d61168235001d082e0f9820a88e70c0c1924471804a01021e5c3cb020911be19c82b088db09dc3ec446585fe039a231c6d3019e1a7a230c37d039910e613b8318886710e421986d501a21aca21cc4390ded114637f871f019e1b0a220c0d3019a1ab221cc6cb01a61aa2219c0cd019e1a82094c0d10d71049e0938129081907de0fb81ed007910c61ae842f808a0aea216c06d05750fe626b84bc87eb1f9c21043f3881e0ac21f4c6f10de60e9c37243e38056003a0e1c049008e0faa07cc0f900fa02520dec1c3008e06f21ebc53b07470f0c29b43a1861a05a21cfc37b039906760ce84e08727125426e4391861a0d1c1b9438f88b6113a1bbc34501cd0dd603b80c086e3039c1adc40702090d660d5820086570b1c073432986020c92121c067057508e611c800704850c9e09f83fb02bd0c961a082c702710c7624984a703aa0fc40ed4317846203c218ac1ef02ad0bae1a182ea8627127c1b542eb817a045a174c23110110b9e1a7831c85cb0e141c1800e85c70b1c08642e1811a04e2169c2f505610ace427841e8563213c21142a990be0a9624e84c108450a861be83da85230a640d6428d800604d2145c02500790a26013813a850f0a841f4428586461f8a13cc30b04eb0ddc222837084bf01a410fc01f0fe506fe0df8219809e0ae210bc04f0575084e03681c08423008401f420f834a070203ac0750129083603587f8840b003411e4203835a207a0c2c019007906060c2844b030107fe01181fb80ce00f20fbc067007d078e10f821d0819063e0c7819d06d5077e1dc880283bb09543ff41db88260b4a0ebc41107250756208838e839b10441c8417f899e05fa0ddc4cf08f106ce25d84ac835b131c2ff419f891612220cec4a30941066e25a84b0833312d42554197896a12320b5c4d902d50656259847e831f135421c417f899a10e20bec4d3087105ee268843882d712dc1f94169882a10ca0b0c4150ff5057e20b83a082af10dc0ee413f882a10b209cc41905c5045e21a8326822b10d41944113886a0caa086c4350649041620b839e81ef105c1d140f188320ba2077c41905c9039e20c82e081cb106417340db882a10c206cc415085d035e21b81e2816710dc0ef40b1886e076a01dc273007502b600e87f480e700042c540718002162202ac0db089a0362021c217088e083a01dc0131046004c0d28437040601341f588550cae159c00981a5086e080c081882f00e21742009c0130c7a00ec009843b0882084403986388027190400988190002010c2c485c3013a028432d805501fa02b202ac65b1032170c00085890162110421f846301c6018c01a82ed10b21972021c03b00aa215c0c7843b088208540098043013a028405980d7009603f407785ed01e6039c02e820701c903be14b865281cb10d421b80e5018e032c40e40e78c660bb431a40e58012051206bc013007610ec220821510ae063c021843f08c6038c03180e501ae17b2072c29100a206c431540d78026118c065803b10ae063c05980f301ae0174103881c81af004c21a84370192002401d88570fbe1772059c86d0025010e40c80010b0620e42bb857b01e6081c05980fd0b1a0a5c021846f098e11ec088834d027d02ce000843508c6032c085847f096611cc0218291052e0d7c2c640558c82004c40c8549007610ec220821500e500ee02a81a310ae004c220843b087a00ec10981bb108e025e0c48065038100ee02a81a3002610041fc88530292001400481fb008a00ec01a80971092099c1d7409780260154429800903f603f440c803b008a0284072804d086e10d406380970b86196c056c2ed0cb9025e06581a310ae121408a81c1040a02cc0568097103902ce06b85e4812f05a402f85ae80ab004c02a864300021614220843f086a10dc04b810d034205b400480c701c6027431c4097815616f4307861f07aa0f5c32b88490c8a18e400085850ae6028432381cd05d60a1a039c277027d0156009805500d2110421f8435086e01cc08681a102da002406380e310960702039c01300e6025a058c01b088210fc21a84371099025e40c854e80e7069c0098055088210fc21a843700e604340b68009018e038c425809d027e09dc31e4073802601cc40c854900aa025c0348019006a21240d3881907ce) (ReplayFast.packedGroup 6 0x103c19e8850816f111c222808d016d0f4e17a83d30845107e091814687e30d0425943db83d2055a170c34905c10f0618383c087a712fc249849c878308c41954115869204521c8c45907210c6e1ee831a86570d04195438f882205fa0bdc33102f50df617f837284af0c0c12b434386060dca199c2510d210cbe1fe83ff0109056e19a815a81930b1c16580c886370e14098815e8173003c05c8548831f0d440c74319811a0c0c1b98055010604e218ac03501450ade04684728207040c0ab428d808a0ada140c0090519086e1408383043603da175c63b00250b9e18180f0859b0d7408640bb86860b3405d82e7098e044a173c343022e02ec00742b387fa0eca156c2ad0cfa122c39942ad85660ab205bc357016e0d72159c15502961a0205bc0b701b90ac63c1876f040e1c62156c75109161a12154c1cb03c509ce0fa853c80f70d1c17e407980f201ec20641fd881e0bd423741df820608020e2c2ad0a35069617d851a82f303cc0bc419b86fa0f020bec047008a08020b5c1a5040102ce29081fc807f0f3409f4039807e0b9c01c816b038a102c1ed803f05d6066c1a480b3081e14ac1a88423058a12fc25e849b09721f940be87d8833700fc01c816b08160bac1ed835105f214ac0e285230582103c21181df097e12f425c87e502fb0f4c229416b866a00e40b5841f07b600fc17c81e90a560d34162827282d700fc01c8333007e00e40b583db05f20d4429581e90a460b04139416b87b607a405e815703de103c270415b881e130a01fc3db007e05f428340b385de0b8201fc15b08160bac1ed837d038a104401f850505f20b140b5403f82b6102c17582a907b600fc0f4819b056602ca154c2a907b610441c784c285530c640ad42a1870e12520adc15b0a0e05f40ad803f0a6909ce21184bf097a126c3f283150635066e1a4808d01ba02ac154417d86fa0fc20adc3db05f2056c1ed832f0561056e29683db03d202f40ab8801017a056c19a81ef068610440be883703360d2c13982a0883f0b1c17542a985f20aa21f8c3c309c50f6e01f853a8633102c17542e7807215a2059c12f078602ca0b5c16b08450ac620882b08167107c3f38460807f14cc01c8537007e0d4419a841108b607a423481ef092d00fe01c8537007e10440f480b2807f00fc2964115811a0c2409c403f817a07a4175840b100200fc1738358807f0d0c05e803f02290bae1a180bd03d20bac08982e706310cce1998562871f0ccc197851e839b10440e64211836211fa01cc03903d202f41a183f105ce14341f884cd068610dc0f4838f017a084215bc04d056d00e601c853307b6149420981fd093211b2290c4990635147611a81048a1b0d64205831902250d66400835902ad133629d8039099a143419a84c284230b9c108804906b9143601c85210672133416944c7854609f21f8c0bd0686131c08a43db86720f6a11dc005001a08ea1edc3350662157a189c7d30e5e0d9c3eb428f839202c20cbc32f062500e60cb823107b60ad41478357007214ca1edc19704620a3c29983f107b50a3e1a482c7051e02f408982a30a4d0fc617b82f90a390ace17c852e832f065c15943db866a14b428d8277055a0fc2189c85f069a0c4a159c3490a1a0f6c159853b07b30cd41f942b385660fcc29a431985460d7201cc35106320f6420d803887b314b428d827707b10c662968539069a0c62236c46d0a590f161e2851a877b0ef429c45498392055a2a3c5470f420da4390454786ca0d8c38e453f8e3e1e7c1b387a28393071c0e4800e8a53038c03180a28a1b0b1c2864527843609f2059c2770165065e1a4819687e30d3418987d887b70d2429440db8792036a1ecc2ad0f9d0e2e1a4808d060e03c218cc27707b10b561fe82d5027d0b9e0258103071500e61c083c9007102ce19781fd093205f40cd834f05ce0c6405583f107b611a40ad80b28073135c01c83b2832f0c242934037806e065a263c343007e131a294c2ef0a4f023407840d5866e0352286c08d01c90ace198852884a7103c15940b383de02ca126c253049a1eaa27bc7e7083d13ce10d84f1805208f2275c1090415139619a833d09d50c5622b80ab062912be0f987ec87eb0fd40ea43d987b212bc27244e7889a0d1c0618800895312a40ea44e587c2114a18ec2290639138e09787e887530d44229437f86fe0f841d444e186a211a2263c34303d2131a1ecc37f07c20f6201fc03f03d202f406f44dd853a0dba243c29d04f906ee0dd8486839b0df425481cc86d7106c1db419d833a0daa26dc04d04010c4e24d831289b301ac01a42fd882a116422742a583e611520efc2fd054a077a26bc3c90702106c1d744d587c215aa161c3e10a71077e161831883bb077c0ee43f983de0fe2269c0070275134619180a6871f10541c744cf826603da266c40f0826149a264c4bf083d035608480d489870be41584431853e10c2173c32f05cd11961a28464851f0d04147447983e6115a0fbc06703ed020e07e80828033006423c428581fa0a1201fc4c3099200fa13fc27f04fa0b1c10d80e4899300140038167009e09f2263c0bd022e102c40044c3808e01240b3800d04f90a3e05e84b2832f05f40cb828e8977068c0a444b78012000c09d44b58232051a258c01d0b590c8e03a80a8825312c409486fc84af0d1409c41df84ae)) (q (ReplayFast.packedGroup 6 0x4e412d80e4814f0294053801b09b1023e1638341011e01dc08942618832103421f8138845b0e24116408b8692101c0458138845b101c1c380890271061e0c18023030d0856295813884170d3c10542118fb604e20dcc0470431025e04b8182826b0d2418c84b9011a0c0c068837906e60094041813483670c7426441b1861a12520cac067057105e611b847701c905be383874906ce1d1a09ac0dd03ee015202fc05f0ddd042e17a84610676042a088c41b01b1042e17a849c820f017c37640f3811a028a075c2c70fc503a620483ff080a102c1d982110a9903861e78231060a04fc221844506e103461a480f0819b0fec1fe830505d102fe05f8462818b031406880cf0db1031635180cd0d6d02fe27180d3019a1a9a05dc73106d21f52005c119003a002c01a407d81d203cc38e407183ce02c2030c2ed0eed017e3cc82ed0f2d002e25a800b096a007402f400b8016046400e813b070204d202fc1191051002e25a8119070601f4130811904c61f840a281b1031a013c025880f108e06a40388397046a149c1d7800b018a149c07584d7046208b41c684cb04c20e94122805f0176159413a834b06be0cfc08980bf06c20384030849103660f1c20782f509fa152c19e854481c30d8407086e0817702ec1af82750ac9017e29380eb09ae08c4116838d099609841d2824506d2159413c811106be01dc05d831f0af21174085805f055e124424781b3078e0bd427e8107035903ae14a82930f71038638d81790e2503163e387b507aa1daa005c07d00160274075400b84c6002c197407d84c609842658119003a203c04d807d018a211c0a284b50fc2010c025804f01c208c4293810b05621594088c2790a8e0d7a085c223046215741e98552818b058425a400b8232007409d8231073a002c258807d04c2132c06240eb89961e22062c729101e211c25a802f03a607ac10a845d0ac9002e2588261099604640d48847028a203c25a87e10016012c027818d0ee61e5410380eb00ba05bc0dc8483032a042c08880cb06c20314192851d03d608542228527059914762a982f10f7501f608c801d00fa1472038c0710de2026c3c740718e4e09842b68119108e0514407818d03621de43e2805f01d20da43cd87cd040e0a5440b80708adb132c3df451d846a04ea1c1c01d0275002e08c801d03ce0a3c09d800b07060f7428e8034859f0b741674023804604ea2b2c7dd0ada0bc42b240f581da03d437145638b061cac1b183128867150c21940358ac600d22c1c3650625115e19e84568b0311242a8c44306f112b604184ad0aa204e22abc2ed0dd50b8e18382e28953104425441d383a6029228ec31b0a3905760fa815c8a63201c2ab44e78a6213b40848514811f031c08940898112023c00742e386820b8a21cc3310871119e19f84668177002405d429d88ba0d0a02bc05900ad090e14e82428957019c14542d388260b4a05cc1e9017102ee00180ba86330d1c18c4489867e139a125c1370276046c29740918122092c12782470d1d092e3d582550d19024612587ac8117024404582a0835f06bc0a44317860e0c5a017c41b09ae122401784aa8aff04241054457882211a20cfc1f110ba067c22b457d868a0c0403ac08100ea04e22bdc22b01cd12e618182e0863b0ce418e43cb84460f2a171c32b09720b8a24fc417093d0d0e1a2834287a70ce41e9424b84961eea2bcc3790996028a2bbc12f0a6d15d6207885083b70bc40ed43ad8692038c02a81e9019103f61d6846c818f030406380fd021911d622e8474885f013421741fb804207ea2b9c5730aea19e40a687088aeb05540a586768ae71c1433a814f0e0515c60f680dc8497092c34842c187ba03da0edc2c104520ce40ed456783a610ac0514563808e05121f1c11907c512160d4884703110a0e188828282db0c441af416782da12140b340ff81fe02521f1c1e307c5018603082ae840b0a8c102455f82720b841ba454383e607d42a1452183e61482285c1f303ea142a2a0c1f50a8107860f381e08aaf00a40494555861a04fa0f0c1e101f602c22a8c0fd063e03122a7c01f0069092612487ba8a0b0014006823e825304a4282435b84620d6c232420b841611e22a6c3ff08120eba231c4630d91138e35886f501a21b4a251c4a309c5151e19f81128a8b07d4234417f867a05fa27bc4f703a9133e1ee8237099d01960c48065007907660ec840c8a0f08a40ea43f98a6204bc283432187f20852110c06700c609ba102c22106420a0a081c0050409016e07e810280af016c02b87148a7f112422580de8a7b003400281e9051d14d608c828881870cfc1a380c28a5f112422681868a5700a40734439858a10e2290c1f50a89082e0cf820a8a3f104c19d817e8a1b1164180813e89c7138c35145058d4a1b4406786da89c71b5c06786cc89c30de40368373053e0ae226fc11f0511137618880c28647029c0808322899b011402682b8898711741a2830306e6028c09c84bd8202020225cc29d0a4d12ce22e8499868a126224bc003092d04f6015800f045e04f224cc30306f1125e005823c8553003400582a8826b007409d813507ba041224ac45906f1124e2a3853e89170e041e4815e835304840d4814488df069c2da87ee88db06c40a4446786aa1374086446188ce108a09ec02b027906660cc84de88a7) (ReplayFast.packedGroup 6 0x92a0cac2f30a35063e19680e705450446330818e8087044429c811102861d540d784bb008500fe20d803e82f712d41604037806e14ea0afc26303650286050815e82b71164053c3a1061a12541b9832304ce083405380030ff90426112851a82030a140ec40df855213c205ac3e106fe0664152408f811e0a5c14d87b8811f1edc14c87ca80df1d7437881cf0f3501561f283f902120b9a01dc19501bd00de01b808f02b60d1401d853702020b4c111803707e900ee01d81a500de0f0415882b2807702d4296817b00760d1420c805503ea11d41ce81be83eb02d4296817b00aa117416383450a2607d418182b7078211cc13b829d095a119c27782ef05722044228417b816a14b429b82b7020102d621184c10622103c05a40bb82f602ec189424f849e146a13dc31104f508de11b831b079e08ea11cc27b056a040c11c849708f60ca2083c39b0471017e02f8106833b0d440ce83a885ff0c441ab42fb8122146a06dc41b01b5083e0be820e84cb09942ac429587fa101c1e483b30596102c2018419027e0a5422183e3091504ce0998131001d067e1a8819e81af072406b415382a60bec34a81510d050bee0ac814f0eb9054e3bc868702a61d4a030c0610ee90be63ac82ed0dc90b9e18e851485af11342248189031606840e0425f888e110c0de885b0c1a062202dc05b06bd052e0a6814b0d12097c3b64013824a004a169c08d05cd018603086e680bf155c02f4219842601b410c42cf809e16d2160c1a90976060214ac0ef01e20ff4222813e85270a6c3c6427385ae0b3c1354265836e143a062c0c50df6031422086ce847f039c1178088846f0f741c2813101ed089e20384cf0fb507ae08f81ea84370d1418182950fb608bc073417582ea1d9a0fec4130a4907de0db8508825f04bc28441eb824e01920f2c1650a79075e00f823e83ab0034269419b84ba09940734101871a0e8c22983c3020204b421084bf094e075c1138223071e07dc274819b09c9074e11980f0837f0c0c1954101820201520cdc2ff06560ac20bfc185051609aa070c34506f9033606680e081170c1c045417b8696158a0bcc05b06b9040601d841d07ae05e40bf817b0202108425f84a703aa088c0e9417b82f205fc21084bf0936129c22e834702f607540cd82230a360bfc1be832b069610e4296417b884212fc253817a835707d4289417b8a0e14920bcc03b0a6d057e2658141813a03c2085c27306f103461f3830b0cfd02d60bd852c807707f401d80b501a201bc17c40d183fa02d41ec8532816b034401d408f8a4a0ce42ba403b85a6042c01b803b04620bfc11b403b868a015422e8417011e07ac1ee849f0526100c200821b02f20b040af801300ca06cc40981a903560a2c01d8140811f015404781bf0965023e181805509660a7414f82b9011e0cac05a408f806e015422e84b3053a0a7c15c806b098613341a5822f06be023c0f2832085f30be417d4319889a062a17dc2fb0a310c5e0b2806485271174149427d809a09f218ac21704250c2e1f3868302961a1a177c1fb06f109361bd83aa840307cc2a040b18162080407dc0b101f62002124c04f09b5060e124824d03061eba124c7c504921eb20c1c2470f7d01960328182859b1e743b483d50f4d0a4e21a829284b3068c23f42518666094412c82cc8223116c08842d1805208fa166c2510d2909ce14f8372837f01b40df42538332115202ac05503f906ce00c825f0315015602a803702b603440bfc421097e103c0bf84ee80ab00dc02a81b3059a0fd429282d10ae907de21084bf0a4a147c27741b38a6e015401b81b282030a8c2ba4055806e108425f840f03ee040402a8319006e07dc080805505de0fd41118237865608da02ac41d011a01540d24101806e04041778037011a0d24078822307ea09ca0fbc53703ee0d14181803709ee088c078832b011a08de158857483ef00dc29b8253084212fc27b8223094e074e1c5831e820313942ba40d181a2037622381e9026901561a3830b03a603e406e8055088e0dcc1bc810103ee000c04a40d1868e0234181831701ba034407c82370a520c52129c4ef04a614ca0d9c1b30a490c7e0cd851a84a70cdc129431d825e140a18cc17f09d906c61a381b0819b0f3c06642cf843a0b3a13cc4590aa900be1e4802e819303242af408f811e09f4026837504f1078e0f1802904810ace01b857481170b8404582b285c702341a48570806f00dc1d142ab8886111c0c14037806e0f1403781fd83fa14920adc15b0a6500de0858037078a10741dc83d705560b4e18c82d285570d1417f855106b509de22e83788217103c272884f064a108a01bc3a3078a00dc08582e30561042e18c8037878a0e8c16982e302160aac207850909de09dc01b42e384620b1c171846508610b4e169852482170f141d1831d07720f741ad83c50a4a13bc1de83cb02150c7618e83b9042e20fc18f83bc863b0c741e18272864b0be4299427385f215a20f8c54b03e209ca18fc31b028a0ec218ec4e507e50c6619c833d09f90bd63ed82e9860e04e4183857b011103a61fb80e8859b0bd429142b1867a0cc427f42af83da127a151c339066a158213bc2770a590a563ed8256842f011c10b42578112095a067c6c70e02033c396406f84620e2a020c04100dd0a4e19f844e84f30fc4151808e84eb)))) (q (q (ReplayFast.packedGroup 6 0x33403f853308b202141a580e0810b07cc22b853680ff00dc182857f06960d3c15282c70156021c06a407b806e089401b81d104220ad402ac533009707143c4404382921d5201fc45f021900ce3c9868b049e1e5a00dc03700f60ad2005c48d016610442b74003806e111400d87f7043a0d1417f813f08360fec1ff83fd069211342248043000600cc066810500560c9c0ec8281021e04f4005809b07de071c0ed403385fe082c09b8033037a0cb422682c506a61d0430380b308d2099405581ef02ae01fa019c3530e9d006e01b821d06920d140218085019a006c09b803305fe00fc133820b02de14ca01fc037088a00cc00d8085019a00fc1dc804300961342019c0370692006c04280cd088a00fc1a2843f084a00cc16c82df04c611c41288037008604dc0de80a301f202fc02a8572806700dc2128085019a006c222803f087e00cc05480ef05b6094409640ef826603ba096c037026e010c0de80d0815300dc021801b010a0334222803f0772012a019c037010a033400d8043088a00fc1dc8349030a099c04e80ef0066012e025804d015102fe09b80bf09dd02a61a48137037a08741a2832d04160fb40e6826505661d0a019c0370596102c04280cd003604dc10e8349068a113402184dd05fe082c1ac8533017e04940ae8492803700dc04280cd077208741a48345065a113421f84490086006c212800305960b6416d80a9030a00cc0cc82d70fb6216c096818709ba06d40b581cd0866067a054c0a3012a10bc135401b806e111404280d907fa006c16f8263015104ce04080a2810b08741a282ff010a0ad40e2834f05321f42042c3450a6501fe1dd85208007000c00d821d068a021403f8037089a10fc02184b70276047c08181190236071c20d842505fe04cc297885b08de02540ed413383fe0614137407f806e000c00d82df088a021403f815f0516061425580450266028a0afc0370006006c2228449089a0d1416f808500fe010c16b818b01460c5442d8133812a125c01f826f084a0af4130407f806e113421f84450892010c1ff81bb027e04ec0af80a300fe0254022885b007a07aa042c037088a1124226800300360b7c21f822f010a0ffc0e481bb027e072c1cd807f02be028a042c037088a112400d80cd045e0d1411882df043a062419381d90266026c04280ab0a6607140cb4189806e10940df401b806e039c226844906ee03bc2408043003607ec0158315041a0a240c5402b806e033415a401b806e039c2228377031e120400d812d00561fdc1dc80c5019a00dc0218717039a139a062c53300cb0a643c5402b804203ba013c09d03b1008604e80908037120400d81850121006e01b80e708921204001844d00ca010c0f581a103820242001c03700860854224844d000608cc077801b004e00840f581890342084c0484003842a0d1400180ef0036096a001c215068a0ad401b8215005600940f5801f05be08741a480030086216c26e80c509dd096e01481ce83a700dc22c8495099a091a07dc20d03b903ae20580fb01d62002044c30705921f6c04481d2821b0ac40864187838e0ac408f40c78562087418382c701ce08ac0638112822f061c08c82aa8227044c2638116818f01dc063827d06e9071e00481c7100a046c07d84dc84170b9c1fc8055041504a612a8688818b04a425082550189091e1b9810b02d906c615882a502260ddc1398526832f0a640cb412b80ee1372093c1b1006d03a61dc82b7006e106c2868231077200dc15b841b0a1a085c0748407107e0eba074c2d3056e00dc168825b077200fc222841b0a1a085c13a803f088a10ec1dc841b05ea08b40748277048e049c09542d3877200dc15b841b0a1a0ad2168c3b9006e0adc20d850d04660ad20cfc4f50a02067c27c410d843a0432118c23105690b1e158821d02710ade12282310a6e0a8e1dd8538848b0a8c29c4031848a00c2151c3bf0a35095612a851a85330bdc28d4117822e14b2089c1130a5909ce1aa852c817b02f4296421d868214b20bbc33f0a5900ee225803a82eb0b1c139417387360a6202dc2b700b504d610e82a2800f001c09a403b889200ea080c437020105c60b981750d7a05c435f417582ee05d2160c2d105820fa2168c3e905da1f1a160c2f905da0e9c3e242698e2e10ac392418384d2060c28d41738e721aec0b9873c85670f842b742b1858e14b2154c511036e156a086c10d0a590a961f8852c85470b74168429d88b2126214cc25d08f907ae2248318837706ec0f541018376040206fc1bb01bd078e0dd81e284b306ec12c42778376137a128c1bb083d01e60dd8078824706ec0914247837611fa093c1bb024d047e0dd811e843706ec20641db824a017c1008521069a123209ac00d04350376422839303b5016e08a840b06120d2422c80dd026a0e44085805a83d3091c28d41bb882a00da06ac4eb0376035203dc34703d100e621b807b007107a621b81e88497071429941e983d20bf211fc7a906ca1c8a113c227047e04e205cc1e501710896187804280f707a403d417782e605dc39c4091812209ac28d4211861a010a009c4370025050e0a1856a841b21940c541f5825e143a0f2c1e500710776078801f0421010e0e880428047046401141d983ba146a0e7c2b505f506fe1ca82608367094428d41a5828614e20ccc18b003a) (q (ReplayFast.packedGroup 6 0xda019c01b000a00840358049008a002404a80a50126049c1ae80328077008400d806b0476060a01cc05f02d20b0424640218042021c00d806b0006057c000c24b000100ce03280728043006c001802100d6018c09c8045075a057c0cb80d48043040c00d806b0006057c078809d00a9006e010800d000a0564027801b000607240228033007207941ed8443010100ce002800900760b94019815900420034027801b000601b40e48437008a010409682470562086c092815a807700ec1e8803280f70034002804f07be00e2033c12d06e5010615a8040803700cc01d83d100420114004800505ca08ec048806700de006c07b8449056a01ec29f8081848e02f203dc23b000a0024172801b01ee11240108033012201bc15a8373089601b4002800d02b20a3c2a4812102020494156401b804200cc11d809100de0e6400d808102b2003400280210392046c004804509120dcc019843701ae0a1403d811e810308ec0e7407b824a1342037c12d056901b60108005017e056403840338076011c0d980450476000c0ec82b5025a0dcc0ec82b500f606cc074816f029201ba010c03b0042011c0ec806d0292054a010c081008a01240048033010602541ae80a300e6027c043802106ce0552041c081056a00ce022800d025a00cc00182470562032408940338106011402380fd00da066411d803302c2059c0848771036e02ba041c23b012102061e8803b82b2020408380e3001a001401d804f07bd00ee08380e3001a001411e811d0102110c02b84490092024415a83730162020c01d8009000a12f40ce80b3012502c608380e3001a001411e809100da020421e811d0246047c0684081829a041c07180450102141409a800300ea028a040c14d020e04740248045008e0024002809100da019c058820d088e11340f681e700ae020406080fd033a00cc04982b102ba091c0b68353019e0a640b940b18122019c036814d020e038c0238159006602c40b38147026e03420a3c1a9101a05c2058c1590816002400282a1008e00340e18147035202c406b853d088e113414283730569055633d8255006d001e00384ee829b002400282a1023a0124023800d02b20bac09183eb028d041e08e8009000a0a84024804707d60eba04fc7bd0d2609543e140018f121b74000809d013e041c0968127093214c40484107804214ca039c10502e6017a010c02100020a62010c78900021b7404e809f03b20494039869900421ecc08382dd02d61d2c0aa814d0efa09643af416b873609da010c7890dba027c1118020820f041c3a58155029a1df43af88530976038c282402180421e22014c161045205aa000c0010d1e00a436e417f82fe060203dc07b03bd00de1348036812f01ec04b41a180f60aa202dc05b006d00e601c8036815f01ec057401380f6004a0cfc279006d056e0ad8036833b01ec2b34199846e00da0cbc295006d063e03d825e831708e401b418980f609920c2c07b059d05f603d885a81b7036c01b417580f609220b9c07b040102c603d80b0819b033401b415d80f60572017c02f006d05be2be803682d701ec2a1416980f614820b3c07b0a15058e03d81c082c301ec0f8415f892a00da0acc07b02f9045608a803682af0b5401b414f80f60d620a3c36b006d05160b48036827f058401b413d861e00da09dc30d006d04ce09f80368263109c01b412d88b200da092c425006d047620d803682330c1401b411180f613ea082c07b024903f603d81f881df01ec28a40e3879200da06cc3cd006d02fe03d81bc80fb0f3c01b4079885600da02bc0d9006d00d62148036805b0c0401b4029813a1e22000c037005a0004187826e802b01ec107400180521b7401a878901321d5c01b83cd079e1e242128001097614d407e8251035e052439f86e900ae1e040c6801500fa00c423581ad05220a6c3bd82050efd00d601b83cd034900a60a786dd005200d401b80cd0f1214d4000802d02b21d8c212817504ed00d601486dd02b205543a68737006e0f343c4842500020944016817480531b7401a8079005202fc01b800d02b205543a683cf048102fe01b803502b205543a680bf0e6d01e601b802d061e024201ac6dd006e1e240008159006a01e43b18425076a04740714079806e046429a8397096a106c03c8234806b1e240168035013e09c201ac0370f1200b42158090803f00dc10f8047003e00d40a483c90a09038e1cd81e281c305dc1b740bf879a051a053c0370612000c1ee8227000a04c405340258006079c09c80f108160b241658103047a077401280e3014603ac07c80ff02c6059a038c00d009f07240b28070807f0134024804f053e00fa053c1e7062d02261848036810b0224174407f80f6145a003c0070a661394042807f049602fa003c037010a01fc180834501c2001c1f782a705721252003c2c3006e029c122830101de001c08240a7806e0d14180845903a6029c04e82c6820b09143e687c70d2e01ec12782550f821ec40dc821902e605241f340ef87a21f32070c037068a0c0422c837281ab092c29984e5017f0a64161819c810b00dc03f80bf08360f242868309010902fe01b841b00fe0c240018085015206e40598103045a051441f83b6816700dc184800306ee074c15840a9853a00da042c4e50a660ad41258299022101fe03d8517006e) (ReplayFast.packedGroup 5 0x23405b80ab01f20afc20582b104fe022c0c8808f005205940f08051031a0124025800b00c1012e01a8061025a00d40a8853300961d841b48764809700d41b383650f75002e02e80bb04060cc407a800a8093010409680350e2601240a18151017501260c8812d006a1c44386870b0e1e0d8c26a4031888a00642218447010a00340028035009201340ba8185009e083406482e3007900660378443088e007c2228041006a07640088031003203ea013c3a5058500460138010808f0284008404581320042021c09d00210106098801080770494008403780f2004201ac035002100ce044800302be042c0e982b90562006c12b40238022022400182630281007e03f800700b614cc00381f701120b84158834d041100760f3814e802f111c22181a9022e068c42380968023004400b85328023004400b82b50095004609e8010802f04ec008c023002e00440a2807d026e1d142bb81f4802f031400b80370f19005e00b836d02b5005e00b803b018a1e2401d80230066007c087880b0502007400d800e803f1e2c3c4803b0e8a07a43c28145025a00ec3c480330296126400f87548077008c05f8011028a0ee403e8137008200ec097873b03420e7c25287e508f201fa020c12d06960d4c0704011804602fc008403b831208240774039800604e2011c0230eaa005c0d24023807206a401d8041023a036c02b80230555010623682c30f2100ee0be8185106500e60d4817b023a036c02b8443088e121408b4031830a00e200bc11d027e036402b812d0189004606280410eda00ec3c48431042e10bc3c682870f220a4c0c980170f0e090c22f86c100a601ac3448717002203b401840178082085c00b878f02a2010a00bc4310f1a010410b82870f22064c00b404181b204fa00bc29704ce0974344878500b2005c0768716802f005c018c1ad08d600c201dc78b0a660da438b403980d202b400c818e806f0d2c1a9817700cd00ce094878a8053041401c40218f2a1e5c12a868a803700a400d806b0042056401b4021804208ea014c009008a006c0358029001a00140e4803b004201040198724808300240108005003600a40f7804500d600340e4803b03ca024c019806900c61b1436f877501a6081c088403b82be1134061814e8067065414c85608053011402380fd0076008400d806b001a00cc07181d7006e058401481950f5900de02087968067006c0028033013600ec0048021013a011402380fd00c601ac024800d07da0f44172803702be1604093823b018605dc07b84a30506046c0ae82cd00831e540f48792806f011c024804501fa0d74039849302c20bc43dd87c306ce))) (q (q (ReplayFast.packedGroup 4 0xff4002c0890265000600080230019000601b80030076001c21b8001003e079c0428005001201c40b280ff01e6061c075819b02b200540bf4001806e000c008800b000200cc0ea8012800300dc0018011003e001c0128087056a0002009c037000600441e8801f000e002c012808d045a00ec0e9834309c20bbc0d881010301004600384370016007c15780a6801b0224001804303ba03c400d854e800f001c006801106c20bfc1588115018d00460068007020a06ac08c800306c2124c008825d01e2011400c40118926000c005813300260ff407480e6801b02240058003001a04cc1fe81390022002c006813300060ff4073800701d20a643e24013847e1e92006c003000e0d8408281ab002e0bfc249800d008e028c1468074801b003400383610356041400b82ff092609ec009803b0056037a00bc00706c204141638043056a0082006c003000e0d8407382b105fe0a641a687c2800f06ac082800b001a001c00b81190006006402280f1027209740ab4019823210c402f4017801a0ad4003c05b000d003605485328017007c2228019010a003400280cd002e010409680350062002c00a817d085a013c03a835d04de058c0d383b10051002e01884450032110c2238085000a033400b8041025a00d41068221007a0aec06582e3022a) (ReplayFast.packedGroup 3 0x1f32001c0090006022402180388007000c0008089056a0762001c001023209bc00481190006039c1158139042a0034003800f009a05d405c812b000204640058133009a0ffc0088006801f003c08c800b000204cc1ff8007085e004600e801e801f002408c800301ce08ac09c8215019a00340038077001e10bc15d84dd02b201ea006c001001a0434008811904da08ac243826e80230034086821d0012004400980150112039a00ac02b09e5004e00480e50056062a008c00100250036000800d007e004c000811904dd0036008800c802702240ec4011800e079c00f400d8016001c000817907fe0012004c0010016)) (q (ReplayFast.packedGroup 2 0x7cc0038003001214cc0cf8005023a0a8a004c00100fe07cc292800701ba000a003c00103fa149419c807f03ee12ba001c0010a4a0ce40fe807f0a6e07cc0018539004e1312002c19f023a14e40d2802704a60932001c3dd005d00060058001000604740024003800606441618001015200b4004837701d2) (ReplayFast.packedGroup 1 0x30002038c1dc807f016a14e2000c53700021494001822907720ce4254400380fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14406 : (runProg 6 (evenMask 217) (s14406,get4 s14406 0) p14406).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h35 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u27 := (R (R (R (R (R Z5324 u26 26) u56 56) u90 90) u91 91) u120 120)
  have u38 := (R (R (R (R (R Z5370 u26 26) u56 56) u90 90) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5412 u26 26) u56 56) u90 90) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120) u127 127)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s14406 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z1604 u91 91) u127 127),(R u121 Z2958 121),(R (R Z6376 u35 35) u99 99)⟩,⟨(R u65 Z428 65),(R (R (R Z1922 u69 69) u102 102) u117 117),Z3519,(R Z6808 u28 28)⟩,⟨(R u71 Z749 71),Z2280,Z5036,Z7392⟩,⟨Z1123,(R u121 Z2535 121),Z5984,Z7726⟩⟩,⟨⟨(R u65 Z66 65),(R u65 Z1703 65),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z6468 u35 35) u99 99)⟩,⟨(R u76 Z592 76),(R u71 Z2013 71),Z3762,Z6892⟩,⟨(R u65 Z849 65),Z2332,(R (R Z5375 u26 26) u90 90),(R Z7458 u80 80)⟩,⟨(R u71 Z1158 71),Z2608,Z6068,Z7788⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z1763 u102 102),(R u126 Z3199 126),(R (R Z6576 u35 35) u99 99)⟩,⟨(R Z646 u69 69),(R u57 (R u43 Z2086 43) 57),Z3860,(R (R (R Z6994 u28 28) u35 35) u99 99)⟩,⟨(R u27 (R u20 Z922 20) 27),(R u126 Z2380 126),Z5514,Z7519⟩,⟨(R (R Z1233 u84 84) u120 120),Z2680,(R (R Z6208 u35 35) u99 99),(R (R Z7826 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z344 7),Z1859,Z3319,Z6673⟩,⟨Z703,Z2183,Z3885,(R Z7191 u80 80)⟩,⟨(R Z1044 u5 5),Z2454,(R (R Z5771 u56 56) u120 120),Z7624⟩,⟨Z1498,(R u63 (R u53 Z2836 53) 63),(R Z6296 u80 80),Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2962 121),Z6404⟩,⟨(R u76 Z470 76),(R u38 Z1928 38),Z3619,(R (R (R Z6841 u28 28) u35 35) u99 99)⟩,⟨Z774,(R u76 Z2284 76),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120),(R Z7412 u80 80)⟩,⟨Z1127,(R u121 Z2548 121),Z6008,(R (R (R Z7749 u28 28) u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z70 65),(R u38 Z1729 38),Z3116,Z6492⟩,⟨(R (R u76 Z598 76) u80 80),(R Z2024 u99 99),Z3778,Z6923⟩,⟨(R u65 Z856 65),Z2345,(R (R Z5390 u26 26) u90 90),(R Z7479 u80 80)⟩,⟨(R u71 Z1167 71),(R (R Z2634 u35 35) u59 59),Z6092,Z7794⟩⟩,⟨⟨(R u71 Z322 71),Z1830,(R u126 Z3207 126),Z6592⟩,⟨(R Z651 u69 69),(R u121 Z2117 121),Z3868,Z7054⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u126 Z2393 126),Z5524,(R Z7528 u28 28)⟩,⟨(R u121 Z1280 121),Z2694,Z6232,(R (R Z7830 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1865 u99 99),Z3341,Z6713⟩,⟨(R u7 Z710 7),Z2188,(R (R Z4940 u26 26) u90 90),Z7243⟩,⟨(R (R Z1073 u69 69) u117 117),Z2472,(R (R Z5840 u56 56) u120 120),Z7656⟩,⟨(R u126 Z1536 126),(R (R Z2874 u117 117) u120 120),(R (R Z6312 u28 28) u80 80),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1654,(R u62 (R u57 Z2970 57) 62),Z6420⟩,⟨Z484,Z1977,Z3691,(R (R Z6865 u35 35) u99 99)⟩,⟨(R Z783 u12 12),Z2295,(R (R Z5304 u56 56) u120 120),(R Z7422 u80 80)⟩,⟨(R u7 Z1137 7),(R Z2582 u54 54),Z6032,(R (R (R Z7753 u28 28) u35 35) u99 99)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1752,Z3121,Z6516⟩,⟨(R Z621 u5 5),Z2061,Z3806,(R Z6932 u80 80)⟩,⟨Z897,(R u62 (R u38 Z2356 38) 62),(R (R Z5397 u26 26) u90 90),(R Z7486 u80 80)⟩,⟨(R u71 Z1174 71),(R Z2662 u99 99),Z6124,(R (R Z7802 u35 35) u99 99)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1834,(R u63 Z3231 63),(R (R Z6636 u35 35) u99 99)⟩,⟨Z657,Z2147,Z3876,Z7064⟩,⟨(R u20 Z977 20),(R u63 (R u43 Z2407 43) 63),(R (R Z5563 u56 56) u120 120),(R Z7578 u28 28)⟩,⟨(R u76 Z1439 76),(R (R Z2715 u84 84) u120 120),(R Z6256 u28 28),Z7843⟩⟩,⟨⟨Z387,Z1870,Z3384,(R Z6733 u80 80)⟩,⟨(R u7 Z720 7),(R u43 Z2243 43),Z4966,(R (R Z7276 u35 35) u99 99)⟩,⟨Z1077,(R Z2502 u80 80),Z5906,(R (R Z7705 u35 35) u99 99)⟩,⟨(R u63 Z1557 63),(R u57 Z2945 57),(R Z6332 u80 80),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1658 u80 80),(R u126 (R u121 Z2997 121) 126),Z6440⟩,⟨(R u76 Z575 76),(R u7 Z1993 7),Z3733,Z6874⟩,⟨(R u65 Z840 65),(R Z2316 u61 61),(R (R Z5356 u26 26) u90 90),(R (R Z7449 u28 28) u80 80)⟩,⟨(R u7 Z1145 7),Z2599,Z6048,(R (R Z7779 u35 35) u99 99)⟩⟩,⟨⟨(R Z268 u5 5),(R Z1759 u102 102),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z6536 u28 28)⟩,⟨Z631,(R (R Z2079 u102 102) u120 120),Z3835,(R Z6942 u80 80)⟩,⟨(R Z913 u84 84),(R u62 (R u38 Z2365 38) 62),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120),(R (R Z7505 u35 35) u99 99)⟩,⟨(R Z1206 u56 56),Z2666,Z6188,(R (R Z7822 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z340 7),Z1838,(R u126 Z3302 126),Z6656⟩,⟨(R Z699 u80 80),Z2167,Z3881,(R Z7077 u80 80)⟩,⟨(R u20 Z989 20),(R (R Z2450 u107 107) u127 127),(R (R Z5640 u56 56) u120 120),(R (R Z7614 u35 35) u99 99)⟩,⟨Z1490,(R (R (R u53 Z2740 53) u54 54) u61 61),Z6272,Z1490⟩⟩,⟨⟨(R u65 Z421 65),(R u53 Z1885 53),Z3452,(R Z6782 u80 80)⟩,⟨(R u71 Z742 71),(R u43 Z2248 43),Z4985,(R (R (R Z7300 u35 35) u80 80) u99 99)⟩,⟨Z1103,(R Z2506 u80 80),Z5968,(R (R Z7716 u35 35) u99 99)⟩,⟨(R Z1600 u91 91),(R u121 Z2954 121),Z6356,(R Z1600 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1605 u91 91) u127 127),(R u121 Z2959 121),Z6380⟩,⟨(R u65 Z431 65),(R (R Z1923 u69 69) u117 117),Z3548,(R (R Z6811 u35 35) u99 99)⟩,⟨(R u71 Z751 71),(R u76 Z2281 76),(R (R Z5195 u26 26) u90 90),(R Z7398 u80 80)⟩,⟨Z1124,(R u121 Z2541 121),Z5988,(R Z7737 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1712,(R (R (R Z3094 u28 28) u59 59) u64 64),Z6472⟩,⟨(R (R u76 Z594 76) u80 80),(R u71 Z2018 71),Z3763,(R (R Z6894 u35 35) u99 99)⟩,⟨(R u65 Z851 65),Z2334,(R (R Z5376 u26 26) u90 90),(R Z7459 u80 80)⟩,⟨(R u71 Z1161 71),Z2611,(R (R Z6076 u35 35) u99 99),Z7791⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1764 u102 102),(R u126 Z3201 126),Z6580⟩,⟨(R Z647 u69 69),(R u57 Z2089 57),Z3861,Z7005⟩,⟨(R u27 (R u20 Z926 20) 27),(R u126 Z2384 126),Z5515,Z7521⟩,⟨(R (R Z1234 u84 84) u120 120),(R u20 Z2681 20),Z6212,(R (R Z7827 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z361 71),Z1860,Z3320,Z6680⟩,⟨(R Z704 u80 80),Z2185,Z3886,(R Z7200 u80 80)⟩,⟨Z1051,Z2459,(R (R Z5776 u56 56) u120 120),Z7625⟩,⟨Z1499,(R u63 (R u53 Z2839 53) 63),(R Z6300 u80 80),Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2963 121),Z6408⟩,⟨Z473,(R u38 Z1931 38),Z3620,(R (R Z6849 u35 35) u99 99)⟩,⟨(R Z779 u12 12),(R u76 Z2286 76),Z5222,(R Z7418 u80 80)⟩,⟨Z1128,(R Z2556 u117 117),Z6012,(R (R (R Z7750 u28 28) u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z71 65),Z1740,Z3117,Z6500⟩,⟨Z599,Z2030,Z3789,(R (R Z6925 u35 35) u99 99)⟩,⟨Z859,Z2346,(R (R Z5391 u26 26) u90 90),(R Z7481 u80 80)⟩,⟨(R u71 Z1169 71),(R Z2635 u59 59),Z6108,(R (R Z7798 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z330 71),Z1831,(R u126 Z3208 126),Z6600⟩,⟨Z652,(R u121 Z2119 121),Z3873,Z7059⟩,⟨(R u20 Z971 20),Z2401,(R (R Z5548 u56 56) u120 120),Z7557⟩,⟨(R (R Z1282 u90 90) u91 91),Z2695,(R Z6236 u80 80),(R (R Z7831 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1866 u99 99),Z3351,Z6715⟩,⟨(R u7 Z713 7),(R u43 Z2193 43),(R (R Z4945 u26 26) u90 90),(R (R Z7258 u35 35) u99 99)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2475 u64 64),(R (R Z5844 u56 56) u120 120),(R (R Z7669 u35 35) u99 99)⟩,⟨(R u126 Z1541 126),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6316 u80 80),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1655 u80 80),(R u62 (R u57 Z2971 57) 62),(R (R Z6424 u35 35) u99 99)⟩,⟨(R Z491 u90 90),(R u7 Z1981 7),Z3708,(R (R Z6866 u35 35) u99 99)⟩,⟨Z811,Z2304,(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120),(R (R (R Z7437 u35 35) u80 80) u99 99)⟩,⟨(R u7 Z1139 7),(R Z2586 u54 54),Z6036,(R (R Z7769 u35 35) u99 99)⟩⟩,⟨⟨(R u76 Z182 76),Z1753,Z3123,Z6520⟩,⟨(R Z623 u5 5),Z2074,Z3823,(R Z6937 u80 80)⟩,⟨Z909,(R u62 Z2360 62),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120),(R Z7491 u28 28)⟩,⟨(R u71 Z1175 71),(R Z2663 u99 99),Z6128,Z7808⟩⟩,⟨⟨Z334,Z1835,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z6644 u35 35) u99 99)⟩,⟨Z663,Z2157,Z3877,(R Z7068 u80 80)⟩,⟨(R u20 Z980 20),(R u63 (R u43 Z2413 43) 63),(R (R Z5614 u56 56) u120 120),(R (R Z7581 u35 35) u99 99)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u53 Z2731 53),Z6260,Z7844⟩⟩,⟨⟨(R u1 Z398 1),Z1871,Z3386,(R Z6764 u80 80)⟩,⟨(R u7 Z722 7),(R u43 Z2244 43),Z4971,(R (R Z7277 u35 35) u99 99)⟩,⟨Z1079,(R Z2503 u80 80),Z5918,(R (R Z7713 u35 35) u99 99)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R (R u57 Z2948 57) u59 59) u61 61),(R Z6340 u80 80),(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u65 Z1692 65),(R u121 Z3046 121),Z6448⟩,⟨(R u76 Z580 76),(R u7 Z1997 7),Z3735,Z6876⟩,⟨(R u65 Z843 65),(R Z2318 u61 61),(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120),(R (R (R Z7454 u35 35) u80 80) u99 99)⟩,⟨(R u7 Z1146 7),Z2602,Z6052,(R (R Z7780 u35 35) u99 99)⟩⟩,⟨⟨(R Z294 u69 69),(R Z1760 u102 102),(R u126 Z3195 126),(R (R (R Z6544 u28 28) u35 35) u99 99)⟩,⟨Z632,(R (R Z2080 u102 102) u120 120),Z3854,(R (R Z6952 u35 35) u99 99)⟩,⟨(R (R Z914 u84 84) u90 90),(R u62 Z2367 62),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120),(R Z7512 u28 28)⟩,⟨(R Z1229 u84 84),(R u20 Z2670 20),Z6192,(R (R Z7823 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z341 7),Z1855,(R u126 Z3303 126),Z6660⟩,⟨(R Z700 u80 80),Z2169,Z3882,(R Z7078 u80 80)⟩,⟨Z1023,(R Z2451 u127 127),(R (R Z5644 u56 56) u120 120),(R (R Z7615 u35 35) u99 99)⟩,⟨Z1495,(R (R (R u53 Z2744 53) u54 54) u61 61),Z6276,Z1495⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z1919 u69 69) u102 102),Z3469,(R (R (R Z6786 u35 35) u80 80) u99 99)⟩,⟨(R u71 Z745 71),(R u43 Z2250 43),(R (R Z4988 u56 56) u120 120),(R Z7302 u80 80)⟩,⟨Z1105,(R u57 Z2509 57),(R Z5972 u80 80),Z7718⟩,⟨(R (R Z1601 u91 91) u127 127),(R u121 Z2955 121),Z6360,(R (R Z1601 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1606,(R u121 Z2960 121),Z6384⟩,⟨Z436,(R u38 Z1925 38),Z3550,(R Z6829 u28 28)⟩,⟨(R Z754 u80 80),Z2282,(R (R Z5200 u26 26) u90 90),(R Z7400 u80 80)⟩,⟨Z1125,(R u121 Z2542 121),Z5996,(R (R (R Z7741 u28 28) u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z68 65),(R u38 Z1723 38),Z3106,Z6476⟩,⟨(R (R u76 Z595 76) u80 80),(R u71 Z2019 71),Z3775,Z6897⟩,⟨(R u65 Z853 65),Z2342,(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120),(R (R (R Z7470 u35 35) u80 80) u99 99)⟩,⟨(R u71 Z1163 71),Z2613,Z6080,Z7792⟩⟩,⟨⟨(R u71 Z320 71),Z1818,(R u126 Z3202 126),Z6584⟩,⟨(R Z649 u69 69),(R u57 (R u43 Z2095 43) 57),Z3863,(R (R Z7018 u35 35) u99 99)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u126 Z2386 126),Z5516,(R (R (R Z7524 u28 28) u35 35) u99 99)⟩,⟨Z1235,(R u20 Z2686 20),Z6216,(R (R Z7828 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z363 71),Z1861,Z3326,Z6688⟩,⟨Z705,Z2186,(R (R Z4921 u26 26) u90 90),(R (R Z7220 u35 35) u99 99)⟩,⟨Z1054,Z2461,(R (R Z5786 u56 56) u120 120),Z7627⟩,⟨(R u126 Z1530 126),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6304 u80 80),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1637,(R u121 Z2964 121),(R Z6412 u28 28)⟩,⟨(R u76 Z479 76),(R u38 Z1937 38),Z3675,(R (R Z6856 u35 35) u99 99)⟩,⟨(R Z780 u12 12),(R u76 Z2287 76),Z5227,(R Z7419 u80 80)⟩,⟨Z1129,Z2560,Z6020,(R (R (R Z7751 u28 28) u35 35) u99 99)⟩⟩,⟨⟨Z141,Z1741,Z3118,(R (R Z6508 u35 35) u99 99)⟩,⟨Z606,(R u38 Z2041 38),Z3795,Z6927⟩,⟨Z864,Z2348,(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120),(R Z7483 u80 80)⟩,⟨(R u71 Z1171 71),Z2646,(R Z6112 u80 80),(R (R Z7799 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z331 71),Z1832,(R u126 Z3209 126),(R (R Z6604 u35 35) u99 99)⟩,⟨Z653,(R u121 Z2128 121),Z3874,(R (R Z7061 u35 35) u99 99)⟩,⟨(R u20 Z973 20),(R u43 Z2402 43),Z5559,Z7559⟩,⟨(R u27 Z1355 27),Z2700,Z6248,(R (R Z7832 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1868 u99 99),Z3372,(R Z6716 u80 80)⟩,⟨(R u7 Z714 7),(R u43 Z2196 43),(R (R Z4946 u26 26) u90 90),Z7261⟩,⟨(R (R Z1075 u69 69) u117 117),Z2482,(R (R Z5850 u56 56) u120 120),(R (R (R Z7690 u28 28) u35 35) u99 99)⟩,⟨(R u126 Z1546 126),(R (R Z2876 u120 120) u127 127),(R (R (R Z6324 u35 35) u80 80) u99 99),(R u126 Z1546 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1656 u80 80),(R u126 (R u121 Z2992 121) 126),Z6428⟩,⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R u7 Z1987 7),Z3710,(R (R Z6867 u35 35) u99 99)⟩,⟨(R u1 Z817 1),Z2310,(R (R Z5346 u26 26) u90 90),(R Z7439 u80 80)⟩,⟨(R u7 Z1141 7),Z2589,Z6040,(R (R Z7777 u35 35) u99 99)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1754,(R u126 (R u121 Z3156 121) 126),Z6524⟩,⟨(R Z625 u5 5),(R (R Z2077 u102 102) u120 120),Z3830,(R (R (R Z6939 u35 35) u80 80) u99 99)⟩,⟨(R (R Z911 u84 84) u90 90),(R u62 (R u38 Z2362 38) 62),(R (R Z5401 u26 26) u90 90),(R (R Z7494 u35 35) u99 99)⟩,⟨Z1182,(R Z2664 u99 99),(R (R Z6144 u35 35) u99 99),(R (R Z7819 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z335 7),Z1836,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z6648 u35 35) u99 99)⟩,⟨(R Z675 u30 30),Z2164,Z3878,(R Z7073 u80 80)⟩,⟨(R u20 Z982 20),Z2429,Z5625,(R (R (R Z7590 u28 28) u35 35) u99 99)⟩,⟨Z1459,(R u53 Z2735 53),Z6264,Z7846⟩⟩,⟨⟨(R u65 Z415 65),(R u38 Z1876 38),Z3388,(R Z6779 u80 80)⟩,⟨(R u7 Z723 7),(R u43 Z2245 43),Z4973,(R Z7293 u80 80)⟩,⟨Z1082,(R Z2504 u80 80),Z5956,(R (R Z7714 u35 35) u99 99)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R u121 Z2950 121),(R Z6348 u80 80),(R u63 (R u27 Z1566 27) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u65 Z1694 65),Z3071,Z6452⟩,⟨(R u76 Z586 76),(R u71 Z2007 71),Z3737,Z6879⟩,⟨(R u65 Z845 65),(R Z2319 u61 61),(R (R Z5361 u26 26) u90 90),(R Z7456 u80 80)⟩,⟨(R u7 Z1148 7),Z2605,Z6056,Z7783⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z1761 u102 102),(R u126 Z3197 126),(R Z6548 u28 28)⟩,⟨Z635,(R (R Z2082 u102 102) u120 120),Z3858,(R (R Z6975 u35 35) u99 99)⟩,⟨(R Z915 u90 90),(R u62 (R u38 Z2368 38) 62),Z5511,(R (R Z7515 u35 35) u99 99)⟩,⟨(R (R Z1230 u84 84) u120 120),(R u20 Z2675 20),Z6200,(R (R Z7824 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z342 7),Z1856,(R u126 Z3306 126),Z6664⟩,⟨(R Z701 u80 80),Z2171,Z3883,(R (R Z7153 u35 35) u99 99)⟩,⟨(R u53 Z1032 53),(R (R Z2452 u107 107) u127 127),(R (R Z5650 u56 56) u120 120),(R (R Z7616 u35 35) u99 99)⟩,⟨Z1496,(R u126 Z2816 126),Z6284,Z1496⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3470,(R Z6796 u28 28)⟩,⟨(R u71 Z746 71),Z2254,(R (R Z5018 u56 56) u120 120),(R Z7303 u80 80)⟩,⟨Z1108,(R u57 (R u53 Z2512 53) 57),Z5976,Z7723⟩,⟨(R (R Z1602 u91 91) u127 127),(R u121 Z2956 121),(R Z6364 u28 28),(R (R Z1602 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1614,(R u121 Z2961 121),Z6389⟩,⟨Z440,(R u38 Z1926 38),Z3615,(R (R Z6832 u35 35) u99 99)⟩,⟨Z761,(R u76 Z2283 76),(R (R Z5201 u26 26) u90 90),(R (R Z7401 u28 28) u80 80)⟩,⟨Z1126,(R u121 Z2547 121),(R (R Z6004 u35 35) u99 99),(R (R (R Z7748 u28 28) u35 35) u99 99)⟩⟩,⟨⟨(R u65 Z69 65),(R u38 Z1724 38),Z3115,Z6484⟩,⟨(R (R u76 Z597 76) u80 80),(R u71 Z2023 71),Z3776,Z6918⟩,⟨(R u65 Z854 65),Z2344,(R (R Z5380 u26 26) u90 90),(R (R (R Z7472 u35 35) u80 80) u99 99)⟩,⟨(R u71 Z1165 71),Z2620,Z6084,Z7793⟩⟩,⟨⟨(R u71 Z321 71),Z1829,(R u126 Z3203 126),Z6588⟩,⟨(R Z650 u69 69),(R u121 Z2115 121),Z3866,Z7031⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u126 Z2390 126),(R (R Z5518 u56 56) u120 120),(R Z7526 u28 28)⟩,⟨(R u121 Z1279 121),(R Z2687 u56 56),Z6224,(R (R Z7829 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z364 71),Z1863,Z3337,Z6708⟩,⟨(R u7 Z707 7),Z2187,Z4929,(R (R Z7241 u35 35) u99 99)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2463,(R (R Z5829 u56 56) u120 120),(R (R Z7636 u35 35) u99 99)⟩,⟨(R u126 Z1535 126),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6308 u80 80),(R u126 Z1535 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z1653 u80 80),(R u62 (R u57 Z2966 57) 62),Z6416⟩,⟨(R u76 Z481 76),(R (R u38 Z1948 38) u54 54),Z3689,(R (R Z6864 u35 35) u99 99)⟩,⟨Z782,(R u76 Z2288 76),(R (R Z5300 u56 56) u120 120),(R Z7420 u80 80)⟩,⟨(R u7 Z1132 7),(R Z2581 u54 54),Z6028,(R (R (R Z7752 u28 28) u35 35) u99 99)⟩⟩,⟨⟨(R u20 Z160 20),Z1746,Z3120,Z6512⟩,⟨(R Z620 u5 5),(R Z2055 u56 56),Z3803,Z6928⟩,⟨(R u20 Z877 20),(R u62 Z2351 62),(R (R Z5395 u26 26) u90 90),(R Z7484 u80 80)⟩,⟨(R u71 Z1172 71),(R Z2660 u99 99),Z6120,(R (R Z7801 u35 35) u99 99)⟩⟩,⟨⟨(R u71 Z332 71),Z1833,(R u126 Z3210 126),(R (R Z6632 u35 35) u99 99)⟩,⟨Z654,(R Z2131 u107 107),Z3875,Z7063⟩,⟨(R u20 Z976 20),(R u63 Z2404 63),Z5561,Z7564⟩,⟨(R u27 Z1358 27),Z2706,Z6252,Z7834⟩⟩,⟨⟨(R Z386 u80 80),(R Z1869 u99 99),Z3382,Z6732⟩,⟨(R u7 Z719 7),Z2242,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120),Z7262⟩,⟨Z1076,Z2501,(R (R Z5854 u56 56) u120 120),(R Z7693 u28 28)⟩,⟨Z1553,(R (R Z2877 u117 117) u127 127),(R Z6328 u80 80),Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1657 u80 80),(R u126 (R u121 Z2996 121) 126),Z6432⟩,⟨(R u76 Z574 76),(R u7 Z1992 7),Z3713,(R (R Z6868 u35 35) u99 99)⟩,⟨(R u1 Z823 1),Z2313,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120),(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99)⟩,⟨(R u7 Z1143 7),Z2596,(R Z6044 u80 80),(R (R Z7778 u35 35) u99 99)⟩⟩,⟨⟨(R u38 Z267 38),Z1758,(R u126 (R u121 Z3157 121) 126),Z6532⟩,⟨Z629,(R Z2078 u102 102),Z3833,(R Z6941 u80 80)⟩,⟨(R (R Z912 u84 84) u90 90),(R u62 Z2364 62),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120),Z7496⟩,⟨(R u20 Z1193 20),(R Z2665 u99 99),(R Z6176 u80 80),(R (R Z7820 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z339 7),Z1837,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z6652 u35 35) u99 99)⟩,⟨Z683,Z2166,Z3880,(R (R (R Z7075 u35 35) u80 80) u99 99)⟩,⟨(R u20 Z986 20),(R (R Z2448 u107 107) u127 127),(R (R Z5629 u56 56) u120 120),(R (R Z7613 u35 35) u99 99)⟩,⟨Z1461,(R u53 Z2738 53),(R (R Z6268 u35 35) u99 99),Z7849⟩⟩,⟨⟨(R u65 Z418 65),(R u53 (R u38 Z1879 38) 53),Z3443,(R Z6780 u80 80)⟩,⟨(R u7 Z725 7),(R u43 Z2247 43),Z4983,(R Z7298 u80 80)⟩,⟨Z1088,(R Z2505 u80 80),Z5964,(R (R Z7715 u35 35) u99 99)⟩,⟨(R u63 Z1568 63),(R u121 Z2953 121),Z6352,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u65 Z1695 65),(R (R Z3092 u59 59) u64 64),Z6460⟩,⟨(R u76 Z588 76),(R u71 Z2012 71),Z3759,Z6887⟩,⟨(R u65 Z847 65),Z2325,(R (R Z5374 u26 26) u90 90),(R Z7457 u80 80)⟩,⟨(R u7 Z1149 7),Z2607,Z6060,Z7787⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1762,(R u126 Z3198 126),(R Z6560 u28 28)⟩,⟨Z644,Z2083,Z3859,(R (R Z6985 u35 35) u99 99)⟩,⟨(R (R Z916 u84 84) u90 90),(R u126 Z2377 126),Z5513,Z7517⟩,⟨(R (R Z1231 u84 84) u120 120),(R u20 Z2676 20),Z6204,(R (R Z7825 u35 35) u99 99)⟩⟩,⟨⟨(R u7 Z343 7),Z1857,Z3318,Z6672⟩,⟨(R Z702 u80 80),Z2180,Z3884,(R (R Z7154 u35 35) u99 99)⟩,⟨(R u53 Z1038 53),(R (R Z2453 u107 107) u127 127),Z5761,Z7623⟩,⟨Z1497,(R (R (R Z2821 u102 102) u117 117) u120 120),Z6292,Z1497⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z1921 u69 69) u102 102) u117 117),Z3472,(R (R Z6799 u35 35) u99 99)⟩,⟨(R u71 Z748 71),Z2279,(R (R Z5033 u56 56) u120 120),Z7366⟩,⟨Z1114,(R u57 (R u53 Z2518 53) 57),Z5980,Z7724⟩,⟨(R Z1603 u127 127),(R u121 Z2957 121),Z6368,(R Z1603 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14406 ok14406)
