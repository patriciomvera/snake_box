import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s33335 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 29140078338083) (lf 8634058105779951190060) (lf 29140078338083) (lf 29140078338083)) (node (lf 1495254455082893324) (lf 6124949611188743929864) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 892973) (lf 7305766425083811184672) (lf 892973) (lf 892973))) (node (node (lf 81000834017453136196747268) (lf 819749693805658123) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12685025453) (lf 112162400469046) (lf 12685025453) (lf 12685025453)) (node (lf 1728659) (lf 7969741112153366380552) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 127555698294832) (lf 2007269) (lf 2007269))) (node (node (lf 46731190509587) (lf 7822194192156302082076) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 119860995244116) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 7305658327697637818380) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 121506840682637) (lf 112155286896680) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 134701985955862) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 891800691847462934) (lf 1876069) (lf 1876069)) (lf 3244351))) (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 981884780365135924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 7674512142180183867400) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 7453277329477995986980) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 918834388602028086) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (node (lf 14967054535) (lf 7305766411889671651336) (lf 14967054535) (lf 14967054535)) (node (lf 206716307144792) (lf 936853188446388286) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1252030385236402182) (lf 8633941003393546321948) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 136352328261814) (lf 136354072559706) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967070927) (lf 7969885229540465754124) (lf 14967070927) (lf 14967070927)) (lf 3162391)) (node (node (lf 6375858207) (lf 14630469672) (lf 6375858207) (lf 6375858207)) (node (lf 15369609411) (lf 936838890701586468) (lf 15369609411) (lf 15369609411)) (node (lf 131407277777123) (lf 15570763798) (lf 131407277777123) (lf 131407277777123)) (lf 3457353))) (node (node (node (lf 1122437) (lf 9060024331) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 13690830900) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 6125012661583527231496) (lf 16040714443) (lf 16040714443)) (node (lf 202317522141232) (lf 8191327236412815376420) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3288473613) (lf 13690830859) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 954875276826345544) (lf 26941189365801) (lf 26941189365801)) (node (lf 1549291054346960968) (lf 8781623031379431981064) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2105581) (lf 130857454469230) (lf 2105581) (lf 2105581))) (node (node (lf 118759605141640) (lf 8634103132980131954716) (lf 118759605141640) (lf 118759605141640)) (node (lf 35738356211743) (lf 74774642606088) (lf 35738356211743) (lf 35738356211743)) (node (lf 141302345490649) (lf 7674566191972782178324) (lf 141302345490649) (lf 141302345490649)) (lf 3178785)) (node (node (lf 10625756967207516225552) (lf 1026915279751774252) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 1103490772168654896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 7305649328194964455450) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 3489988615) (lf 40134926016521) (lf 40134926016521)) (node (lf 1925293) (lf 1117021358502264884) (lf 1925293) (lf 1925293)) (node (lf 123159329751244) (lf 8191075019440519381000) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007267) (lf 7305766428382346068006) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 15301640203) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 9150539935839179931724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844702937114) (lf 891789696731103244) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 8191327260602071187536) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 4832264232) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 693631316683603980) (lf 175926222913568) (lf 175926222913568)) (node (lf 9445746397715736690848) (lf 7674737328758622568468) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391789)) (node (node (lf 1335331) (lf 1008900880974020652) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1103496271203270726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355992209000642732106) (lf 7674584212968361459744) (lf 13355992209000642732106) (lf 13355992209000642732106)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 29139809902597) (lf 123156845821996) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912724082829) (lf 7674476113383164837896) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 7674755349754201849888) (lf 15906726117) (lf 15906726117))) (node (node (lf 112710479093893) (lf 954857684640038923) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611185293) (lf 116560447045686) (lf 11611185293) (lf 11611185293)) (node (lf 1531287650886656082) (lf 7453277314084833198088) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 8121147447) (lf 7453376415266868084784) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 819740897712701468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 8634103163766457532500) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832738461) (lf 828759097855049740) (lf 14832738461) (lf 14832738461)) (lf 3260685)) (node (node (lf 8117414155484147122316) (lf 128649974579240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 101165808181280) (lf 1597507) (lf 1597507)) (node (lf 15638241507) (lf 972867685371379734) (lf 15638241507) (lf 15638241507)) (lf 3408193))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 1026926274868150324) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 693629111150755848) (lf 5302214727) (lf 5302214727)) (node (lf 131407344877774) (lf 1044931881579446308) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1433745) (lf 12214255627) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8633995066380284166208) (lf 7449600047) (lf 7449600047)) (node (lf 16577716423) (lf 7674737322161552801800) (lf 16577716423) (lf 16577716423)) (node (lf 141303956185273) (lf 999907981276201030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942549) (lf 1116978477548503068) (lf 14563942549) (lf 14563942549)) (node (lf 12819259547) (lf 128657893703776) (lf 12819259547) (lf 12819259547)) (node (lf 53332690018385) (lf 7969930265536739541004) (lf 53332690018385) (lf 53332690018385)) (lf 3293463)) (node (node (lf 12819095707) (lf 1035953265466703912) (lf 12819095707) (lf 12819095707)) (node (lf 15369609349) (lf 792724802137096230) (lf 15369609349) (lf 15369609349)) (node (lf 131407277777095) (lf 127556636950550) (lf 131407277777095) (lf 131407277777095)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 123154362793995) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 14227767348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 7453178234893030866952) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 7305703377987562766374) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 1117009264881107028) (lf 5435957257) (lf 5435957257)) (node (lf 4362477615) (lf 1008922871206674504) (lf 4362477615) (lf 4362477615)) (node (lf 1777877) (lf 6051198665889813790732) (lf 1777877) (lf 1777877)) (node (lf 2007261) (lf 7969930293024530235454) (lf 2007261) (lf 2007261))) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1432179319744348190) (lf 1103473177297993736) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 141302345490593) (lf 6494001592850987663380) (lf 141302345490593) (lf 141302345490593)) (lf 3326241)) (node (node (lf 123705863954589) (lf 7084369473998944649260) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 972874284387729456) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 7969741122048971030554) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993))) (node (node (node (lf 9740205152083120300038) (lf 105562176487464) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128654538801314) (lf 8265006136212335362102) (lf 128654538801314) (lf 128654538801314)) (node (lf 123159329751184) (lf 828752500516749320) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023635) (lf 7969885243834116915238) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 16644104312) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8634085144969901506636) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 7305604284502109274124) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 1044957173836922968) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 136347495333928) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389089) (lf 855760903269236748) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 7674755343157132083220) (lf 6778806339) (lf 6778806339)) (lf 3522861)) (node (node (lf 3422871587) (lf 8265060173910305767468) (lf 3422871587) (lf 3422871587)) (node (lf 129207314784459) (lf 134705745313866) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 7969741125347505913888) (lf 15906726091) (lf 15906726091)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 125355869110316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832771277) (lf 5682263782215928414216) (lf 14832771277) (lf 14832771277)) (node (lf 15906676909) (lf 1044953871543894048) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891648401540) (lf 1053936877918584843) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390243469) (lf 8634085132875273601078) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368595) (lf 855785093397463048) (lf 14564368595) (lf 14564368595)) (node (lf 16712130743) (lf 1044943977012838448) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 819740898920677404) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287311026) (lf 136353669906516) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12913153249393756454942) (lf 1044931879968833548) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244303)) (node (node (lf 2214846487) (lf 1053954470104891432) (lf 2214846487) (lf 2214846487)) (node (lf 1728707) (lf 936836691678330912) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 972868784883023894) (lf 15638241445) (lf 15638241445)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 116553870278708) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 792708304429301768) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 127555698196516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 1116998269764829248) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (node (lf 135254427451590) (lf 7674755336560062316552) (lf 135254427451590) (lf 135254427451590)) (node (lf 9445854497302812360888) (lf 127556906319946) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458889) (lf 112160655638556) (lf 12416458889) (lf 12416458889)) (node (lf 1581245) (lf 128658162139236) (lf 1581245) (lf 1581245)) (node (lf 1585320401457315920) (lf 891794094777614356) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244315)) (node (node (lf 35736342749213) (lf 15435874344) (lf 35736342749213) (lf 35736342749213)) (node (lf 125358017364100) (lf 1103490771497566246) (lf 125358017364100) (lf 125358017364100)) (node (lf 131407143526599) (lf 127557308121110) (lf 131407143526599) (lf 131407143526599)) (lf 3539277))) (node (node (node (lf 73735) (lf 85765396856843) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 14630469684) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388905489) (lf 6051252706886319079432) (lf 44535388905489) (lf 44535388905489)) (node (lf 1007715) (lf 855785095410728998) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 14630838362) (lf 9731940489) (lf 9731940489)) (node (lf 35737416572945) (lf 1053965465221333064) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101272277) (lf 7010429357724455305228) (lf 15101272277) (lf 15101272277)) (node (lf 1810621) (lf 7969930297422576746566) (lf 1810621) (lf 1810621))) (node (node (lf 10537361555) (lf 954857684640038952) (lf 10537361555) (lf 10537361555)) (node (lf 12819292335) (lf 1103496267042521096) (lf 12819292335) (lf 12819292335)) (node (lf 141302345441489) (lf 7305703368091958116372) (lf 141302345441489) (lf 141302345441489)) (lf 3162407)) (node (node (lf 12953329821) (lf 8412535047308448284716) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 1103512762401538096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638249700) (lf 936849887898239002) (lf 15638249700) (lf 15638249700)) (lf 3391835))) (node (node (node (lf 221195) (lf 116553870016523) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 981884780365283382) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933443) (lf 7969732104954111623176) (lf 5704933443) (lf 5704933443)) (node (lf 1728691) (lf 1044949473899970598) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 918820090991149084) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 9150611993433217990732) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 828750301761896460) (lf 999920078253867162) (lf 999920078253867162)) (lf 3482023)) (node (node (lf 88521223397517) (lf 1008906378532012072) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 1103496267310956556) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459235) (lf 8191327227616722354196) (lf 15772459235) (lf 15772459235)) (lf 3375413)) (node (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300482) (lf 134705745363024) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1071986469458690250) (lf 7969786161343779700768) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832738445) (lf 828743704423596040) (lf 14832738445) (lf 14832738445)) (node (lf 7449960551) (lf 7969741127546529169444) (lf 7449960551) (lf 7449960551))) (node (node (lf 385041) (lf 125351036878859) (lf 385041) (lf 385041)) (node (lf 130303739076749) (lf 9150611981338590085174) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832803989) (lf 972878683709308936) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 1044953872617635888) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 8633895967397272535068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 125358956118106) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 999900281742016524) (lf 123710025195727) (lf 123710025195727)) (lf 3178773)) (node (node (lf 4228112411) (lf 1117009263874179112) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 792723702625468452) (lf 15235342531) (lf 15235342531)) (node (lf 65428391780423) (lf 127555160375318) (lf 65428391780423) (lf 65428391780423)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 954875276826345524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989007) (lf 936823494652641288) (lf 14966989007) (lf 14966989007)) (node (lf 7315529777) (lf 1044943976207532068) (lf 7315529777) (lf 7315529777))) (node (node (lf 927837191354318982) (lf 1105992) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 1044949471886704648) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007707) (lf 1071971072872398928) (lf 1007707) (lf 1007707))) (node (node (lf 101165808386184) (lf 119857237147676) (lf 101165808386184) (lf 101165808386184)) (node (lf 12953559197) (lf 136355146301546) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401054597152) (lf 7674539170375017906196) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440925)) (node (node (lf 53330676293649) (lf 864785690750517292) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 101166881873968) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 7305631313796454940698) (lf 135805726941351) (lf 135805726941351)) (lf 3260753))) (node (node (node (lf 1122439) (lf 1116978478555529244) (lf 1122439) (lf 1122439)) (node (lf 1433773) (lf 1053967664244621364) (lf 1433773) (lf 1433773)) (node (lf 5436416017) (lf 7305631303900850290696) (lf 5436416017) (lf 5436416017)) (node (lf 811059) (lf 972878685722574886) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 15033491552) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 15435874376) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 7969660049559096819724) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248821441) (lf 1044953874094030918) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 1116987273641295912) (lf 14698111123) (lf 14698111123)) (node (lf 35738356162593) (lf 1103512759717183496) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005191888) (lf 936849887495585812) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309863)) (node (node (lf 123708011454621) (lf 8633941012189639344172) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477229061658451976) (lf 114361558327376) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1925227) (lf 7674737332057157451802) (lf 1925227) (lf 1925227)) (lf 3539291))) (node (node (node (lf 80999653353768227677749252) (lf 1105960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351139265060642828) (lf 12214403126) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 14295916739) (lf 7010510420318724866056) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 891813893100847152) (lf 958565) (lf 958565))) (node (node (lf 14161240211) (lf 10469310492) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461703188) (lf 9150639015030982262860) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853205) (lf 7674584201973245181964) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 103914386186389) (lf 981890277923356712) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197695665) (lf 792714906532446228) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 891797393312530454) (lf 15504007363) (lf 15504007363)) (lf 3506485)) (node (node (lf 1466531) (lf 8634031084182186917932) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 630578716099051528) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 936849888300892192) (lf 7315742797) (lf 7315742797)) (lf 3359079))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 119858310889516) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495254455284244492) (lf 6493884492663606050824) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 7315693645) (lf 7674737335355692335136) (lf 7315693645) (lf 7315693645))) (node (node (lf 95118293082253) (lf 864785695515344940) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686285) (lf 8265096208204882935862) (lf 11879686285) (lf 11879686285)) (node (lf 14698569923) (lf 1044926382142177288) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 1071957878195994672) (lf 2007253) (lf 2007253))) (node (node (lf 29139004465157) (lf 8633850931400998748188) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544503578662) (lf 8634085149367948017748) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304989) (lf 7453232280287582666764) (lf 15101304989) (lf 15101304989)) (lf 3178765)) (node (node (lf 103914386137229) (lf 116553870278696) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595480224) (lf 134703462531094) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1603345246266892386) (lf 936836688792256534) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3277119))) (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 125355869642884) (lf 1008906378532012084) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465223) (lf 7969660047360073564168) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 7674638258362913259556) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 918834384642424843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1053947873035092032) (lf 7449485359) (lf 7449485359)) (node (lf 16577716441) (lf 7969849198544423469064) (lf 16577716441) (lf 16577716441)) (node (lf 141303956299961) (lf 127556101013566) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856606773254) (lf 105563585773596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819341467) (lf 8634103170363527299168) (lf 12819341467) (lf 12819341467)) (node (lf 14967070879) (lf 8191246158425383026700) (lf 14967070879) (lf 14967070879)) (lf 3211543)) (node (node (lf 10805829787) (lf 1053965465221333032) (lf 10805829787) (lf 10805829787)) (node (lf 15369674947) (lf 134705745002532) (lf 15369674947) (lf 15369674947)) (node (lf 128108608643271) (lf 909835981346619414) (lf 128108608643271) (lf 128108608643271)) (lf 3162443))) (node (node (node (lf 10000375941) (lf 100064618266635) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1008922871206674484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 6493947543058389352456) (lf 14966972615) (lf 14966972615)) (node (lf 202317387923504) (lf 1044953871812329508) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622125) (lf 1053954470104891464) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248956297288) (lf 666609712141336588) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2105565) (lf 7453376422963449479230) (lf 2105565) (lf 2105565))) (node (node (lf 972878685320413320) (lf 125354795368476) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11732417495893667069982) (lf 134699301388296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025179297) (lf 7969714097152671875092) (lf 123710025179297) (lf 123710025179297)) (lf 3211553)) (node (node (lf 10625756967207516209168) (lf 1053936877918650412) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12027736546106405347334) (lf 1103492971191943216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8781695141208057757862) (lf 7969732114849716273178) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 3489988619) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433763) (lf 15704342580) (lf 1433763) (lf 1433763)) (node (lf 1008921229322190992) (lf 1044923083607244808) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007251) (lf 7969849215037097885734) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 1117019160485757030) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 116561923440716) (lf 105564995960976) (lf 105564995960976)) (node (lf 12765696388194831515674) (lf 936825693675896844) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 1044953874765119568) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 112155286732840) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 1103478675124649996) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746396616225063072) (lf 7969885233938512265236) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440941)) (node (node (lf 2617548835) (lf 1053936877918814252) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 134705745281094) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992207901063921738) (lf 828753601639006240) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 8486529189186280128556) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738507) (lf 7969624018563054534664) (lf 14832738507) (lf 14832738507)) (node (lf 15906726093) (lf 7969930276531855818784) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 981879282806915083) (lf 112711552966797) (lf 112711552966797)) (node (lf 15906218149) (lf 8265123229802647207990) (lf 15906218149) (lf 15906218149)) (node (lf 12544308436063486623764) (lf 7674638242969750470664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986798647) (lf 7674737344151785357360) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 954848888547082268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 7305703363693911605260) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 136347495497768) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 891800695001890848) (lf 5033746499) (lf 5033746499)) (node (lf 15906676963) (lf 101166210138134) (lf 15906676963) (lf 15906676963)) (lf 3440961))) (node (node (node (lf 873787397950718084) (lf 3539321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 1116998268757737524) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 720650709317632008) (lf 6375989323) (lf 6375989323)) (node (lf 131407344877742) (lf 891813892295540772) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1695889) (lf 105557948628999) (lf 1695889) (lf 1695889)) (node (lf 1450159) (lf 9150503900445091135552) (lf 1450159) (lf 1450159)) (node (lf 1108007568621060294) (lf 7969885227341442498568) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 141303956054201) (lf 127556637884486) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12416360585) (lf 10469572636) (lf 12416360585) (lf 12416360585)) (node (lf 1564827) (lf 136354475212896) (lf 1564827) (lf 1564827)) (node (lf 53332690018337) (lf 1044949472155140108) (lf 53332690018337) (lf 53332690018337)) (lf 3326231)) (node (node (lf 14966579355) (lf 1053967664244621352) (lf 14966579355) (lf 14966579355)) (node (lf 15369674885) (lf 101166210785318) (lf 15369674885) (lf 15369674885)) (node (lf 131407277777063) (lf 936859778536783894) (lf 131407277777063) (lf 131407277777063)) (lf 3391821))) (node (node (node (lf 1220741) (lf 1105931) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 1008926169741606964) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465225) (lf 7969687068957837836296) (lf 5436465225) (lf 5436465225)) (node (lf 974947) (lf 7674638259462424887334) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 14227767303) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605737) (lf 1117009263874179144) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 6124985642184786214924) (lf 16711950553) (lf 16711950553)) (node (lf 2007229) (lf 1044949475510583358) (lf 2007229) (lf 2007229))) (node (node (lf 10404368998033136959498) (lf 94561490010152) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575607) (lf 1103478674856214536) (lf 12953575607) (lf 12953575607)) (node (lf 123709890961617) (lf 828753600833699860) (lf 123709890961617) (lf 123709890961617)) (lf 3195173)) (node (node (lf 12953329823) (lf 819749695013699628) (lf 12953329823) (lf 12953329823)) (node (lf 1035941177349128326) (lf 972874284790382640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 7305703371390492999706) (lf 136904835916005) (lf 136904835916005)) (lf 3277145))) (node (node (node (lf 9731907717) (lf 9060286504) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 105565330604086) (lf 1417261) (lf 1417261)) (node (lf 123159329734800) (lf 7305649318299359805448) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023603) (lf 8191246172719034187814) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 3557187603) (lf 9150593979034708475980) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3326211)) (node (node (lf 1279038238836817932) (lf 426024) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 141300197744825) (lf 1103490769752735756) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181492323) (lf 7969930269934786052116) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 1103500669920936016) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411962059) (lf 828759099197227040) (lf 131407411962059) (lf 131407411962059)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906513101) (lf 5903624711100845686792) (lf 15906513101) (lf 15906513101)) (node (lf 15906480301) (lf 828753601907441700) (lf 15906480301) (lf 15906480301))) (node (node (lf 918828892453732493) (lf 11543085067) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 130304007577765) (lf 9150593966940080570422) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916693) (lf 891813890416492552) (lf 14295916693) (lf 14295916693)) (node (lf 2023655) (lf 7969930285327948841008) (lf 2023655) (lf 2023655))) (node (node (lf 10537312389) (lf 7527091322972686172188) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685277862) (lf 8634085152666482901082) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913153249393756454942) (lf 891813890684928012) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260687)) (node (node (lf 4228128799) (lf 13690830888) (lf 4228128799) (lf 4228128799)) (node (lf 1859779) (lf 134705744969760) (lf 1859779) (lf 1859779)) (node (lf 15906676901) (lf 891809487940616214) (lf 15906676901) (lf 15906676901)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 123151745351732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 101164196741128) (lf 7449862223) (lf 7449862223)) (node (lf 1076488969238724782) (lf 7305766427282834440228) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433759) (lf 12885426187) (lf 1433759) (lf 1433759)) (node (lf 1433767) (lf 119859653066816) (lf 1433767) (lf 1433767)) (node (lf 135254830153926) (lf 7969903241739952013320) (lf 135254830153926) (lf 135254830153926)) (node (lf 9445854497302812229816) (lf 972891881070067792) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14563942537) (lf 8412670146501176623132) (lf 14563942537) (lf 14563942537)) (node (lf 1548461) (lf 136354743648356) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315872) (lf 936830091722407956) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277083)) (node (node (lf 53328528793629) (lf 15704342568) (lf 53328528793629) (lf 53328528793629)) (node (lf 125358554235012) (lf 936839990213214246) (lf 125358554235012) (lf 125358554235012)) (node (lf 131407143526567) (lf 999917870841004054) (lf 131407143526567) (lf 131407143526567)) (lf 3178833))) (node (node (node (lf 188423) (lf 819740903148535836) (lf 188423) (lf 188423)) (node (lf 1333091880732508196) (lf 1117015860944044084) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6510223437) (lf 6125039683181291503624) (lf 6510223437) (lf 6510223437)) (node (lf 1007699) (lf 891813892429758502) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 14630469643) (lf 10805715085) (lf 10805715085)) (node (lf 4362477609) (lf 1117015860944044104) (lf 4362477609) (lf 4362477609)) (node (lf 16711885013) (lf 7305577262904345001996) (lf 16711885013) (lf 16711885013)) (node (lf 1153055660864929980) (lf 8191291226307494019142) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 120407060603027) (lf 981879282806915112) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 936823497538797576) (lf 12819292319) (lf 12819292319)) (node (lf 123709622460577) (lf 7674638249566820237332) (lf 123709622460577) (lf 123709622460577)) (lf 3211559)) (node (node (lf 15100813469) (lf 8633895976193365557292) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852041) (lf 134703463465030) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355080093924) (lf 999900282681540634) (lf 136355080093924) (lf 136355080093924)) (lf 3440987))) (node (node (node (lf 614411) (lf 123154362794024) (lf 614411) (lf 614411)) (node (lf 59926403915789) (lf 1008906378532159542) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933395) (lf 1044925282630533128) (lf 5704933395) (lf 5704933395)) (node (lf 1108019663920054450) (lf 8191327237512327004198) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013707411) (lf 954848888546983964) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 125358016593996) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 7305631306099873546252) (lf 999920078253801626) (lf 999920078253801626)) (lf 3514795)) (node (node (lf 103914654638235) (lf 1035927976698888232) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171377) (lf 936825696562053132) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 1044953870738587668) (lf 15369789635) (lf 15369789635)) (lf 3391797)) (node (node (lf 1368227) (lf 112161729380396) (lf 1368227) (lf 1368227)) (node (lf 1053955576194228418) (lf 1103512764549021776) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1941613) (lf 1044931881311010848) (lf 1941613) (lf 1941613)) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 100060390408244) (lf 125355869642914) (lf 125355869642914)) (node (lf 15906480269) (lf 7010429355525432049672) (lf 15906480269) (lf 15906480269)) (node (lf 7449960495) (lf 1044926384021225508) (lf 7449960495) (lf 7449960495))) (node (node (lf 647185) (lf 136348502523956) (lf 647185) (lf 647185)) (node (lf 8707709976289488437388) (lf 125356540198966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 999900281473581064) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264583256) (lf 8781623053369664536624) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10256632915856606773254) (lf 100066027552796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136902151184567) (lf 126458467762266) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025195679) (lf 127555697999884) (lf 123710025195679) (lf 123710025195679)) (lf 3195157)) (node (node (lf 6375596059) (lf 14227767336) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 108863999754262) (lf 61029808136231) (lf 61029808136231)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1008918473160097844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 972852292208476168) (lf 16040730831) (lf 16040730831)) (node (lf 202317522370640) (lf 7674755351953225105444) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1187857) (lf 589835) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 126456722931776) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 8781587002582412951560) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007725) (lf 999917876880851032) (lf 1007725) (lf 1007725))) (node (node (lf 118757994430600) (lf 8412724189696705167388) (lf 118757994430600) (lf 118757994430600)) (node (lf 12684992669) (lf 134701181263908) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212121) (lf 7969687075554907602964) (lf 123710025212121) (lf 123710025212121)) (lf 3473693)) (node (node (lf 10625612834976808796176) (lf 94562832252972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56629748359235) (lf 134702523875376) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 7674566195271317061658) (lf 131407143297191) (lf 131407143297191)) (lf 3342673))) (node (node (node (lf 1368199) (lf 10469212171) (lf 1368199) (lf 1368199)) (node (lf 15772016813) (lf 1117018059967332404) (lf 15772016813) (lf 15772016813)) (node (lf 101553310987325458780586000) (lf 7453205256490795139080) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987))) (node (node (lf 11879456905) (lf 15033171979) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 15704342600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 8191020978444014092300) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303889002688) (lf 1044957172628963398) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 981871590655615122) (lf 11543085096) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 175926223028272) (lf 666609718516678668) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 127555698065428) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408169)) (node (node (lf 15100813457) (lf 9150449846254446313516) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 118759604838488) (lf 1663051) (lf 1663051)) (node (lf 61030211084363) (lf 1044949473094664218) (lf 61030211084363) (lf 61030211084363)) (lf 3162463))) (node (node (node (lf 81000833945388945089052676) (lf 327691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351139264859242508) (lf 8265060179407863906358) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 936849889374634032) (lf 958549) (lf 958549))) (node (node (lf 945853788618653843) (lf 6715389547731715719196) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11363716796102272647188) (lf 128656551526476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853197) (lf 7969732107153134878732) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 103914386186381) (lf 1026926274868150312) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695649) (lf 1103490770289606676) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 936833390257324054) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 1859747) (lf 9150539918246993887276) (lf 1859747) (lf 1859747)) (node (lf 44535388921869) (lf 5682227753418909384712) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742765) (lf 972878685319921696) (lf 7315742765) (lf 7315742765)) (lf 3408231))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 286725) (lf 286725)) (node (lf 24741763391493) (lf 8634085127377715462188) (lf 24741763391493) (lf 24741763391493)) (node (lf 14027432139) (lf 828739306377019400) (lf 14027432139) (lf 14027432139)) (node (lf 7315693613) (lf 7969885240535582031904) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479126669) (lf 918828887084204043) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906250925) (lf 8634031089679745056822) (lf 15906250925) (lf 15906250925)) (node (lf 14698569875) (lf 828759097586614280) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7305766433879904206896) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 9150359765465805717532) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 9150593983432754987092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 7674593209172499939340) (lf 14832804045) (lf 14832804045)) (lf 3195149)) (node (node (lf 8117414157133615939732) (lf 123151745351720) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933327044768) (lf 16443572246) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604257418382426148) (lf 891802890870751254) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309887))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1053942375476805684) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 8191020976244990836744) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994831) (lf 7969786163542802956324) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 12885491776) (lf 4228243495) (lf 4228243495)) (node (lf 16577667271) (lf 1044939576281907208) (lf 16577667271) (lf 16577667271)) (node (lf 136905775456441) (lf 936857586492899398) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805747849) (lf 1008892084880998428) (lf 10805747849) (lf 10805747849)) (node (lf 1548443) (lf 125359358771296) (lf 1548443) (lf 1548443)) (node (lf 1008928926708908190) (lf 1044943974596919308) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227927)) (node (node (lf 12819112095) (lf 1117015860944044072) (lf 12819112095) (lf 12819112095)) (node (lf 15369674957) (lf 1103512761596231716) (lf 15369674957) (lf 15369674957)) (node (lf 128108608643239) (lf 936857579513495574) (lf 128108608643239) (lf 128108608643239)) (lf 3195211))) (node (node (node (lf 11074117765) (lf 105562176487435) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1026937269984591924) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 828747002958528520) (lf 16040714439) (lf 16040714439)) (node (lf 958563) (lf 8781623046772594769956) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622121) (lf 1117004865827602504) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101272277) (lf 5682263784414951669772) (lf 15101272277) (lf 15101272277)) (node (lf 2105533) (lf 7674737351848366751806) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 1432179870104141854) (lf 74775045259272) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 141302345490641) (lf 7305649324896429572116) (lf 141302345490641) (lf 141302345490641)) (lf 3244321)) (node (node (lf 10805829789) (lf 1116987273641361452) (lf 10805829789) (lf 10805829789)) (node (lf 12027736546106338197510) (lf 1103496269726875696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 828753601236353050) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539285))) (node (node (node (lf 9740205138888510980100) (lf 100059182333959) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1925295) (lf 16643981364) (lf 1925295) (lf 1925295)) (node (lf 114912791199888) (lf 8781370829800298774536) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007219) (lf 7453376409769309945894) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252833928) (lf 15435874315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995944592) (lf 8634058123372137234508) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610379350219) (lf 972854491231731724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3252619) (lf 8781623070961850581072) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 116553870114856) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 792710508485935116) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 8191246162823429537812) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 3422855203) (lf 11543314476) (lf 3422855203) (lf 3422855203)) (node (lf 129206509478091) (lf 1103512763877933126) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407546245347) (lf 7305658338692754096160) (lf 131407546245347) (lf 131407546245347)) (lf 3408225)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 55528088969221) (lf 8634103141776224976940) (lf 55528088969221) (lf 55528088969221)) (node (lf 15906480331) (lf 1044912088490803208) (lf 15906480331) (lf 15906480331)) (node (lf 15906726061) (lf 1044949473497317408) (lf 15906726061) (lf 15906726061))) (node (node (lf 774704907479523460) (lf 1008900883591462956) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15906218125) (lf 119858981978166) (lf 15906218125) (lf 15906218125)) (node (lf 1531287650685304852) (lf 7969786148149640167432) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16712130791) (lf 7969885249331675054128) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1116978477548339228) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034767) (lf 7674638245168773726220) (lf 53332690034767) (lf 53332690034767)) (lf 3162383)) (node (node (lf 1302559) (lf 589864) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 1103490771094913056) (lf 1630403) (lf 1630403)) (node (lf 15369789605) (lf 891803990382395414) (lf 15369789605) (lf 15369789605)) (lf 3473729))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 12885426228) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 738665108095549448) (lf 7449731147) (lf 7449731147)) (node (lf 1076488969238724782) (lf 936849888569327652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302663) (lf 954868683179196480) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 112163071557696) (lf 11879702695) (lf 11879702695)) (node (lf 122060287918278) (lf 8191246156226359771144) (lf 122060287918278) (lf 122060287918278)) (node (lf 136904835801273) (lf 936859785516154954) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563844233) (lf 8633995046589074866204) (lf 14563844233) (lf 14563844233)) (node (lf 1466523) (lf 126459138850916) (lf 1466523) (lf 1466523)) (node (lf 53332689952801) (lf 8191327223218675843084) (lf 53332689952801) (lf 53332689952801)) (lf 3162395)) (node (node (lf 14966841503) (lf 1117018059967332392) (lf 14966841503) (lf 14966841503)) (node (lf 125358554316994) (lf 134702523793446) (lf 125358554316994) (lf 125358554316994)) (node (lf 135805324288199) (lf 972891874627551254) (lf 135805324288199) (lf 135805324288199)) (lf 3457357))) (node (node (node (lf 1351813) (lf 85770966990876) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 1053962166686400564) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 1044919785072312328) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 7969786164642314584102) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 14228185172) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 14227767368) (lf 3288703017) (lf 3288703017)) (node (lf 1843417) (lf 6493920523659648335884) (lf 1843417) (lf 1843417)) (node (lf 1941725) (lf 1044953873557159998) (lf 1941725) (lf 1941725))) (node (node (lf 10671595675) (lf 819749693805658152) (lf 10671595675) (lf 10671595675)) (node (lf 12953575599) (lf 134702523547656) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961569) (lf 7305658332095684329492) (lf 123709890961569) (lf 123709890961569)) (lf 3227941)) (node (node (lf 15100813471) (lf 7527091331768779194412) (lf 15100813471) (lf 15100813471)) (node (lf 48933703852103) (lf 134705745100848) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093924) (lf 7969786158045244817434) (lf 136355080093924) (lf 136355080093924)) (lf 3342681))) (node (node (node (lf 79174032212100) (lf 112159246352424) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 918834384642572342) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7453223270889304653832) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1044943976341749798) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 85765396955164) (lf 3422724115) (lf 3422724115)) (node (lf 1499315) (lf 123158993305676) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 7674539165976971395084) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 1279039888305586188) (lf 100060390408232) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 891789700288266252) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024067) (lf 1044949472692011028) (lf 6913024067) (lf 6913024067)) (lf 3244337)) (node (node (lf 1351843) (lf 8486421102795223040044) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 972891876976427088) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 7305703374689027883040) (lf 16040943819) (lf 16040943819)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9150638997438796218412) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027432077) (lf 6124985639985762959368) (lf 14027432077) (lf 14027432077)) (node (lf 1067481769849749676) (lf 7305658340891777351716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 918828892453707908) (lf 116553870114827) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511117) (lf 123157516910646) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832836821) (lf 909828288926007304) (lf 14832836821) (lf 14832836821)) (node (lf 16577781943) (lf 1044949474571059248) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 8043600157037493141532) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287311014) (lf 123159932829786) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1576312652513787934) (lf 936849886958714892) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3293455)) (node (node (lf 6375612447) (lf 1026937269984591912) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1103473179177041956) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 936845484885409814) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 136347495497780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 891787497707847688) (lf 14027448523) (lf 14027448523)) (node (lf 7449976913) (lf 7674737337554715590692) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695903) (lf 116557292929096) (lf 1695903) (lf 1695903)) (node (lf 1564847) (lf 8634085138372831739968) (lf 1564847) (lf 1564847)) (node (lf 135254830104774) (lf 1044946173351772168) (lf 135254830104774) (lf 135254830104774)) (node (lf 9187586568371679461560) (lf 999913478834339920) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139169) (lf 116558702215196) (lf 14564139169) (lf 14564139169)) (node (lf 1548445) (lf 128658296356966) (lf 1548445) (lf 1548445)) (node (lf 1585320401457250336) (lf 828747003763834900) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375389)) (node (node (lf 53328528777233) (lf 16643981352) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026937276964814980) (lf 134705745018918) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 127008828350631) (lf 127557845057558) (lf 127008828350631) (lf 127008828350631)) (lf 3211601))) (node (node (node (lf 319495) (lf 1008892087498440732) (lf 319495) (lf 319495)) (node (lf 1333091880732508168) (lf 15033172020) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6510223433) (lf 6493974564656153624584) (lf 6510223433) (lf 6510223433)) (node (lf 1007667) (lf 909828290939273254) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 1053965465221333003) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 15033172040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16711950553) (lf 7453151215494289850380) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 1044949476047454278) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698127515) (lf 1026915279751708712) (lf 14698127515) (lf 14698127515)) (node (lf 864796144030826654) (lf 1103500665089097736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345441441) (lf 1044931880505704468) (lf 141302345441441) (lf 141302345441441)) (lf 3227943)) (node (node (lf 106113677893777) (lf 100067101294636) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477229061658452038) (lf 114361558278224) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16644907238) (lf 127555698114586) (lf 16644907238) (lf 16644907238)) (lf 3473755))) (node (node (node (lf 1155085) (lf 126452897726504) (lf 1155085) (lf 1155085)) (node (lf 1351106279510409228) (lf 1053942375476953142) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1745107) (lf 6494001586253917896712) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1044953871946547238) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1008892084880736284) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 8634112166567665778764) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 7674566187574735667212) (lf 990912328639266970) (lf 990912328639266970)) (lf 3547567)) (node (node (lf 121506840682651) (lf 1053942375476805672) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557105825) (lf 134705744805900) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 1044957169273520148) (lf 15369789603) (lf 15369789603)) (lf 3424565)) (node (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173398221003) (lf 134706148212846) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 893035) (lf 891813892027105312) (lf 893035) (lf 893035)) (lf 3506533)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 918834384642424884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854109071898132620) (lf 7305577260705321746440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 828759099465662500) (lf 7449927759) (lf 7449927759))) (node (node (lf 385055) (lf 425995) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (node (lf 14967054547) (lf 127555697967112) (lf 14967054547) (lf 14967054547)) (node (lf 206716307161204) (lf 1071984266475061296) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1252017190627065862) (lf 7527136358968959959068) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16711622839) (lf 9150639022727563657306) (lf 16711622839) (lf 16711622839)) (node (lf 15101321423) (lf 7453376395475658784780) (lf 15101321423) (lf 15101321423)) (lf 3227925)) (node (node (lf 4228112407) (lf 1008926169741606952) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 114361557975062) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 1053954470104891444) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 127552475807752) (lf 13893198023) (lf 13893198023)) (node (lf 202317522370608) (lf 7969930278730879074340) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1140957193) (lf 1008918475777507404) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 128655746220096) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 8191327221019652587528) (lf 66526426865737) (lf 66526426865737)) (node (lf 208915397509228) (lf 127557845844056) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 118759605141652) (lf 8634085118581622439964) (lf 118759605141652) (lf 118759605141652)) (node (lf 1564735) (lf 16443572347) (lf 1564735) (lf 1564735)) (node (lf 123710025212113) (lf 828750302298767380) (lf 123710025212113) (lf 123710025212113)) (lf 3490077)) (node (node (lf 10625756950164884652048) (lf 918828887084269612) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630151028807) (lf 101166881923120) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805189808295) (lf 7969714100451206758426) (lf 135805189808295) (lf 135805189808295)) (lf 3391829))) (node (node (node (lf 1630343) (lf 94567060045864) (lf 1630343) (lf 1630343)) (node (lf 1417379) (lf 15301640244) (lf 1417379) (lf 1417379)) (node (lf 123709085573325) (lf 7674566185375712411656) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 127555698212902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940553) (lf 1053967664244621323) (lf 14026940553) (lf 14026940553)) (node (lf 105564995961004) (lf 16643981384) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002698) (lf 1044916486805815308) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162371) (lf 8191291228506517274698) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 100059182432296) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 1103463281961631756) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191840) (lf 7305766418486741418004) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3457321)) (node (node (lf 15101075617) (lf 105564659515436) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 16443572408) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 1044953871141240858) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3244383))) (node (node (node (lf 81000834017446539126980612) (lf 94561490010123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 8412634131997808754742) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 7453232278088559411208) (lf 1794259) (lf 1794259)) (node (lf 958517) (lf 972878686393663536) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 7084324429206577840156) (lf 1220629) (lf 1220629)) (node (lf 1387172460461588500) (lf 136353133035596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853149) (lf 6494001588452941152268) (lf 14832853149) (lf 14832853149)) (lf 3260681)) (node (node (lf 88521223348365) (lf 1116998268757737512) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 936830094205911060) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442819) (lf 972862187813158934) (lf 15772442819) (lf 15772442819)) (lf 3359031)) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 1495254455284244554) (lf 5903588682303826657288) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 893029) (lf 999900283084193824) (lf 893029) (lf 893029)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 9150593961442522431532) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301387) (lf 7305541231908302716936) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 1044943975939096608) (lf 7315497005) (lf 7315497005))) (node (node (lf 95118293049477) (lf 954857688062918700) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992677) (lf 9150539923744552026166) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 7305703361494888349704) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 1044939578966261808) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 94568469331996) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512780695877238806) (lf 123159530176596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803997) (lf 7969741114352389636108) (lf 14832803997) (lf 14832803997)) (lf 3244301)) (node (node (lf 8117414157133615939724) (lf 126450682888232) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602263833815416992) (lf 1103490770692259866) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603345246266892324) (lf 936838887815544854) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 25841275035683) (lf 12214255668) (lf 25841275035683) (lf 25841275035683)) (node (lf 7449747535) (lf 1044916486537379848) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 8191147092427720228900) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302673) (lf 1053942375476805643) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 8265060184905422045248) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 7453376393276635529224) (lf 14967005383) (lf 14967005383)) (node (lf 141303956185305) (lf 972886383511928902) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416458901) (lf 1026906483658915868) (lf 12416458901) (lf 12416458901)) (node (lf 1564851) (lf 126458870415456) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 7969903243938975268876) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 14966595743) (lf 15033172008) (lf 14966595743) (lf 14966595743)) (node (lf 14295867525) (lf 1103478676869480486) (lf 14295867525) (lf 14295867525)) (node (lf 135805726957799) (lf 972886377069330454) (lf 135805726957799) (lf 135805726957799)) (lf 3244363))) (node (node (node (lf 1155205) (lf 112159246352395) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 1117009263874179124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 7305604282303086018568) (lf 16040845519) (lf 16040845519)) (node (lf 958547) (lf 828759099599880230) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 1053958868151468043) (lf 3288473609) (lf 3288473609)) (node (lf 3288719401) (lf 13690830920) (lf 3288719401) (lf 3288719401)) (node (lf 16711885013) (lf 5903624713299868942348) (lf 16711885013) (lf 16711885013)) (node (lf 2007277) (lf 1044943977952362558) (lf 2007277) (lf 2007277))) (node (node (lf 10404098780955983101962) (lf 128653330300956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732417495893667069982) (lf 1103472077786349576) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025113761) (lf 7674584206371291693076) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)) (node (node (lf 106113677910173) (lf 11543150636) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503777987) (lf 936845487771353136) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 7305658335394219212826) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178841))) (node (node (node (lf 79791760605864921497911300) (lf 100059182333963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1925283) (lf 7527136373262611120182) (lf 1925283) (lf 1925283)) (node (lf 1008921229322190992) (lf 6493992579054663139336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 7674737338654227218470) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 15704342539) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 828747003226963980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260675) (lf 1071984268622544976) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 123151745187880) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691389105) (lf 101164466003980) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 1044943975133790228) (lf 7181475939) (lf 7181475939)) (lf 3506477)) (node (node (lf 6644080675) (lf 7822338316140471222316) (lf 6644080675) (lf 6644080675)) (node (lf 120410282221763) (lf 1103496271471706186) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040960235) (lf 7674593220167616217120) (lf 16040960235) (lf 16040960235)) (lf 3440993)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 9150611975841031946284) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980237) (lf 666607513118081032) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 8191327234213792120864) (lf 15906676941) (lf 15906676941))) (node (node (lf 918820095555379332) (lf 1026915279751708683) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 103915728511141) (lf 8412724203990356328502) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531287650886656020) (lf 1044931879700398088) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 2040055) (lf 8191246178216592326704) (lf 2040055) (lf 2040055))) (node (node (lf 14295408787) (lf 10469408796) (lf 14295408787) (lf 14295408787)) (node (lf 855785096552530086) (lf 128657088397396) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53332690034719) (lf 7969786150348663422988) (lf 53332690034719) (lf 53332690034719)) (lf 3211535)) (node (node (lf 2214846491) (lf 1008918473160097832) (lf 2214846491) (lf 2214846491)) (node (lf 1663171) (lf 891800695404544032) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 936839987327189014) (lf 15906709733) (lf 15906709733)) (lf 3506497))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 112155286896692) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989319) (lf 747672307484508168) (lf 6375989319) (lf 6375989319)) (node (lf 131407344681134) (lf 972878685588357156) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 1433735) (lf 1008911878707740736) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 8634031095177303195712) (lf 12819243183) (lf 12819243183)) (node (lf 135254830153938) (lf 1044943974328483848) (lf 135254830153938) (lf 135254830153938)) (node (lf 9445854497302812360920) (lf 999910180299456586) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139157) (lf 9150503880653881835548) (lf 14564139157) (lf 14564139157)) (node (lf 104466222563482) (lf 9150639028225121796196) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332287299617) (lf 1044953870201716748) (lf 53332287299617) (lf 53332287299617)) (lf 3195163)) (node (node (lf 1318945) (lf 15301640232) (lf 1318945) (lf 1318945)) (node (lf 116561924341892) (lf 101166210834470) (lf 116561924341892) (lf 116561924341892)) (node (lf 128108608413863) (lf 999913472794427414) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 1117012562409111604) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448841) (lf 8781343808202534502408) (lf 5436448841) (lf 5436448841)) (node (lf 974899) (lf 1044931881713664038) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 4362477613) (lf 14630469704) (lf 4362477613) (lf 4362477613)) (node (lf 2040025) (lf 828743704692031500) (lf 2040025) (lf 2040025)) (node (lf 1941693) (lf 1044946177512521798) (lf 1941693) (lf 1941693))) (node (node (lf 120407194837147) (lf 864785690750451752) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575583) (lf 1103490769484300296) (lf 12953575583) (lf 12953575583)) (node (lf 123709890896033) (lf 7674593213570546450452) (lf 123709890896033) (lf 123709890896033)) (lf 3309861)) (node (node (lf 10805813393) (lf 8264961094718503436332) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 127555160989744) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 891813891624452122) (lf 136355080093924) (lf 136355080093924)) (lf 3359067))) (node (node (node (lf 106507) (lf 112155286634507) (lf 106507) (lf 106507)) (node (lf 59926672416805) (lf 954863182198407222) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107603027) (lf 7674584199774221926408) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7969930279830390702118) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 819740897712603164) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8634103159368411021388) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 7969687071156861091852) (lf 999920078253867210) (lf 999920078253867210)) (lf 3449251)) (node (node (lf 88521223397525) (lf 918834384642424872) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 936825696159399948) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504023779) (lf 8781587009179482718228) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 12013838499) (lf 8633995055385167888428) (lf 12013838499) (lf 12013838499)) (node (lf 129207314768067) (lf 999913474740699216) (lf 129207314768067) (lf 129207314768067)) (node (lf 15772442827) (lf 7674638256163890004000) (lf 15772442827) (lf 15772442827)) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 128654404042796) (lf 125905692565637) (lf 125905692565637)) (node (lf 130306155323533) (lf 6493920521460625080328) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7674593222366639472676) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 123154362794036) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 8634103147273783115830) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564368533) (lf 936849886690279432) (lf 14564368533) (lf 14564368533)) (node (lf 2023607) (lf 8191327243009885143088) (lf 2023607) (lf 2023607))) (node (node (lf 14295408773) (lf 8264961085922410414108) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 8634103167064992415834) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101321435) (lf 972878683977744396) (lf 15101321435) (lf 15101321435)) (lf 3326223)) (node (node (lf 2080595991) (lf 1053958868151468072) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1103478676735262756) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 972874282441244694) (lf 1892455) (lf 1892455)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 589876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448519) (lf 909801896485765128) (lf 14027448519) (lf 14027448519)) (node (lf 7449747505) (lf 7969885242734605287460) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695919) (lf 589831) (lf 1695919) (lf 1695919)) (node (lf 1958063) (lf 123158187999296) (lf 1958063) (lf 1958063)) (node (lf 1777753) (lf 7969930263337716285448) (lf 1777753) (lf 1777753)) (node (lf 1007723) (lf 127557308973136) (lf 1007723) (lf 1007723))) (node (node (lf 14564139145) (lf 8634058096983858167836) (lf 14564139145) (lf 14564139145)) (node (lf 12953559213) (lf 136354877866086) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738332016672) (lf 7305604288900155785236) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391773)) (node (node (lf 53330676293661) (lf 819749693805723692) (lf 53330676293661) (lf 53330676293661)) (node (lf 125358554316932) (lf 127554489901094) (lf 125358554316932) (lf 125358554316932)) (node (lf 135805726941383) (lf 828750302701420570) (lf 135805726941383) (lf 135805726941383)) (lf 3244369))) (node (node (node (lf 581639) (lf 1053928081825431563) (lf 581639) (lf 581639)) (node (lf 1333091880732491784) (lf 1035953265466703924) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 53331750363153) (lf 828750301493461000) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 936849888703545382) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 1117015861950873696) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 15301640264) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 8191327255104513048646) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698143899) (lf 1053936877918584872) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 134705744773128) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 891813891221798932) (lf 141302345375905) (lf 141302345375905)) (lf 3260711)) (node (node (lf 123705863938193) (lf 8412580083304722071596) (lf 123705863938193) (lf 123705863938193)) (node (lf 1477229061188665352) (lf 134704134553680) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16644907236) (lf 7453376403172240179226) (lf 16644907236) (lf 16644907236)) (lf 3490139))) (node (node (node (lf 42334217805837) (lf 136348502523944) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351139265060642852) (lf 1116992771199664182) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 14698586323) (lf 828753600028393480) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 8781623047872106397734) (lf 991349) (lf 991349))) (node (node (lf 12013756563) (lf 1053928081825529884) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461703204) (lf 126457528238156) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305051) (lf 7969714092754625363980) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 86322065875085) (lf 12214255656) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115288670369) (lf 1071933685383413772) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 101165404733462) (lf 15772475619) (lf 15772475619)) (lf 3473717)) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173398212802) (lf 5460866824533992112136) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742821) (lf 909828290536620064) (lf 7315742821) (lf 7315742821)) (lf 3539301)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 954863182198259764) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 7453151213295266594824) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 7305703376888051138596) (lf 7449927727) (lf 7449927727))) (node (node (lf 647199) (lf 918834384642424839) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (node (lf 14564352199) (lf 1071957875511640072) (lf 14564352199) (lf 14564352199)) (node (lf 1693419988264583256) (lf 891817192172601406) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1252030384766599174) (lf 8265006121918684200988) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 16711688377) (lf 128657491050586) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 7674737324360576057356) (lf 15101321375) (lf 15101321375)) (lf 3293461)) (node (node (lf 6375596055) (lf 1053962166686400552) (lf 6375596055) (lf 6375596055)) (node (lf 14295867587) (lf 1103496268921569316) (lf 14295867587) (lf 14295867587)) (node (lf 13208400238163494748198) (lf 122058139484182) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 127005875364007) (lf 1117004865827602484) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 5903651732698609958920) (lf 14966972619) (lf 14966972619)) (node (lf 1657385143260282928) (lf 1044949473765752868) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 2214731789) (lf 1053954470104891403) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1044953869933281288) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105589) (lf 127558248497246) (lf 2105589) (lf 2105589))) (node (node (lf 118759605043336) (lf 123155772080156) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356211759) (lf 1103463281693196296) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179345) (lf 7305631310497920057364) (lf 123710025179345) (lf 123710025179345)) (lf 3522845)) (node (node (lf 87046201075363972919820304) (lf 1008900880973856812) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12027628456416746422278) (lf 1103486374122078256) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9076870068535266394310) (lf 6493992588950267789338) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597))) (node (node (node (lf 1122313) (lf 94560953106443) (lf 1122313) (lf 1122313)) (node (lf 15772000419) (lf 15435874356) (lf 15772000419) (lf 15772000419)) (node (lf 123709085556881) (lf 7969714090555602108424) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 1071957877524906022) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (node (lf 97318457409680) (lf 8634031101774372962380) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765696389844703002650) (lf 8781316788803793485836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3187075) (lf 1044949476315889738) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 105557411659816) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 666609718919331852) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9445746397716005126304) (lf 7453376399873705295892) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522857)) (node (node (lf 8265006124671624773776) (lf 918828887084433452) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 99739700883462732043010058) (lf 134705745215550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355992209000642732130) (lf 7305649331493499338784) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3277151))) (node (node (node (lf 81000834017453136398098442) (lf 819749699241558060) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686309) (lf 8633995060882726027318) (lf 11879686309) (lf 11879686309)) (node (lf 1728707) (lf 7674593206973476683784) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 999900284157935664) (lf 2040053) (lf 2040053))) (node (node (lf 29139004465171) (lf 7527046286976412385308) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 8634058127770183745620) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 828753600296828940) (lf 15101305045) (lf 15101305045)) (lf 3293449)) (node (node (lf 103914654638221) (lf 12885426216) (lf 103914654638221) (lf 103914654638221)) (node (lf 7121298999747529801888) (lf 936830094608564244) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442787) (lf 127553683800086) (lf 15772442787) (lf 15772442787)) (lf 3522871)) (node (node (lf 29139809902627) (lf 8265123224305089069100) (lf 29139809902627) (lf 29139809902627)) (node (lf 12249124497688531386380) (lf 6051162634893771505672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 893005) (lf 127555698163744) (lf 893005) (lf 893005)) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p33335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e021bfc3850d8a0dfa3d4c7870f511cb6416872ca0af01bc060826d006e01e282ac0e90235414e06a82e2a0a30c64171504f8356410a3efc357068d1c4e0f5821e8147028c38988090fbe1442826c2b70c65136e26d8f0680db0344036504b819e109405150498e26028a823c0e3208b10dc05c504381c6404e21c80b88ddb1bb403e472585620b8a388c05101460144388881d0e4a404c08d5041833a1d6281fc7950ded1ba602880730dd2407240bc8170f261e441b0503d8b2e3c6a81dcfe7038140e602e9032a06f038c81950358f2e1e9641787a4a0670aac05c503180a240c23ccc0a30e1a1c44416881d0dee1e64818c065000e0efa817c4c5075d40b602d82ad017140ae0348fc7038140960cc8071204940a60559027816e0b7a3acc3010eb1409607783011f853ee60518711103a1e647dc5023805e01f2810c0ab05c5407621080510716407280fc051203b0f3c1e05017a02e028a80dc2bd0c5d406615b862ea02f1c4437d80668e2f1c5c051411d80a2047280ac0a701660b7a809c2ff0481404616682cf12fd403e38680a2a01b088c11a481b906a206c32e500b8aa611a2804c051049a00cc031476d8df61db2803c28901194016062824f053e1d627dac18d014e02cc1a38f9586ae0b8a3acc0511f6a1f843ac8233001e00147ca4fb580a21bfc3948fb4a0070144090478390121e0a7cdc0a31f360702800c0a701660b8a7ffc26b05b53ff64e087309f4300540518fa10dc13fee05b84688f3f1e1c3cf4ff986ce0b8a376c6ed01453fde0f682188e1f1c3c0514ff581aa0b6a7f9cfc703753eae0f58faa9fe3014405e807900ca3fbe37d87069fdb03f47f5c4b702753fa602880c5032206ec08d8fe793821d127f2c591043d3f8e06f82e28e171eec3c3870a9fc3035414882da9fbf07440c24fdd83ba158a7edc8230f153f6615682409faf1a747eac6bd104220d44194fd38eee1d76409875c9fa3041458746f38de61f0a7e7c5cb0b811f4641a87d09f9b0b4c1ad4823904a208a38ac71501451ef641a87bc9f9710ec05c4fc9903a1d527e3c7450df7207437d4fbf80aa093c7df4fc580a604727e1c05302453f0633e82f70fca1a727dfc03100c51c1641787049e0f197435e8f0710311d4630c8b1e8e4307641c346ed8e1a20b438146e98f3e028c37687168dbf1d443ac86df0dd21bdc3ce87209f7b1c4405147218e42019a7ddc81d0f313ee62cd8fb787160f127dac0630006046a7d9c03f1e513ec621a80b88dcb1b9405149c1903a1c92372c725103a1c42091c0a30e221b9439281228edf1ba43b74721800e0f02106c82d0e41082610589c6840b0814106820913813e660298f989f5f014c01980c51f5b018c7c6c0a31f1a1bda7d5c2b900b60c2c120473390121cca036c059007601b27c8cf910ea13ea60cb811a9f4f20b43a8472f905e1cba3cac82d0f293e9605187110dca1e641df4fa381461cbc7d0c82f0e1d3e7e3a081bc9f3b032c0dd80a31f373e343a04f9981de3e5e05187110dca1c9408e47278e4e20243ab4f958236018c7c9c7211f2320b437b471b905e1c6a7c7c6e90eb11ffe41a87fe84471d6405186e90e29086e10d801b04451dae16a80a30ed63e36416870c9f17010c0464f8980b60ae40f58240902318f4378c6f110213e1e0208f16906320c435e4f85877212c23bfc69706320bbc18846f58dea1dfa0fbc683098e1aca0fac1f503ee19ca7b6c3390a123db2379c6f310511f964108773906a1dca377c8230dde1e2c1ad45358d7a14d43f288329f073cfc015477d907e1df27c0c22d1cdd3dfe3de87e5906a1f927bec1b706b93dee34184750992141c08a849a9e830be43bac6bd1e821dd23dfc8250f7d1f3e3e7883f0e693de641f87ce9eef07642b14f75865e0bcc1344f738e723dc641287749edf142404281d7030d3db60ea8085030d3dae19c86d29ed30acc1344f678d361f9e298846b904620943f3446188c202ac2354f658032009c1d74f63865e07b47b0c2b504d13c861ca8f209ebf10f41ca83f69ebb029c05585249eb71a3c35a4f59866e1b4a7abc3cd195d3d5602e869307953d4e3cd8f5190121c9a7a7c05d087a3d361e585ad8b4616b43394f4b834e14927a4c0b100553d1e2fe8f458cf2161c7a1c6bd0fe23d0641288369e7f07bc0f88672895b1a4c256805d087a0f2a79ec68f0d5d3cee22380b89e73140420e4f378cce19b42574f358d1a1ad23edc82d0fb53cce05280ad03bd3cc62a3843908d13cbe1718f2d8166077a795c05901b601b2794c05900d93c9e06f837705c53c9622d8795105a1eca791c2b10c613c8621e83f0896712cc33484ac8a9f155c2a786d29e3f151429e86d29e3b12bc25686931e353c4e1c78f129e3710dc78cc05d071a0f2a78bc05901ba01b278ac1a70a8e10e42924f13880a10d41f84f118d7a0d6c41988350f113c3e284833b0da53c3628486d29e171ae41ee85f909ba3c2635e87cf1e0f20fc4184f058cee1a742c28f0390421fbe41a87ee9e031ae43038eff84ee3bf635e8765102620e277dc6630c2614043694ef98d720f742714ef781f2056a34fc677097e1a8223dc6770d121a7a23cc47908f600aa77ac6770d3e193c17b4ef38c020b3c3214ef183e60acc1244eef8bfe0ff2776c2cf0c0209da34dc6770d353bae227845515d5) (ReplayFast.packedGroup 6 0x12ba8a5c15509e1452617382f8a28f15d401551458f8620a434d51438f7e122a8a0c8210d3544fe411848b0c9a1a6a89ec4530bfe0ffa89dc5750ae600aa89cc155226f11f4278513586661b4a0ebc4c50ab907260eb81c9017144ce08a849aa2630b3c13c512f820a05aa896c7f9103144ae19e835ca25304bc0c251278d7a192434d51258f5a1f52891c1ed04d14476039911ca2433f5434d511f80e201bc0db8168a23b159c2f1511b88de138a39dc7ad0e751e7602a879d1f763e3c7de800b04694466039842d0fd5445e06980b8a22b13ec27a50bd837642f403c5113808e023a888c049043d431e07090c69a1b032405e80c71a19443e1e0910da07e019a885c1a701c2404a41ec053107a3d4c08d5109806a014c05f9105105e441e1068702a20b059403c510385420d641a151018d02087a87fc5770be143f615083590e2a1d541a150fb8a06062a87cd03f00c943de27b850102b6006404750f58076023a2b0c52108fa13ba275c4eb1ded156e2b086c30ab543ce03c90bd037943c606d90ef80823ca2876c19d0602046a875c47d09ee145c27750e981c60b7a831c57f20c50e662d885b70ce50e5e1cc83970ce5439e2a98460a1cb0abc1b390d6a1c740ac1d750df8302437c870c37d06ea1b4a86fc17f0a9e0b8c17280b70116119a86ec4370795421e14b9086a1b70d9417050d988de13727c8c1e320123e4411950d781c60b8a86ac4250fd5434e2c885d6a1a30dcc36950cf9fde01ea7abc42f1ead3e7e1068f9ea19b0ac416f50cb87f201ea864c0e308c9431e2a381dea18b141436950c3869e02e279dc1ad1e754306297845aa17f01341d750bd8e0a1d0a848c44721213cee15e8f3aa1771c7438350b98aee171285bd07500c542d6282849aa16700bc03150b1876242be014821ea15b0bdc3b9878906b542ae29781bc8e4f3f14393823aa1533f14373cf510dcd429e21b84629eb7034c7ad50a58b2e1752851c36b0da542860349075a0ea1bda84fc38d075d427601483b0a1371fac38b86f70f3e019c84cc007077d3f9e7f38fc4a12f1fac7cf50958a7e11a2849c15d0231424615e8630a00b401438c508f80420862846c26b0121422e37d8066a113111478c5087882e0242842c19701de3f12841c7b308b542067a88fc4a0ff182c369507d9e86161283dc591076541e603c90778e0e1bec0315075841a0472839c0d7082a0242838c38d076541be383905d93823f1282ac6bd0f220d72823c50103bd40ae1c99025872219ca811c19b0fd5407e0318f931f510a66022829908360242807c6a90641403615e8354a00b08347e24ff1906e1fa42984fb78f5e20da7d7c46f09113d6e234905d08c90c5634b8316861f0c3c33583148e23016c388470d819e1c327abc19b1f313d3e028902a8ddb01bc3764f4d80aa403279ec05d1e991ba621486e88dbf015c36f4f2f83223eba256c4ad095d3bbe1ca8f4e907f0a94812483d88563eda41dc06f1fe120e633f8f3c906b19fc7ad483381be3cba417c19120a920b602e9046823b064408e48258322401240ec423203d204e03790229013012410c480787a63d5a033c05100cd018e028806280cb0144032406980a201a22f0c6b70bc1178e35b85e28bbf1adc2ef45dd8d6e1772270c6b909c1137635c84dc828f01c40a3423380aa08ca03ec06f00f902060378080829301c40a4414b80e2052a1e0c057078101e6037807887c301cc1f043bf80ae0efa1e2c05707890f0e02b83c2846f015411b423b80aa08ea11ac055046908e602a8238823f014c08f412180a6048208dc05302350f7e03983de80f701bc03d407f80de01fa401c4531ddd0bee33e82fa85f319f417c42fd8cfa0bf2247c67b091d123633d848c891719ec24542f78cfa0bda34ec6770d39138e35c84e289bf1ae426f46a18cee1a82244c67b0911161e33c85868b0719e42c145858cf216123f8c8250fe11ff641a88328f5720d43d54761906a1d8239bc8350e6d1b8e40e86e28f9320743e4474d903a1d3238ec81d0e391fae416900e8dbb20b436e47a3905a201a3c9c82d0f451e463c987908ef71e4c3bd47698f261da23afc7930ebd1cfe3c9873e8fd31fac3f447d78fd61f5a3e1c7eb0f851ebe3f587ae8e7b1fac39e47f99026200a3d6c8130f591e8640987a08fe7204c3f9465d907e19723f1c83f0ff91f8641f87f88f0f1e1c3f147cd8f0e1f323ddc7870f751d3e3f0874e8f9720243e5474790121d1a370c82f0dc11d2e417874a8d7b20f435e483790761af2419c8330d79206641c86bc8dd720dc35e465d9032197200ac6eb00291b9e37380148dc71b8c00a46e18dc2005236ec6dd00293fce06280511fe53ea607780531f5141960c790649fb3016c7ec4f358cfe3cd2798c0e11e61165634085948483016c120424980b60922122c05b0489090e02d8242848f016c12346af8cfe1aba24dc68309350f2e02e83ca8d6319fc35846b58cfe1ad2359c67f0d6541b601f8f2aa0d703747d94ef180b63bc2834c60f0da53fce7f98062a0cf09ac10c506580e203ac0af8146a05714bc1e9902aa0c715f40155061882a119282fc7770ecb204c3b24fbf818e3efa82ec4170a9d416e0548630a0970e9408c470da09614b4386882d0e820b3c0e0478193821e0282cc5250f0b11f427a47558fc21e121c2c755103a)) (q (ReplayFast.packedGroup 6 0x41ea942d28325094b760c1808ca5b711a475252d9803e005c0bc8118a4fb164493e52d78b220a4410e50bb80de00bc03d87070e061bec4e087eb00c608ac08d4db982ca42ea674cce91b72058c6794ce982ca057c6744f4b841a046a65ec0b100b2132465e813b22ca3d2a96ac8410fd54b4e1f485f0852b0a5416d52d186020a9437250a5a14a0f12967c3a50bad4b361c583dea597065c7cc52c9815a007c786815aa58f02bc056836306a94b1641092c38ee60bda960cbfb18262fdc0b08c1097f72fec5fe8163187d2fee0b2815f17f54afe10786050b0d4af62c783b0a17701ec85d810a908f01640378073108e30142078c94a577115445252b980b23272613c059184d443e0098005221d4ade02c8c3ca56b01646315293866a4a4a91bc605246d4ace37b8795077d4ac601180170b1e0eca957c6110da532f602e8059197a0f3c76b4231a0121bdc11887eaa15b0ba485652ad85a60d82955c05d00b6016463d8e1504a23922954c05d00b601641e683d318f54a9e02d805918fe385c1288e4aa54b092c1268c8ca3034604951d22305ed3b96056805d1b5a3b44180859b1d92403477252a18d1e4a7e02e8475096121d62cd824b10e93a5e86b8e96a53b133c94dd1a3016202b402e85250d1e11f4258529986ae4a3294bc24b191d4a5600b80210c1e184c11051838676460a949c4fd02aa0612948c0e91f2d4a3e2838509075d4a3605780a505c54a2e1988382a51313f4369528780b6016465c8e71049a38fa942c05b00b231dc72382511c254a0e127824d1c394a062b785c4a4ff093c73c527d802e008410f527b8162029423450318dfa1e6c1e79030a207064c88152799f26048236fc6df046949de176927586660cba939c1e3054e08d2845c45b21161eda938c445079549be2d791d0a4db02ac0548632a4d7103c934c38f07e1499e15180c11f7949960fa82409e1b0cd4786526380a6067c38a526181a605c4046439d88fe0e74339525f814a0e3c025802aa4bb067408d47f98ce611042f5839d07e51f563fc87d4a4b701640ee813a8f9f016c05c41698f9e05a292cc3310da5495e23a92558d2e19ca7acc6d91eb1494e2b38582a4a31934327920ea49f140c2af524d8c9e1a72925c1a5232d492636786cd248f061c0c28043012145ae2ca804d22d549163038077248720643d68402a4831a5c25551619ee21fc48b082f89f6f3edc40145dd8c3215ac2ee523f8c0a081c165827ca47b011c04a480f8fe2203a91dc1fd0cfa48e63758f7105ed07de36b81f69e0f1a2c2b58f06a46f081c2c35235889e18ea919d19b0a6548c626591eea45f07741c3522d8f861222915c509083934f630087fc9a6b34f469a8161199d48a617c92278ef620ac34d513f81fa44fa912c58524471fcc3bb522185d20be290fc203243b0ba47e0515d89fe457290dc689243319dc7eb5217898a158a89fc677097620dc37587c3227d48561ee85dc89bb0f7426e521388de122a908c3dd0bc5483e24582f9241b1dec3e2520b88ee13d22d0c5a10ce5482640c86f10c7520464088818a40f0c7c8f7520590321fcc2c152038ade19ca900d12d0bbd47fe40c86f10c7d0c163448304a3cb1dec8f251fd871646428fdc46f097611ec8fcc8210f7a1222182c3050d361bd441551f7905211ea8fac02f00ca3fbc409438183a20e028f9c7790f8612328f8c6f3091547be34786b299db05940af8ceca287450c37551eda2ce12228f5c6b90ff947a63f787fd0ca216128f3c68f099e1b5c35951e590561a728f1c16319ed478615991df83e6090a8eecf930235476e15691d0a3b3011c04851d788ea12bc25884431e3109ce33e87730ffa09cc17e51d58d7e07e60fc91d383f619ca8e8c1eb0485473e8b7833b011d47361c88475075d472e02a81e30db9472606f837705b5471e216838b0b360f128e2c59b0785470e039842b0fd5470615281a11f7946fe06080cb17f946ee02191baa37b14a428a51bb81aa0a0c04851b981be069405c51b786ee0b728dac0df2367069c05c51b185560b7a8d7c43708c946b668d80351ab53bd61ae87890f161dcc4118ef4a30317f48c044df88de137a8d5c5871e073c0c34e51a98ace16128d3cfd508f546963788826a1f343e41df51a380ba12ca8d0c0e101a6335a886c423079e44341e1519f805e0fec03d519d832e03bc0a3519b8fd220da865c0bd005e431c2a3846302ba432a8ccc0c908423e5a8cbc2b50171465629384c0a32703a40778cc4a3231b8437c4f9780a63e5a8c7c04d1fc94636074816320bb065c82e8731028d462e026802aa31315e434a8672a2e710f48b946e583221b94090473b80ee100c39d816aa30f0a5c172c0d501210b7617280a905b946167b8878aa3071424045818aa30315942c2517f89aa140c2ae517d8dae1b4a8bdc603080145e615a8354a2ef19ec40c517581ae119a8b9c39507950ede33e8818875b0eb400e83b6a2e320643788642a2df035c048516d808e103c8b5c38f075d45a6174877b05ed459e3e18836a2cb13e423b849aa2c717dc88e51618cb2160a8afc7bd0fde160c32b8488a2bb11d4262849aa2b705540c445e18bf620c43f185e0a2b320643fc85e2a2af19b42ca804d07220eba8aac4750935454e34b8310a2a315c42f8514f89f60fa4277514b89fa452a8a6c6970992) (ReplayFast.packedGroup 6 0xf4c74648458db202bc1e783d1108a15149468e92908b3a5c77045578162029402d804f0042031c42283cf07a2212c127884d1dc236cc7748ed10aae11947208e0f07f210540198191209634b2426c6d9015e02b42a485451c1636b441282ff06020d54764484b9ce61514737484580ba016c4228e6b0a8a32f2422c24f10f1088e1408d6511d2017402c8021109a47941118cbd195e3b4463592d90db24a3496e8c868447479402c91a300424b9c65b8cbf08464a847688c712552016c02c8c8103c630ec05780ad009e1b642a4928d18be32340c880cd053e092c1118ca306aa0bfc1198fc910963ef2111c29f0322013c18083590466211411152e7a3ca016402d8021079a31fc65c8ed118de4b6436c928d19164b761258878a5b34a84954c1270ac54a86011801709324a7e28083aea3cb017402c8c9319320f3464b484d816202944268464a0970a7c0f1826d209546fe052801725b9412e376807d077a1c1c7e48234988b0dcc86b484d9aca23a414091a308264b7c78f884d1013007c00b80211012444419d904a909b359414091a308264b7c62291e5015e029442682e300b2323a426c8e91aca0a048d18405082a104c96f8c451e3e151c056801f002e0cd408c884d1f33145c0ad484d80b246fc08a8f9900ba016c02c8c7b18b2301c6358c47049605844264f9980b6016461e8c8318c632d4626829f032201cc2148f98a3cb151429e9258a1b70cdc14d4d7583220702622c8e925be104c6b282812346007c00b8f1f066a311408c488391060b4c42e4c91a3ca4882622c3a50b9b4a7c95085cc984b008c00b841109320eba29dc41308c90a066b288e900b23094140853f0a750a0661288e900b20a0429dc12f19350a064748d65184a35d405780a500b601642a1853b0a824aa409784d118ee30cc5a68c571d5e1b4c96c8c4501de4b9c152829f1922321414090daa5cf01640118017075e0fe442380cd186606442118f96a56302bc05282dea553309402c92e711d137f60aa82ed065d35d66128d7511d130966b288e911c6016c0118017184a14fc2a1853b0a8237f4062812f09a20ecc75786810da64b6476c8d9d1ba2395c0778eb720f630547164ed9802e031402e805b003e0f3c6cd8eab1ca6064483d8e2b20121bf43a3909303793abe01180170766183c1d74dfd80ba04bc68ccdf9079e37d2612cc25025e04a46fe4c2580ba30940978ea8984b0f3c76c854b0aa21314062805b009e008c00b83b3075e1a0430783f9080a1054369812f25b2374c72d8d9f1d5e3464077819718493b660978eb49c6f09347164c27984e38f2446c33b111935d602e8059025e324a6b8c64f05f1359647188d89ac70c047624cbd80ba016c73492a91ccd304671b83d31c692dee76a83d31db123a647188e900ba016460e8c111ac20f4c5bd8cbd00ba016460e8d6700b6353483d8c271a892dee474805d00b230746088d611ace0f4c6b180c916f63594698805b1a9a238c0528023002e150c29d85411a7e0644268907b25620ecc6a286d30b0200cc0f1824d20121be437e874b0e8e084c0de826b02ba02346698161064a34da60dc05d00b230741e98d630046005c8174c1180ba23a46b28c1124f523a605880a511d20f3c1e88c1b1ae635b484a8d74983723a44718c1b24f635c285dc24f10e535c61e78d7124fa351a6b8c05b1a9e309e1268872983723a41e883cf183530962148c2382c242ea60dcc1b099a35c260dd15d25be016c01180170a2e30446998d4f1ad641ec95883af0a8615046a392c91a8234e406280ef182b41d48044c1180b214fc59fc547027523a661388e300b23094474884900b630546078b3f1832013c0118017182e49ec6108423079a32f46118135076612742518c130b1219cc0c880cd25a23e6460d8329182123a602c88e91ff3133409d4c1780b2016c60a80af014a0a9414f8c1b1ff2305a474c5430a8e308c1e68c2091c70164293845511d2238c97ad27b18414bce3cd8fbb1ea23ef40048fc491c7149c47484550162029402e805911c611a465452f18ace17dc2c248e391d202c4052846911c54bbe2b78594a5d319b433384b0a52f4a5c64148e388aa4a7405880af00b6016463f92ef196e12fc97488e30b3618c465d52ef80b21154973c12f192d4b8605780a50bae184416f52db89da1492474d2db25c204bc22a88e907a21f9c97352ed8aca160a975c2a50eb14b9e47483d125ce4b8422a929d0162029402d802108d239bc7688e3d049a21da768c591222123a694e8ed1097e23a2768c4551da14ba625f84b911924a7e349929e9da302c4052805d1da14b9e22a92e725d13b462348ed0a5d302c4052805d08d23b52973c3d125c24b6c22a80b1014a04bc2348ee2a5c3115405880a525c2171e2348d6c8b87171c33385c2a5c3115405880a500ba4b842348d60a5cb14148aa52e188aa0f4493d92e1253a175a970c05b1a9e4a742c88d47049a21dc3f3c7e70d414b7e01180170d061a041d952db88aa02c405292db08d2356296dd2df0252115405880a525c2017422a80b1014a0f4496d52e39d7a0f4475552df80b24b7c0a052e188d23aca96fc45500b6008c00b84c924f62f5c75a8e571b3a37e475b84a3093a03140c883b320f61624716867320121bdc106811d024203bc1808dd106523a8283dc023002e))) (q (q (ReplayFast.packedGroup 6 0x5740858719041a43b41958ca09a4f47246434d0f896e01748b284b30a2e4a74461c8c3097e232267dc03502c6042a672c05900ba30d40ce819719420c8c6234c458046005c27f929e9847016402e8c35032203a402d8c7b184606f43a2874313821cbc8768ca1064641946234c2380ba01640b28c07014a005c0ae8c1f8666023260ec035017e36e260dc5510da6105e05880a5082e119260bc2ff0241303e180882491071a4c25a487f84da01f238bc5110f0e1caa386d02f08c5088e43f8023002e088c118c4c9075d088e118887f025e088a2e3c05b00b231fc0668c52844721fc26682228a2b4b8460942238a2a088c386842f04624b7c43f805b0e2e171c93d8d331a9e067c4418cd70832103c20d8d691826354c039804f10a5220e96f927b0d5a0fe46078d5325c2220c609d28d06f30de4868488380b6353c69983f9015a013c00f850909f604d40ad8d41110634e2607c0bd005e016c6a7804f002e0084127829f20961bb46a3826b11d3164410e45c7816202942e3471780b24bd228ac2230e1a10bc118887f00b20f3c28a852d026a304a28ac0590e2e116428a471780de01cc5fb840f183d145602c8c17181e067c02785150e2d1c36118887f044601744748c231ac2115402e8059183a359c67286ad1a62067c21280c900b63534027870d188a3ef437d85d70b22343a386c05d00b230746b38ce5084a34c402d8d4d0046005c67d8d3f0e1a0ec460d8591109235141268f2e8e1b01746988059183a33940cf80c900b63534285804f07f213ec3868cd3081e357c27791c308ee1bdc83d8d0fa0123512386c05d1a62016460e8ce5033e1094064804f00de00bc82486ed0e8e1c340e092991aa133ee26b805d00b230746728d31033e1094064804f19f6028a683c7870a2133ee052805d002e01bc039807119a6357c69b817119ef103c0474ce580b601746a6829f054a35446ae836725193116058805d00de01cc669926b1abd308e118812f10fd1bce37986a0983301743368667096923a6118887f044649ec097854b00ba4b7c29d85510da6154c01180171a7e23a48174beb815a007c19a815a91d3016402e8c1d1a62067c02d8d4d009e0fe420284151abe334c039842b110634dc02c805d183a0314698805b1a9a02bc052804f06620ccc19182e11aba354418090fc910703144414231846221fc471c4cd24f522862a9927a846321fc02e80590462125c60c8d57079e3562118c05910fe088c02d804f114210bc4718d59192e367472b819f1d6e41ec0948e2d1bf200cc12680c500c61bdc3ca820d02420474004801104620f12471c2231142016443f83cf183204a462b852d099a236228ac7870a29228643f822300ba355c75281291bea14b402c805d19263b646fa488381de308a43fc22310bb142c8d147e58d3a1f9417c4853818e093c14f884b8fd63e5c37b800300c5211602e91e50aaf155c1e885cd879e3aca2abcea70a8b0f4c752453d80b20a0429e83cd19710a061e882808a7b016465f4281879e3b8a111c0af11d2359414082230a8a14f41e783d12542155c2e68eb31e4e158a2e6c3d125424b7c2a280590a761b4c4228141015e31122abc2230a7a0f441e788e91aca0a042a2855725523aca2abc8e91aca0a04111853d07a2155c422805d00b617349718e111cea36d474c80c503222094127829f0eb20bfc9638ecc8b9b23a46b28281044614f41e8855700b600842e68d971b223b441278d89066646fc672826d10b917364748d650502088c29e83d1108a238c02d80210b9a39346f88ed1018a064471290090dfa1d1c0de8333237e343c0b083251b9917364748d650502088c29e83d1108a238c02d8021018e17346f48ed103223864019825100c61bf43a381bd03820d647318333064646fc6e481611a0d21162a381271d751736111853d07a20a04474880907f21014425841504d621142e680731a4d212e11188091096214a434c605041e0bf491185869097088c127828111d201640a0884b10d1214e127885c908b0a7c12783d100420fe420285cd19ee349c76884291e5e33ea2e6c24f018e00bc4414557a5be15142ab853b0da5155e1e883cf1dc62fac369858f0b9a3aba29ec8e91aca0a04111854500ba14f42ab83d325b23a922abc05d25b23a9a29ecd6511d20a0411185570a8e016429e8140901302c405284648a7b088c6b288e90502155c2a3853d0a8a029402e8023002e21147038da917c603140c88d2d0a761b4c40483af239e04546928853258e3b1a429c05d1b520644062805b1cda0a94180875911422094429824d1d2201dc71c828f10fd202602e8da900b639b49638ec7054a1d6412688091c7114ee05880a50a7534b602e8da900b639b417f88251d2202bc0529050995f09347c8484d8d2e475a422c0a5016211941fc8d6511d20a0411185570a8e14f42a2802125be3b4420984150da6211443c884c90d30b3c43448ad859e22b2426c8e910962132612c879018e017402d8e151a0200cc1368883a0ee204a43cc2bf049e4aaa426c869059e0ccc441484b803e005c19c831f259e0462422c6d324b2017402d928d1c9237b46858e1f018a00bc80486f90e0a01ec0b083251b95155e2a2805d1dae3aa41e98ed3184a049c2ae4545815e017436c8557108a212c2a290d71d1d212e02e928d1d16) (ReplayFast.packedGroup 6 0x42c6ef848720f6381a1a1c05d19e602f46c080e900b6379405780a519d20cac700819d054a0c0487687590e5209343aa8ddf06860d5c13f82da8273088c02e80ed1b0203a402d8de503023efc37b820d21da380409c8b4f065633a25a7c223030203b402e813902ba3604074805b1bca3efc37b820d21da1bfc3b786f90e960a7c12780c70062029400b808d04d60b541ae879100b601746f28b8b171e2d3c1448dde969f09ac0f18213060b17f435e413980ba360407480fd00b637947df86f7041a43b470086f90e961c6c38280310216121c02d805d1bca093c06380a50046005c703907b075e0ecc6ef83f90b02078c03d821319e609ac20c808d06560cd40c240ed84460604018805d00b603145a7813916d62ec404e81910326366c6c68da51b260f4c22a8fbf049e369c6d486f70df21bf43568fa70e361d2c3a381c3195a121c085800f01da08cc18284d111ad32b602e805b1b1a008c00b907b076636142c081e3059e084a5d8c1810446017402d8bb11cce36947458cab81d232aa5d8c18104460314018805d00b611540de87450df61c740318879195a3efc6c68bb11cd932b602e8e911b262ec683d80e91707121c0854b6b983e32b422a818107a62dac09c8223018a00c407e80af014a008c00b8b8301d206445d88367037a1d1416d871d230633de0858487075d2ec61118181027232b45a78b6b17620f4c5c180e9253233da5d8c05d00b6008c00b8cbd176234047364b8380ba008c00b8b831b4e36a4680c6ad251e145267bc0c5006201740c88fe903763fcc1808745049a3b1c38e8e330216121c83d4cad82722d3c0c0822300ba016c7528e671b4a03a4946835706ce358c7f44b878a0e0eba5b5c139169e088c07e8059027606041118b6b099a31ea5b5c05d1b4a016c73380c5002e00840d890091c6a086613f8218836303a483a4139969e060411180c5014a017400b815d02ca057c09c8da51a3e37640c8808d050601746d2805b1cce3a2c654824f0eb20cac7624139844605940ae8181018a0174052805b009e005c1e98b8702722e0c6cd8d8d19c2369c6d4808f011a1064356840f04d614546d18d93195201cc2108fbf049e1bdc37f87eb0ede06c416a4139803e0574056822303022e1c0ad8165169e0174052805b002e04e465e8bb11ca6340473686ad190e023c28a840f1c923994039842119f60cac43c8e151cc20a847974139844603a4056815d003e06045c3815b07a6059402e81391a2634945b58d210d5a321c28a8d0b195741d47df4c878046005c27d844b892a0eba09cc0ad003e056c0c08059044603f40528017011e0234309844b027213ec96f8c128897112c052801719ed112e6548191018a0174655844b190d32ae0398e890656093c3ac8ec29953017414f82a506563a12643c191018a00c402787eb0dee018c67d8878970f057c0ae80c500ba029402d804f002e2e1c6748dc71b9e35e404781910832103c20d8dd7182601cc2108dcb1f7e0a7c7c64c7b88aa215260fc22301fa016409c417b814a005c0bd8c1e969f02c40528b4f08d11b8e4e080e9105e08a43714c359fde3efa611c0e90239306e151911890f321e402e92ab049a387a603c05902752d3e11180fd00b23fe2456c017211d105e05780a506f20b6a14ad0eb02b5060602e8059044602bc0528b4f192630d40748181195622b462c81911f8a27043a28c7b195a32a42a58c23017e032c6038c871836105c1bc82949847152c293805900ba30d40c88b4f037a308c0b28c1b180d32b6293805900ba30d40c880e91f8a27043a2872b0f0e2d3c05680a5003e005c06681bd184605740b2815f180e311c047808d02b643dc30984d70da6150465684250a2131ee02c805d186a088c64988ad18b206440748fc513821d1493d8ca9019a11540de815d02ca301c066805900ba30d40c880e91f8a3d4402d8c7b014a013c00b808d050611542258c8710920a7c8244c6b82ca31aa67dc0a5002e401a650c03518d702fc03d48ad80ba01640c081351955060605680a50046005c25b8181090e12e425e83af18d622b4650850103be0c7c46b4ca19d5e016402e8b4f19421b4c1bd8f3319cb15248d14ca180b2017461a80e900b631ec6728fc50e521d5467d8c47064632841528301069133ee02c805d186a005c052918d183e301a635c181090e008c00b805d00b20ebc1fc8eaf097a12e461a80e901fa02bc0ae850918d6301c01a8d0f19f6311c0c4819706763f14391870500f603046934d0f80b2017460380fd18b2062c05f8c2299f712dc02c805d169e05cc369885d00ba01646568549194f4a6c46b4c6b8046005c1d785091d5e016c02e805918f630d45a7916d082a022c6538ca900e610846098c87053e033c7cb8191032e31649308c468303016402e84b701fa02b400f8d0f19f6301c0c08c4702b605c409d418180b2017407e8d0f19f6301c25b8b4f014a005c0c0808f011a22b420c861300ba12cc19986d306f6152479948ad80b23fb20c0c05900ba30d407481971f8a1c8c38d8cfb180e12dc07e815d021600e463581810275221e28391548303029414c805900ba2d3c0578023002e06040bf86d306f63f846439155115a0ebc045888699f7016402e8c3501d234b46238197200a33ea696c03500b2017461a80e900b631ec056801f02b6)) (q (ReplayFast.packedGroup 6 0xd0c609455380de01c460581711895153602d80591902013c1bb8369191a328c14f80cf0602067409183191085112e1b085390fd21e3a1bec05b0d9a3abc24d92bb0cd219c418b437b86f64554757437b80b22d5467286d2844f03b41118059002e00841138c3301d20dec4228c9708464ae41be819f0a9a321422580350072301496b8c688897155c1fc855300b2089c1118c3301d20dec4228c9701da108c1be819f0a9a321422587230e0a307c95c805b18ee2d3405780a5009e1324757907b18d2078c370838b192a102c20790e1180a030c7ff807c8aaf01641138223186603a41bd8845192e03b4211837d033e1534642844b0e461c6c60f92b9169a008c00b83af0762121c24a858f0b2243846348039021605742688f328aa7112c391871b044e01641118c3301d201bc0008847180a0fe4456454d80b230cc02d8c770046005c14f80cf1f2e1324423853b87f20eba1becc1f044e01641bd8c9706fa2112225cc1f044e01641bd8c97108a088c61980e902720df664d854308aa23621bac19120de31aa114c0b1014a4182113c227018a031c05e80ed079e08a473d8d091a0237aa114c227018a02f407683d101620294114846508d2105467885531a2d08a602e80ed079e089c05e8d15018a34645eb8228852f0294011801707620244456858104d61c7c3a782128457008c00b8419089508a605780a5002e0b8c16f81d106fa0dd414b808f08321b4a113c0ed079e016c2a682271cae3adc804927d1c59089e11180310a9a018c113822924fa4a12114c53b25be02c405780a521ae119423482df08223d62113c0b1014a0174011801725c6089c75884050e19089e076854d0446016c72e8fbf1d0240247188da101d20174971803100c6013c03984290716089c39188a11bfe20bc0c886e304563ef2113cda100b6397405780a5009e1b841148227024609fc0c8819d05b637fc1b68ea28a9b03b41e78223006202c405780a500ba008437b86f90f261c142a692e31d6e307c2a9846307f2101420a8eb11a3610a41c583e100fa176413582688a9b1bdc10686f901da0f3c111805b183e0dec4228d9d1cae03a48768ea10a9a155c2a181391d69155e11180ed079e3674074884525be1c6c38280310046005c40483af0762121c24a858f0aae042a404c3f9081a102c2078d1500f6155e0ae8f330aab0dc492c454d844603b41e78d9d01d2016c72b88450df21c6c37b80310046005c75680730716472c716907b0b22121c24a83b10216057467d929508390dee5c78c1e86bf06440c0c0e91f8904e60cf8fc481db017409c8eab06f6017409c818100b6394c07680170042228475280c906be1bdc8048fe51c550d7e09c8181044601746cd80e901da0dec4508ea501920d7c2a18ea9033e10942ab85550a9a2f4c05280170e5a202473c836d169e1b4c19183350666373c046919d02c6344a404c05d00b6394c027824f053e4b522abc05d1b36016c729804f061e3a7c15283011086048a1afc13900ba03b46cd837b11423a9425b805b1ca64a7422a88d70aae0d7c19e8301061e22921afc05d1cf206bc74f836d115e0d7c7ed86a08aaf060402e813901da0dec4508ea508aa016c85d8e5286f7060402e813901da2e342ab413981da060411180fd0162029402e8023002e21b467b81391d1a0f4c7458e9119c201746808d0b017a016c72483f906f61be4804927d1c3d0dee05e805d1b26016c72480310e0a01ec93e816310f2387c6e58ca91f220cac1808e84827333dc96f80ed04460604018805d014a008c00b80c7101203a447481391a0232f4127829f1f7e1bdc37c8fa70e361d2c93e8c1103c63e4411a82ff0b2e22b420c841b17060ecc2c0821304d602340bf86d306f6403a5c1c8ad074a1742456c0a50046005c04783af02ba2e0a09cc05d0162029400b813916f622b423191cf0a9d23a640480e9018e03f405880ad014a017402d804f184a2dec6928cad1cda3b3c14f8fbf0dee1be4106870521da3b1c1b490cb11d23b6a656c023002e10147899165075d309640480c710da00c402e8c25197a093c7df86f70df20834382874b24fa30446568d1f07a63482656c1e30046005c656826d07f2084c2c083b0984b03f405880a50046005c6128ce188c645741d74c25984a49f443c4c25880a0fe4063803100c61bdc37c820d0e0a49f4612829f195a3cc46704cad80ba01ec0b1887f195a0cac6e04ce180ba013c6918d1d11d3067c8e14809818e00c402e805b002e00846c68da7049e0f4c6d280631b521be43828d0119c220241fc807d04d609b44748d849a034b7c05880a5002e3d6c20a91ce99ef04d40764cf384da01e2674c19f023532b602e8d851c6603a48764bb1859e0d825c7c8a1171b49ec5c5c54723452dae127829f20812d3e05780a50046005c17086130c220ec2456c05d0a762dea147c28f115921b61bb928c8e3b06749754343815a02942849046827310545bd40ed8302088c02e805b01da37d46f281391bda0d0c95882970e3a0a446ef824d014a005c047805d171a02c4609886d0a06118c439844d1c051c76958829700ba2e3420c8c12868701746c080e900b637940188023002e33cc05e83430e3a1c1c03c807b04d60fe44568ddf20121be438d8cf68e3b0d0c02e8cf3017a3604074805b1bca00c437d871d2012) (q (ReplayFast.packedGroup 6 0xeee22a822302ca09b44468c7a86871b4436586cf18250c9609a86d10d961b3c02d8031079e49ec6d88d8f24fa361c1268d83018a402437b86f90e0a0c946098d94864b3e9c02d8d8f03c60a7c11a83bb0462338c0bd8d7b00e203ac8e5423182ca33ca117c6f700c506c6383874d042505fe0d880a500b2013c00b817b01220234614840f02fe03ac61b8c2b0716063c7d041b180b201c41928c28824705c4047410b81fa457200ac1230446089c07680590046005c09a81b125be08c4085801500ea08bc36686c3188a125464383af259214245fd8c7a86471c0c1c591ca845f088c0768123044e06c4118810b002a01d422484c90046005c1d78eaf083900560768223044e048c0d882310216108c22492df026a016c02c80150b8e31f46008c8308aa01cc11586ad045e145463a422f80b2016c09a8c53032203a47e28f9713820a843a28c79037a057c1958c40802b048c26680ed0446089c09181b10462042c2118135096e03a402784c9099e00540c880cd08aa3f1442488d713824b447cb8745053e070437786a0802b008c00b83af07f2108c07480b1015e01640278c5b256a01cc1c5907b18a200e40f180150f3e1ea48e383c507c231942cb85d90c65042e09a80e900b601640278023002e0c8c037803511c632c463f8c5d08520e2c0c88165017e0d0c1fc83af090e042c9488719041a1b74117882e86eb466c29c4343806a03a41ba432391c64b7c09a805918ba30241158323191632e4356851486470164658842900e6016c2288c7e8463048c011801704624b7c113840b081a304c2078123068606c402d8059064601bc6048c0118061154606884909a241ec5ff824b10810c8e207840b07f2048c1a181b1044e04d4076822301fa02b402c801f0646317462a8bfd08464ad4067853d033e065c6308c3f09da2fac0c5815a8a7b00d402c805b18a60a7c02786ed04da49f46284323881e0fe409183430362088c07480ed00b6016429e8c091802300c21183228a9713b40ad453d8322088c074853c868710141a1453d82ca41bc65045378cc6197c25a44178a96105a228c0e9064706441914175832205d220bc5510da50d760b280bf21790d0e05880a50046005c38641b18362238c091429780de01cc68141b181da0f3c11180310246089c09a805b25be0d0c14b80c506ba105c73886ad0362018c28a927d254d105e06283cf25be32ac20b85370d5a06c480484508a6f03141e7803101d24a1c85b441799560f3c96f80a524fa0a6474a8291082d0d761e7835d0a6e49f4695453782ca031401880170042308c391870520ce01e21aec3cf006203a402d853d0a6e39c41ae8e3e8a7b03141e7805b1a0a305467c45378d5a03141e792df006203a429b90b70a2a4a9a29bc6ad079e4b7c01880e906ba06c47df84518a2a388a14bc3cf25be00c4074805b1bce383414b8cf524fa0d746f04297852e49f46f0429780b6379c018804f049a078c14b841b081e304c7048def00e60e2c8c88fbe86bb078c126806f017a402437b820d1f4e472c7e283bb013a08d21a1c22301da089c09183cf006204d4074805b009e008c00b83431bce383424a822b20f60ebc67a8de1081601bc05e900903c647f4704434381da0f3c091822301d21254115811d0046005c1d783f9018a00c402d87231ea21c1437e8c6b00c63414695824d20f633e2091c22301da03f402d812307a20f3c1a1835d0a7a39bc92d928d1d26031c7df824f053e1bdc7d3927d1c7a3e440f182ff1dca08d21aec22301fa01641ae813a86fb05940af8cee86bb2e2c1a1c85d01da0df4653812307a24b7c11183cf01d2089c07e805b00b24a7409d81af0a6e1fb43c8927b0a7a39bc22888b1068614547498fbf0dee0834876835c88a3016c73783771d26093c43b4343815a0294011801703be0d0c5c3437d816202942348223024603b41e783d101fa017429e84b30a1611443f3837c88a3017425980b1015a15321bec05b1cde41ec6134123844603f40918451016202b402e8023002e12cc1be83af0a9b4594292445181da048c1e684510a7a088c11380fd188a15342a986d50ac6016c02c8c7f016202bc011801722ba41ec1d98c6f0b963c9c3188c8b10ea32ea2a9c05901fa04ec0e9915d10b22324082889a8a9b048c11180fd097a457446644518446048c07e837b86f62e2c05880a508c60df6972929d118612e425e88d686f703f46034123844603f402c812302750c8e14f817581963e5a091c22701da088c02c8b8d196e108c371837d0646048c0ce81751945048e0748059009e046c091872300de01cc000871b181632cc20788ac8647016405780cf0aad05d602c8175188a088c07e819718960c8c1bd437d815a0bfc113822301d201645c68cb701da108c2a680af00b632041808355194505d60568059044603f411380e901da2e3465b842306fa328c2a680af02ea0bfc1aa4175844e03b45c6853d00b232dc11180e90846153422880fd06fa02b405281df0aa61b8c0d78b5500b632040278123032e115494e8c4b115e235c0ba8515112e21cc646824b1de91b8e02d8059190202bc14f85579e4e3232228c05916aa115c22880c3019e22f46058c8d0686106c609437d80b202b4052854d03be154c5aa805b1902013c19e82a5060206741be812308ae114406788bd191a) (ReplayFast.packedGroup 6 0x329e32d848c994717e42fb8af09943035c0474c9b890a05642784c9580ea0a6a3bcc7790ef61f0c35e865309192dee0828b7b0919323633e912099170e5421e83f299131adc2b385f720f9321e17492c498fb15bc63dc6930ce511ae299846b0d3531e68b086ea98eb20043f8925298df19dc33c8a5a9173005445c4c6d897617f45a24c6b88aa18ea632c2e905f5318633f86d50da51f5623f802a8caf071405c4647829a061a255c6930955191632b86450c8e178c3ea84e28caf20c45fe8f790cad316e784911a83f707ec0f6859495a312ec25e8ad097071a6c41087730f7a2e0a62ac0e108d1314e41086a098a31ff437588211ee235c434e4c458b9615bc61c4c41836e05b261fc5650bfa48125e9cbd3091530ee8b3848c98731a342df4c379ee20bf261ace7b1bd614b473f4c25820a3092619c02b05ea30be24086729857041449b4c27890203ea612c1b7184748848c28360983f0d847ed869c982b007410f4c118d1a3f3a605c2d90535302633f917c980f0ba47834c0588aa2b6a601cf7105f1300633b867b148d2ffe0d180b88dcb014c3724bfd8d6e45625fdc2d322e12fe6347867297d70aac1714bd79ee60bf25e9d20d05f922d600a88b4971f19e45a74b8d88aa190a5c5c0f102312d562fa8b54970f068c0ef4b4f8d6e17dc5a74b8389162dee32d82f896ab17f44a04b4f8ace45625a6c5fd165d2d167ea86a096871a245134b41897212ec51a4b3f8d6e298a52cc5fd0bea2962474c0c92115238e05f90f291bb03247a74231819608c246bc0c9206123360379266919301548e048c3818a06f239dc6070e7522f621291bc91630324886484d8992213241ec19f10791ba606486e88e3317f438c487f806e21fa457c68324ad22b60e9917e914b10c48e248a1855e46e244dc0ef20b9225e01a9104907700bc41d485589fa21521a1c04d068505ee0d5817a912306ac2a5488d806a31aa0fbc31f03ed17762fa85dc90f306b4806487789fa44e243ac1a7218d21ce06b9086905f014c4174813817a204a2d2c60922a102362d2808c90db1b54918485d863e479a275c1ab09d52126424885d0121217e1c783f290bb006c00e8269016e0fca42cc59b0aa1195e32b84e290ab05542794849815202ac134802907e5211e2238843856e02e23d8c7b118da093c71047b184960934644471f88a614c213cc89d0be61c7c13c860d0c1201cc03787b1080109e613c88e68f631ec43b48842908b1ae4469484380de224c3f388e090131334403c1dd0ab91f9e107827a8f531ea4447860911211ea6308860d11b909e62f9871f04f21ea488e87e68fdb07ac12047e79126184447047a98be61adc2f0c67d225909e635b867d00e61784039806f1dfa09e431b88190f5a0ffa38fc71f0c1e23023cccefd04f11c7e47085f30f321c7c3068613117e44742b388010fe21c6443747998be601bc107827b0ec71d8c7b887690cfa0bdc32a86bc8e3f17cc442860b112244742b388010fe2217c38cc20b0b09156678e85588e1b0ab412346e38fde1d6a36fc0250032087a36ec7990002003487c466787a60f447388f1b1cd918ce00683be8c5b17f42c1462b8ae218242ca46298c86469435045c7818e15422abcf9300c9154e22082b70bda18b22a8d10f0dbd153622381ad0a4914f62fa85ff0bfa2bba1bec37d23c636f228ac4ff0935114607180df0ab5106e56c861915b5103606d82e285030a0465c8807197d0a061408b7a82ff00bc0bf43bb83c60a94119437b81a243d21a1c27f064b164410ec1ed04390c8e23b84f0851719cc81582878af600aa115c5a924e1089e0f98f6884471644026821d0bae0a1c14586a7082e1b4c208846082ff02f483c417b887e4b6a076c6930b7d02b631480b70c55023633386610cda07d41568242809f3ff40a54023808e023200bc6030b05005611180ed002a005c01183d1079e36b493d8017002a03b4111802307a201641e78dad01fa217459f8db28047016407e8c3b079a0dec61c401780b2005411380ed099a005c01181351855008e05880a508d20f3c09a8d82802f133400a822701da088c02d817b00620f3c96f801707f2008c027927b1b1e36c467186ad0a2a31ac61a8d94809f4b7c36686c309f64b24208850507f2016c6c78db119c635ec205907b00de31ac0758dab0646361a011c017045602c4052846907f24b7c06283cf016202b402d804f1b1e106c2078c131b563654039842907160a7c7df86f70f261fac1ef819509ae14946d74017a5be03141e780310162029402d8023002e118c6c78db1075e0ec435684950b02164428a8d871b2a09340f190090df21c143a5823104264234671417b835e05ec2668015044603f405880a500b2008c00b817f17f20594192846318720ebc63d849503150c96111801500b205fc5fc8165035e05ec26680fd016202941148c7b08d230e2114c509031505fe02c801516822d145a184cd096e089c93d8c3904564adc22a86ad0a2a235c61886a1104218e43fe417b844e133409a8059002a03b411180b1014a0c94615817b1872118c11483f9080a2fe461b803502ca10a41c58c6b0e061cb43c983df09ae2fac61480eb031e051a0bdc059002a016c617822701da088c21192b708aa033493e8c2d0072078c1a18c31053e0eec5fc817b02fe30a419d815f10a9))))) (q (q (q (ReplayFast.packedGroup 6 0x45ac8ab84f4944b0ba47394a2183da39aa50fc2270b8927ee33e8fd693873dec583447b84d227ec4e18f7b14623574525847b147e28d45238a4f14c211bc1ee8ee088f727ec1348f7b1aba292c4e18a31149a300423d8a1f234e288250fc9c3149a300450f8a25234e286a512c46f1dc23ebc1ee87c323ee289250fc9c3234e287223dc9fb04d23dec6ae89c3146229346008fd508f6287a525ca311446294c5218ebb149527ee6ae826913f53b3e76784889dc3113424483fd1d9f1eb43e04ec98d6e37aa75dc6891d9137be167862893f73dec75d89fb1d9e39245908def15b93b3e6e48ece9db31ef47d74ecf89762b2c6f58a8d097634b24fdcf7b1d7626644fd4ec9a28a3eba4fdc9fb16553aee5838ce516223b3c5658deb1511339667286070bf227e2672cadf0bf6279a51ecf0909bd270e6728a3d13853a267bd8a489abb09a46ae430f86320c3a6aecf7b05da0cd41138d5d1c73314c6ca4e11830a062406980909abb0bb41958314861f089c1a5830e9a1311bc77c4c53803600a41d74c358d721adc5894c198c9a341258ecb411ec61652582c6811a112bfe25f8c5295971adc70849fb95aa2c5425e8d2c934b39b43bd82f70caa193c8904999933217e42fd89e893332ba43038a04916b195417b477f8aea15cc744436f866a2d043078595074207b474442f38d721adc57f42699d9209a419a85091c563dec1b7847d09ea0f9c1d482f306e245b40c3436f8c1e14247648269066a2d047158f7b07523fdc2ca83a10baa0bcc3498371030a03f43bf846d06de377c58e88b50cf630ea45ac999148d0dbe307833504d22d041d48ff7074216542ea86930efe11b476c860f066a09a45a083a91fee14247158ec907420bcc1b88187082a16541b785d48eff1a0471c8eba86df38ac1d482f306de0dc41b5834f0d260cd45a08f7b116a3a2473182271dc22c1c4cd89fd059a30d2134c60f075209a40fdc3a103f509a61958c19074205447bd85d50d263aec23682691462292424487c310521a84532426982aa30641d08ec90d26054475d826908da3dec6ae8ddf163a2664682877f1db6269425c8adc934b0ba433e89a5140e080c91c49998cfa26645828acb13f6115416691709abb30641d0869302a23aec7bd8d5d1daf3b5c5838ecf897e2b326aec46d1d9e1a8441087611bb2266c4fe82cd1ab93b9616682769dc31a4c29284a7088e172276dca93097229da76ccecf1daf12ec769c4bd15a93b3e8fc86a09d9b0ba43448302983305440a681550aea15cc7a48c191d113b2636d8e2a968319bc2ba8d9485e70cd419782f304d10d6e165835a946328c451a8a530972291a518cec9168212fc5184ec9946612f45214a83950612f45394ec593fa0b344cd41fb83f609a2761c02104c602e275dc6811cc60a2c7a4805b00ba02bc31785c884d309a47444eaf8d121a1c54e4ea988a611545174ea18cee1ff22efc56b0c32177a526c6b90d6e293274fc6891b1d3a5e229863a9833149460c4269815e09a2747c1a503092d1633b8b44947b181c51e4e8b9d0a0cba744c3351d0a00ac0a88d949d0b0bcc17a802a9cff01cc8cc4e75839e062c068813a9ce719f47a04b1d8d721adc58e4e6d9056449a735c2ab04d139964188f791df1398e34082f30aea19ca6ecc5f51bb1398607e8c029bbf17d46ef4e499c9217e42fd89f09c9328543038af89c83172c35a4dc98bea37226a2c1151a8938f610182f69c730bd43394e35816606b47ba4e338d121a72715c6810c1e3c3270fc67d1c2b20643b28eec9c231ae458f4e0f81fa06bc0c24e0181fa3f7a6f7c4b91a5937b61018cf29bd71a246464d2d8d7234b26f4cbc722e1379e3fe8de58f120d826f0c1b702db369c0b6463f859e18fa6efc601142937663008a169baf35c40c2428b80560bcc1454dcf84da0bf26e4c5ff0c0227ba6dec689153d36e6151876a9807300c3248655245136d678288210cb24b0a6d9c20f0c0246ac95f8daf8c9e4a8a6d6c33d0ddd36ae0db85329b53285c3028b309b4f19f439c873f1ee21af432a82f89b4b083c6704da38d2a15ec3394d9d841e082c4ac4d9b8d6e1baa6cacf61065d300e33b8c029b2311342984d8f8cee448260fc1b7183d363617688ae9b0f3224103896a9b0745946c0c38f1af7012c1d84d7181fa48826b4c203134d300e64686eb0c9e300a6b3c6930515338633e8ce09acb19f45858d1f13f9358e33f82ed0d2219ca6afc5fb0ff9357610182769aaf19f43fe46ef8dde1a72680c2bf1a01354630287fc8feb48b43fa494f841e082c4a74d4d9e86494a6a2c1d10315348e3bd8d229a7f01341d94d378bf620da698c4b91a5b11bc682481b85d2206c8a04d27840e3c12692cf711a47193c17b4d2182c6100268fc20f1911265610189949a3b082c4ad4d19835e44aa32ec2e90d161972689c5950752451a687c1fd0b2920e626788389a1711f49204d098d2e480a682c67b23d9321e643847a99c70cd40aa8ce29a071a5c2574d01835e0d8267dc6870d3933de1078cf385d20bda677ccb3164932ee2fb8cba99cb17ec2fc89bc99c713c433186d299c345a435e4cbd86620bb41a5832e95df2bbc302860313dd2bbe506860715dd32ee2fd85f913d532de77e827a996712ec656c105170532ae022808e9953082c4da455f886a157a5c1d2511705) (ReplayFast.packedGroup 6 0x34c47248a02844f298433c8acb155a2acc3bf8abc83731da40fd85091d120fe46988acb15722c647bd83351662284452e8b0b059e19f44e187fd0fae1e240dc84df028a089c6f78a9a837319f43fe878913861f0c23782cf11c2237c287850d0a6a186c1b081b90a561c3c2458705111a1e6229ac7fd0f120b3c29a852d06c1089e34782ed063a089a3b4c67903f63a246988acb1d761da450b89c70ace20643f9871912b51da633c8e8915961af43b48d87041e3bb231fc6790c7d361e33c8d8714c539267248a509dc31ff43c48bb09d7719e44ee8abd1a3e28b2744c5f51b51392633c8d1f163d343e1058d0e9c7334dc8d44d3182aa13f4698868f08fa13d464584cf096134c627e81550cfe0cd4347847d222a4a741f38e391a623a1271cd1d31b29384610189a89c030c743594dd78d6e353269bc7690fed34c6089808903111e6616787989a1f33cc91191a894031ae435b8a009977083c95191a8902f205c3214c89901e190a603c6b90d6e2c5a2cec56b0d161864116859c9803141c0aa920a96830f741fe4b1d8a520ff2577c45322e1298665d8aee93f719e4644463f9e864bc21ffc4af0962110c292436f889e0ff2134c2bb24c907ee13481fb1d1109a60fd8a5507fe05540fd826913f638ac36b929d06de172c353863e93f70ffc19a815509fa21dc71a89fb1a1e3b824fdc85d04d1270e35b8d3692f3115431449578de21e3246cc2cf059a25e21fac43f07e92346166863c8fc7114c358c2cd0c5118fe16e80ad14c6271c51b8a2d14be12e416786191d350ffe0fd8a5503f63dec52481fb07fe294229ac2cf23fd0ffe1ff84b91bb234b21ffca3703f70ffc42e81fa88f71fa440a41fb84d23dec19a895703f613f40aa88771c6a4a741b7847b18d619ac46c86c113861ac409a86ae88f7055419a826909fa21dc94e836f05da1a446ca8b1d00361b044e18e11024e1ac20fdcacb12ae14d433e8f7b180211ec0fd8ef51b921af43bd863f151a280c6798203134118fe5658dc90cfa18fc3bfc3dd1f6d18fe5718d31158d11ee6008acb12ae14d433e8f7b08f637243fe8831101a1f8c3bf8ebb0c7e19f46e488370fae1af43bd87fd0f120cd423788d115ee284c55d8a9d1a120b3c0a28b4114c1234633e88310fc627ec17488d093f720c43f18f0711a33924540477f9ef60cd44fd81450efd18fe5738b1b14062acc22986190c7d1dfe5658dc90ffa20343bf8a031c022aca3bfcacb1b9220dc3eb87fd101a375c71c8d091c0227ca23dcc010a6a11ec7bd85f5159619f43bf8acf14062acc22a82cf22e11dfe33e87fd101a1dfc2378d2d097229e46038ad88eff2ac470089fc88f730044ab82690bea0ea4565867d1ef611ec58088d10efe3c2223dcdd71a5a1a4423d4f098d22358c236847b1a09300660085349c1f122c70792329deb15bc30783a9143f3fdc2ca41fb84d207ec2b78d630d1a3dec8ab86c10d5e127c50f41fb8c1e0ea40fd4c018cfa3002774c4530c8530066ec8acb18013b86635867109ea3b4e21f885e9d772b8c5808b0d1c930f742ee4e39955a34245594c6ba2f20cba4abc26912ae172c29a85f50d6e19f43fe880d1c7227946358a129c731adc33e87fd101a38045528abb18d718646354e01859e3bcc31e84550835375e4fe86b70ffa20345868ab10c323016167863c92af0b7429a867d12ae37242308c01180a2af450b82cf178d343e19a81551ef627ea4abc26905ba14d433e8f7b1c561a9c3548b0f1a1e300430089d913c6255c25c82d31cf9343e55e8a1715b60b3c25c8bca844f089c1894c018ffa203450b8c051de62af251ac135225114d6134885d0a69202e3f0880a8a6b19f429a8999156e2bb45948a090d6e1ff44068a3494c30ba4679836105f207f40d780fd0b2a1b340c24a359de6113c56a49fb85da38e246ccb41146914d629a867d04d22ca435b85f50ffa203455b88d914120dbc16785cb0c7a1864593436f87520dba29ac26910ba055461a81450cfa3dec29a8999106e1f5c5948b0715da342458a453582aa30d433e8269165217d43fe86bd101a1da41d4860f156e236450482cf0efe14d430c8b271dda172c68745358c0218f223dc4b7063a1ad2134c3ff14ca14d47bd833508f6055413483ff180213f443b850b167e37245248dd7167e292425d923293870cd471a8187249202ac42490588a6b29541ffc26908f621dc28589c31656357433e8dc9066a055427e88370f5e2bf42298535035e061c23e807509ea0f6c1ff49c388f6270c43b850b04d229844fd4ce588a63d9a530c33502aa32f433e8dc909fa3dec53084bb19ca1adc9198dd7835e44fc0c24ce589760cd40aa8cbd09fa36f454f82e91c0248a2530c67d15c62c3c35b86eb1ee2114c29a8a89035e375a4fdc47b02aa09a46e489c3197a2ca435b8a950d1227ea4e1c67d138633945304def85d20d847078e7299cb09a423d88771aba1a0419a84fd0db61b4c0aa8e350a1639246728afd08a614d40d7924901520d547ba4d5d8d6e2ce2672c33502aa0bb46ca847d0d2e398a530c9c31655291e21f83f2938711ec19a815509fa09a44e18a4709762e0c07e8a539c22293e023818894971adc3fe4a47938626645768ed315aa2adc504844f1bdd270e33e8f7b19ca270c58786b710321bc45718acd13fa2ac42268ef2946b)) (q (ReplayFast.packedGroup 6 0x36d4325850c9b6b36d434e4221809a0882830c6d520c10c0e1818307033a3f1287cc43f07e130263058c08a1ef0fbc27750f5809a3d824c4c40922e9261e4c386191311171e14f85c6965f17d42ff899095f32cbc3018af89eeb0cd419786651e1a182c3098f74a1e7099412c81b883f312a425381f8a02f014480b50e183ea091286fc5af1e3143460cf8180a027037402c81ad2025432e15980b8a18f10a41c583be918714ac0ca88c2a18717b480c432389f20c8a85ec0c700cd42ee10591809f6f17fc7db50b782aa19c4197508f89fa055419a8a34a11b141c899508b8bda0fca843c10524413f1e7e3806488d706bc25d846aa0fb469434e507b98ee166c6495079a3e21a6a118c0350461235e21188d6a0c31a3c8304aad89fa2ab243fc0c110fd22b636a88ac912f02fc44b4fbf89ee3efa0a9c4fd02a53f863088fe098df19f463750778d221b5418e904a9f6b0aa47da5075832643f2839c0d721bd41be02992f28eaf1d5c37e8063000a08d26f2c8d7079e3d4408e8011000643e26e7c071259509ce6e782718d7609c41398de49b9f1ff437587891ee2373c1b04d518cf23542833c67923d1419616c82d70171418626586aea0bb0b4c788504b89aa1aca823c04b075d41060708fca8a2b134428a5031856246d2403c4d1100d40962fa85ff15f1302e0418c0aa01f12c47a084aea01b3b2477a50079d0a00ac0868151184d401606880909fff04cc0c5456189fa15827fec69709613fe626692e89fdb16e43394fe98672076487d4da988de12322b0cda909ea15840d580b8950f1a542e24a6f94de2a1a7f0c575042a16527efc02b02a23a2a7edc697204936b66d683149fab06946354fcf8a2e3efc0b9855c9f7f145c89b4f9192c212fc4b34f8d8a2e15727b9c6070bf62aa2617c693185d3db6362818a9b0f06b4197415382a6361a7b4c47d24a9287e2b88595009a287a7b1c2cb04ad3d861c7802a95070e6c1f84a6f950612fc5374f5b993239f41278e5886270c4c8a982b904853d3e0b8817702853d0622183ca94ef13f4242815314ee291e52384f494ef13f46d484f107e6054c7a4414f829e13c2537ca6f14e612ec53b4f338c0e264a797c44d08053c9e01988b09e131a5476486729bdf06447cb4c699bde31a49418e129e0f080c129449d893a128c79f4ef58d2e30ba50fc571143d3b261778ec89db7011c8394ebb8642050a6f7cebb1bdd3b26178802a88c710e4231486b802a21aa429c05510a53b0e22685389d7709441258c769d3f32747408e65849e3972724c69709020bc433941118a0e11e401581110935383e76b8e0e9c73340c259847f07950c4e34b83129c6b022c9154a879db62a1a707cadd162212e45954def9c8e4a0c64246dd80ae1b726d7c50318c1195e07980f50ce5073e0e786569b5313f42774da58106061a6c3c48509e135962ff91709a9b17fc5204d318bfe4862693c2d31021347e22092689a3b0d348614cbb8c1a140c7ac4c6d8cf2353240dcc6d1d12206c50b4c6d83723a2431f8acb1036298c1078f44969f1a4c2e04aad82aa13d20bfc26d02fd285605480a706a91da635b8b0e8c7f145c43b445f8a061b5426581d30ac5117619a814d1c6900861a8835300410c3e0d78de680430cd40dc81551b2a3dbc01080b907c6146442a42e788be117405c41fb8a0e126a0dcc2e703f62c940fd82e716623dec0dc82e703f618fc187867714ba28444d28203135d18fe2fd8a10861f12ec58542e785ce2ca43b4863f14120b9e187867105ce141c50a84b722650b9e17381b9142a12ec5874a15861e0b9c0dc8a1505da285c1078c87153d285653182e79ef61da40dc830f05da0b9c25d89fd0bee1adc6d28a8885cf1da40dc830f05da0b9c5568a1513a92ab62fb8cba8ed3271c18782ed144e06e4344876912d528562fb8ec88eff12ec52445798d6e3992286cdaf0b090a1e2bc8286861f0c3c594877f061e143231fc5f70d6e18fa286c5f70d6e19e450486eb0fe2143246fc155065d1dfe1878a548ed3159c2fb8d26861f3dec187461b8dd61fc47b8853585ee19642c2430f837207ec29a87690efe237c1878acb0c36285c54f8da514c5186e56584bb0cee159c30d8d1f1d3e289a30dca0308de186a46fc535066a285230dc677138e186c4ea477f8bee36a23b4c1fb161e35945244535837219dc29a8acb18da19dc4fe8b0f1a3e292229ac1b90cee07ec29a84bb0efe285c6d4876914c51dfe0dc853509760cd40aa84fd0cee1adc2fb86eb169e1efc1ed84f510aa11b42858e0e8a6b2ac44fe8b0f0a6a2924107877e837306e40fd88df166528560aa8d95066a0554014832f069e13f443b847d0a4213d47618f6d07e5237e0dc8a1903722ce40dc88df1aba299431fc20f0c7d270e3b0878891bf18142fb8a14903719e46eb47998e16116a3bfce391dd903b633780ec8ed3083c4d2461b8d12206a29ac6050bee27e20dcc535037207ec592453590ba1da2287c089045106e642e81b8844f083c11344dfa4461c62245c4c722a9089e68e89c6837307ec6988acb0372089c55c8a6115e6297433e87fd101a28442298ef2844f07ec0dc8d31044e122c33c8a611596137c4f9877f142d137e33c8a6115960b3c26f8aef15f5137e33c8acb14c220643f984df0a1b083c97844df8cf22b2c3bf8a408917) (q (ReplayFast.packedGroup 6 0xf3c1e68bf70266336290ec19d1985485e21883c29f5710fc7d5520ba21a480e1858ccea3ff0cac66251fd8496093c6648bf70c6e41ac66b51f999b247de09b8ccea3eb033c153824f10b30f3c42c485f880a217a8f8c4ed1ebd1d663ac8cc2a3db09446644d358c6e337a2d0c5a70b4130c66188d34a3d3080c52e51e7894a127c33941f5894e12a40fa51e5941212ec4fe414f89fa053a8f1c70713820d7a8e9c6810e25473e0c88120a39702f48fa51c98086046284ec0470d021a0c84e51c78096046284ec38f2139406e023901aa38b3e5c8378011077d47060e6855a92bf257c4a7897a89cb1a3c26386ae84f7181c13d440b881613942f351bf803600a41d94ca7820a329c73945798bf215e263dc47518f546f62298538988f0414739437d86fa311a8dcc2cf0cee379a787c6131e1d46ae12085c0a3531c1c8d3cfbb218d468e3b98cf2a33b13dc27a519b82c206f28ccc4970765344e3078d12a1bb45cc86e841ca3231adc2fc87fc9a1f17dc687518d81aa023a8c2c6b70bea363a8bfc2eb01fe0be28bec677102145e62fe863ca2d32d5c8b48bf09a6f181413e8d370b0945d67f78812a1930f3c8648be2a2d30f3c5f1516786d221e28b0d02d0b8107a60f181e905ed08de0f1824d046d457e340867f0bae2f728acc943041623e28a8c689243945365249147897a28da18bd1e1062d451625d8a54a15f013485783b2a2830314032513f8d02197c3418663008241c425851398d0219fc2eb512b82aa32f2890c20b0b0f17f42c387f70ef622d47a350db83b21572864c04d203542e60f190b1853e08d2792cf25218d427620783b4a11b1054889507d8e0a01ea820c19d030140c62b292049baf17dc6eb501b8d021a0c838500d8c06490a5a7c5d7169d3c1e7e98f068ee31f843b85005857249927d5c39b09d20fda7ccd15f22813b4600d909c9c37012c8aa450d841614326eec61121b5373635c86ea9b9718442ca4dc7889e190a6e1d00d005537062239030991332242c34db787d221526cbc447087e43fa6c3c1ab1b0d364e23e8a8298e7364c94b8c729b27364c127824d1c51364e70d82511c9d362636686cf030d1db61c382510ed9361623a8ffc9aff1a0c27c86d29af3059401a80bf00f2181c4464d7389ee140c0ad403b807640126a1c4752299313e025915c9887111c80d4c31989e30c4621401384da004c00387530e96084c2fe8569240934ee07880f509e1339e15b9040989f0594621485988622162626c0bd00cd191635b8644989719ec3fe4c498c5e42e43184c4799b234ec0b08d42988733c40af8ce69863058c6db4969935a25a41078958985b080c1038a5a925341f432141b1806e09b40d8887e870f00cc6bc43738066019218fc24f0ead07e61238243061a07d20e1c1c3227d075e36c9258838707e418f83570a4e075c05f81c30e861c1439781af0db213fc8ae84970ac6157421c849322421a0c367841321920e1c1c1834b069a24a461690571862467419583729863365c61883d11b2530b63978493092e1a0c1958373233a362461683d11b0924a602585932161249e8ae8497092642320fcc4ff0db206bc8ae84970aba1a0c087838d00ba012c0fc802a863f02fc1ab852703ae070c3a286fb22661f248ae84972242121c4938581063e1a642eb8c42863f075c0d7915d092e448418f4927817e0d5c29381d703861d1437d91330f9245748908926863f050408a831f1251249e24b8115124e1b6427f85270d06121c621858f24b1310e2608cbe985303bc0a44c1b887e13b493445e7887e49a22c5c3d11ae50d960f985ab0485075e0eb915c852b135c0ad41d783ae44840ae8161052a44ac0d786d906ae13fc34184970926157421c81ad06ca0cc492c834d06960e1c1b980f11f310dce2098439009602fc293837300a606440e087450e821bec2f38c29071a3d5478d83b124ca163c2c586090c5e17022f3c4130872310c62385e90bce306a623c85f0c5e306e6248c1b189d1db63b682d49853012c0178c29189a0f442c78c4b076200a47684c29805e018c6e58c47049e3eac6e3437398520e3495e8d7e86cb0d9486441d7a242075c8ae8497035e05020ebc1af0db213fc1b981d69afb0a847cd43738db206bc34184ff225610e41b9928a9897312c6e68d791b8531366ee83d11899311e6238dc11b9600bc6bcc25100c530a66148d7d07a235e21b9c37321931b4c20990c8a25b1d1c0e04295a2ba125c0b080bf2242149c2438295225a30a46be9133228a1bf2896c1af0db244fc367912d06560e0a896d15d092e44ac89f841309fe1b640d7855d0872432214ac1af22ba125c0ae912106ae149c243912d01e213fc36c855d112206ac14a512d8322058405f9139225945163e584c0a27f1b6427f868324b144e60e087450f9213021e0c38b08520f02899c02f00c944b605f8c4b1afa00bc0c88fc79f8e070242fc43510bd44ae0d786d9225313fc90b51278032449a110c58d0441449e01383b0a077064481d811aa24306bc36c84ff09a23e1c2b1511d82c200dc03d51158daa158a855c0cd2155443e2b785cb0b2944360f982b30481441600680131e99430615890211e451b9e1e690c08a6310cc2138530860f014c02a830686070c1c18180530dcd43f61f491149b6b0cc427884f5087e0e3c68e8e8a8a1b) (ReplayFast.packedGroup 6 0x67c039883f1f85001600c800519ae130c78b8bf6898740dc666928f004e0f2c2cb8fed25523d4418f84c2a06f001466b801f00c240da002c0270796165c7f6883f254e336c2508cd903562fdc95592a907a633343948f5125423e3c37e8ccb00ca001411d52aba54e336c2508cd91fda4aa43948f511f1e0f4c37e90df2556332a953c83f004e0f2c2cb848119863fb40738b5d033e10947e180710e4e331466580f70b69437e86f8cdca543009403092a7055a4a82955c24f24ae001411952a99986039c08f52a78556330c7f680e7004e007c0308b5d017202ec06f8cc703223f0c0388cc501ee03e479e8cdca5434a5466f85bb048543968728cce8b7b007c03080bb107e02e421d8cd68b6b16d42de8672a53700941214feda5360a74012824125363fb466f82a91f5149261e7924917ed3fb614e801f2536009c00c802516ba3a1424082430b6716cc7f6529b99960a94668832b004e007c613c0191d0a309a928c2a719be018421d9250a52b109c2188cd7250b20b4669527b833a014c41f86f70f2a002400887eb054a0a846658ccd250a2fdc8f085970b762074669408d833a476c93d883f16ba01941e783d319a6337466c808d23cd476e0ce8053107e000400380030066046c664872b1382476c3cf8597103a334c2dd8cdf24b7109c1548fbca43b48746685257849e42f2876c45b07f23c847e5c4d70a2122f61588fca8f9b092c8358cc88aaf41bc1df41ab871a3d040d584c399960eee2d78cdc8357110c66184a71e82165c5ae8f8719ae06ac41f8cdd0b523cf466f82a71b9e49f4662832919a106ae7c38cd7084e337c0c6c22b19b90186030929b17ed01860c683bb19ae20fc2618cd300c2332c05a83d319b2337478c84a10b2e16a466d8cdf198643a4153927d1b9e33440d48cc4831b0eec66b818d084a336c2618cd324ae018466583bb19ae06342128cdb035a33446618301034e331c0d59193107e14bc92d903a831b0eec66b818d0f9a33440d481ad1986464c66d855719b23f1439587871179155e2ab92a08f9b1f348768cc2a4b7029c059835706b20b8c66650ed80c2332c1dd8cd7107e2296152927c8aaf0eec66b883f00c2332c45280710002002466281a9198633442ab90ec914b33742618cd3016a229466f91dd8b523c62452c3bb19ae20fc0308ccb00aa06341538fbd0df601940018f97198520fe06480cd24b51f362cb84c319a602d478c44c399860eec66b87cd198e108c0668de517ee130c8fc47cd8776335c21180610f9a332a261c3bb19ae108c0308ccb0986331c3e6d22d034606945fb8cc519a2032441f44c38776335c1e6842300c2332c02a818d16be033429791dd0e5627043cf87bb0f9a0efc452845b098600342ff8fbd053e45f28eec0611996473c8ee9294a54347dc5fb43bb87764a82874c42f254e334a1ddc3bb19a206940d48cc71986464c87492a39ea20472874ccdd077633440d68cdb0352069466380c521d2334c9538cc500e201846658055031a1bf48048cc925464122953c4330856337c9538cd4a547018466580b3053e4a8a874c3bb19a206a46628071034a331c06281ad19b6330c8c9806119960634059842f0272214c7a88ccd0dfa40248748cc887770eec66152a7872a08aa3efc60124110eee0308ccb06020634090806119960c04152818d01661ca43aa8f8f0776093c66687df21ad0eee0308ccb0602063405992eb0776031c66492a3999a43a613f90e8a53b1014232529586023342947c0cb018e496e663922d17ed47760c681a9252a330a7dac0c7070d018694d928f00c13ea69018cd08e2316bc1214061998601840c680b317ee1c4406291dd19b204847a886fd00d2018c1e8803319ba334c9378cc88e23331c0d28cd1034e336c0d18cc5016607cc120925b05fe337c7d4843305521ca43888755018e3ed28eed1dd19be07cc92d5295a3263f128eecbf7253a4774019929519914776030928f018a0634951806300124772951c05100c20634062928f203e3eb466282a903523342030c0612537029c877520b8862337a030d1e1198633742d58cdf0b5e334c2188bf700c22fdc05380b3048207ac6648251199a0b8c5fb8ccf04a233341bb83672536331a030ccd319be165c0c682ff02421cac3cf83c3078a018400680111f860aa4905525b8166496c12152a19f0e2fda94fc72b0f3e0f0a94ec4310866334c2508cda9f6b3ed4666529ba51e33745fb80c519a24a7466f929b19a616bc8f0529d8b56478294dc18d055210c483786e5253300341e292978b2e478294accdd03d6463a947c2ff22193d3613f82de8e2303bc038818d01661c42117cf4d0fd6001411752878192405a905d20b19a14a16828910ca5070a841548ccd19be038c21d902ca0a3036c1569051199d49f60ce805306021c9c7de8fc31f92003c11d47278012002c393527b9f26400a77ac19f19850ae615c8b5d004a03dc93d86731dea1a4c124527b804a0ae42d99203049149c690192679de2496e2d58cdca4af128466c5255801e08d202cc05901b602e2929c19305421faa928c29f206e33328c5d02b23153e567ca81c086cb0a7414f82a319960d9466f5249879a47e2921c6371999490606c91a117ee48a4128803300cd48e61b38ccea46718dc66b523186ee333a033c0c900cd48b60988ccea453)))) (q (q (ReplayFast.packedGroup 6 0x654663922d17ee431c3cf870100d10a3e66e81f30e2108e622190de811b333c17f830b0612330c0468cd083f30e3466e86370456337a04dccc3033a1d6200ac09b01ba2fdc0fc8ccd19ba10ec66782b91996093c14f928f0796165c00a8cd90d5a175c2c88cc903c608d47d386f7070d005666e85a919a6165c04d80dd17ee07e4666843b002a0ae4665824f053e331c947861708922d6c5af828f00d2171c37b86ff21d23e9c3b782bd19b608e41ab835905fe21e466843cb813610ec82d42b9815216ac318409b887601841e581f9199a0a7c66e82b9199e0054663928f0876026c66c86ad08d2175429f85970b52336c66990e9032a1e7204dccdd03f2333415c8f8717ee0054663928f08760a3c03486fd0e8e026a15ec7df05a9026e947843b00c211a4435852701720af4668819301350ae621d80610572332c12787cd17ed005621d8061245a03845fb8015049e0f2e66582b985761f3a00ad28f00290a4e070843b20150a3e1e891dd19a500569168bf700c2339c02e801519a601a481f90c719aa17b442f4249871a08aa0fcc43b16ba038c158846503ea333c07190d706f2184c16f41f588ca140423440af832a470a04dc3590381016607188bc803f331c5fb801f00b23334872805d19a610a466a809b0142016c6658ccf015e029420f8b5d060232bc66482df051e0a4c6098f1f080e119a00fc061003e0ac482140598136027c002805b00ba332c6698825181e093c214801505fe334466a806910f21bf41ab80590e8e464c66281c10a4e092200fccc717ee333400f809b013e107c0fc8ccb057233441ac926705fe07d4293853f2076070431880030e8a16ec2d586fb19a6162c8a041f585fe331c5fb801f013e107c030852503ea135c8c98cc5009e400a0facb5d03e90ae66638bf703f2332c00f8b5d05720f2c0fac17b19aa10a466985bb03ea090a1e5d1930492331215cc41f00c214fc17390910b7616e4669842919aa364c25841f9803e026c04f80a1104a303c66782ff19a221e41ab836b03f2464c66282490a4e070484887470b2e0c7a124c09f0a9a135c027811c83f3107c03080b9000a2d74194805919aa10a466981f90a9a129c25484e7073219cc92c85e524d907e67f4909109d60e6202cc17b1fd2224200fc2bb057a332c6078cd0800b018400f8027198600146698c27198a016420f8431085e10a42118cdf19b6335466b84ed07e23c540bd8cc705ce0aec15882bd199633346688f87181e2fda02ccc27198a330c7f680e7003e01840fc8cdb0572016466f83f7088e02e41248cd72342413c66381751999092612485b3198d09260028cd30492332c914801f00b2337c0fc8cdb1b8233342de922d17ee171c2cb8cc31fda014c15c83cb07ee426c0ce909119a116f602c8cdf0492332c0fc8cdb003e16cc663922d1b822fdc1278ccc8b670ae402c8cdf07ee07e466d83cb19863fb40738dee80b307e466d82b90796309c662800519a6330c7f680e7003e01842d98ccd209e335c2de8cc7032237945fb8059087e33540398f968b7b0ae40fc8cdb0b663334661824919960f2c7f6800519a6166c84045b3800a334c1248ccb0b3607e466d82b90796330c7f6801f23fa1e740c88cc7245a442c5fb91f519ad0ae61248ccb000a334c6618fed05720adc66f859b24fa40da15cd28f05563332124c2b303f2336c6138cc501f203dc6618fed01ce00945ae83cb0b7a337c2d983f704920bfc7e1819d057233422dec5bd000a334c66180e7004a1c9c5fb83cf2536165c1e1879b1ea2090417f925d1f511c9e012824120a2490a2dec1f919b60f2c661801f19ae442c663819103f2336c6138cc519863fb40738f9700e633542768f128797007c03080bb107e02e421c8cd683f307e461391fe83f30f2c66580250b7a07e49478ccd055a20f42cb824283f307e40028cd301ce330c2de8ce90e561e7c1e58ccb033e309c66280f71fda00947e1800d078a0acc2cb9153049107e60028cd301ce330c2de8ce90e561e7c1e58ccb033e3fb40fc92991f8507e66138cc501f22d749478ccd055a07e42cb883c8b7b0f2c66582ff000a142c6138cc501f2009444182448797330c2de8301079633422dec781199a001466985bd19be166c1558cc3033e3fb4073883d0e4e3f0a1e5c781199a0aac03082ff0796333a872d0e519a1420693e8cd1199e0d9c7f145bd8f023334661819f1fda039c15885bd1f2e0fde6138cc5004e0fda3c0d08117ee48b43c08cc6a207166c8fe879c8f03309c6628cc301ce0cac668830119d21e048815081a51e330c0cf800519a6309c6628fed004e093c3ce859b19be42041fbc07319aa11042f6815907ed42066618fed033e039c7cb479d8f3a44141e24c27803e05140138c26a06f0ad46684f17a03a335241ec00519a6330c073801f00c202ec41f80b919ae10e421a8cdb107a33520d5c35710f100160028cc31e2e332c1808cd103561d5e0cb91fe8357330c0028f171996333c1808cd105fe018415a81ab199a0f2e1b383548357330c0d58bf70796165c7f680e7251e093c84087569e2f0eec1e541ab804e00640d58f2901563d5424091f7095d130e8868cca8797009c1e58cc31fda039c20f8443087a10dc66d8cd519ae067c039883f1f2d00166618fed01ce001420f8443087a10dc66d8cd519ae) (ReplayFast.packedGroup 6 0x7c6698cc317ee063466581f90dee08347d391730b2e495408e400b99860d94216842b001507e6663818d1996330c1b28bf70236016c0728ccd000a007c66980bb00c6000c78d859725460c7a0c6c09f000a007c66983bb1de1002608d8ccd000a0d945fb800923d9046e002801f19a6016c05580a900c24a5466f8cdd0b523c8a04fc005003e334c17f809f1996046c213842119be33541ca818c8237330c02d836517ee335c8d080e3198e2094666409f85fe027c661805b01760d945fb8009199202c466b80e3199a49e41c340b1803e334c212823919b5007e661805b06ca108c218842f19ae4684005ccdf003e336a004c1eb00b602a41218cdd24de16ac9058cd2800b00140048ccb001602369018cc300b602ec054836517ee091c7c48cc904a2333466e80e301be16bc66b8cc71bca334a005c00b1986065c662832b0009002e002800919960234661805b01760d945fb80511f5a000c0198fc319920bfc1174009800a330c046875700123334661836510a62fda004c009000a002c046c07123fd002e661805b01be331c0c880bb06ca2fdc028884a80130d945fb824f049a02c2002ccc300b602ec1b28bf719a20014666800919960c046578cdd06863322002c00506ca2fdc0058251049e046c66481eb1995002e02d80bb06ca2fdc0288cc319a206740058fbd1f9227040468ccb060207e4007925c811b00141b28bf7011a00cc664822f83d6016c052c0a9048102366618cd1033a0d945fb805100b602ec7d6800b800a3344661805b01520004005808d199207b408d80a50dee3e9c0fc87ed199507e618082328237016c054836517ee093c1208cca814b016c05d836500c62fda046c005198633441b28bf704a20024665830110cd00268868005998633440ce805b017602941b28bf7000a0bfc0fc8ccb045e01cc0048cd503e643d4664808d19ae038c08d8ccc811b00140f9807319aa016c05290f51992002417f8cc306ca11240468ccd01ca0a1437b820d24b90a1602d80ab0509046e08d8f93070d08be17f822f00b602ec1b28bf700a2335c8d080e3198e41d4666422f998606741b28bf700a2016c05d87eb0dee02ac052800516ba11240468ccd01ca333c184830d045e3324142d24121be334a117c1eb231502361b2808d17ed07e617f8cc319a2067402d80bb06ca2fdc9758caf049e02c66648cdd0686333202ec27f05b9016e02d8cd7050a334c0fc80b080b70a14669843700c2017402d91972439016e1598cd500e6016c142903d19a5016e14780b100b6332c14f836517ee093c9478051045d0ace1428cd3086e4a72147c061050a334c02e841f0162016c665829f251e0d945fb824f0136465c6684285850a027c147428599860a3c1b28bf70162016c665824f053e0a1466b82b3251e15441e88cd90322331c09a8cce857310d494e42b38b36005600a8cde851f02c402d8ccb053e4a3c1478cdf0862440a147c285002a335a142c3b90162016c665829f06ca2fdc127928f00c247d415c83cf0846337c2a88597056e02e4661828f10820a12147c19d19a2067c8488cda850b014484d405b8566016c030828519ae3ec466a8347051e334a1a3c28519ae016c0309044851f0a1466b805b00c20a3c66d843921950a3e1428cd70162005466f8ef505460e2c2148073251e0d945fb80511f7a3eec1e282a3251e0d945fb805122321bdc2cb91d1070e3322142ccdd0162477c2d58d3481633334058828519960ab4147428586ca2fdc142824d07ed0a161428cd7107e3334058805d068e018481983f1083e110c21e84451992336c66a8cdf00e649cc1538f8f24c6330a1f8c3cb19990a166668061016210dc81c40b181620a145f5846503ea104c23342858162334c1a3806119ae0a1466a902d19960fc4661836517ee101c37482a50b65101e0c8819d080d0a161428cd687e301849469032850b02c4030902d1996334c14290c319bd0a161b28bf7054e162c12683f08163334c05b828505c6409c20f834706ca2fdc2088ccb2462331c06280b119ae13ac66f84470882153466d8cd51f7601cc46485b3a4723342275c36517ee0a9c2c5824d09d502c61b28bf72462331c062841f016e02c40288061002a410c21a925119be336c66a819500e63ee22c5c36517ee20fc42c454d86ca2fdc00a84411e2e335a208c54d19ae44340028061082211846b98cbc8a9b0d945fb84e7811a4432142c0b705be0a1405b82e308cf2d741bc8cce80cf0f3c0334407880e33421a3c3470e4a337c94b8ccb0b36334c2cb8f19016e0b8a1a3d2971996165c1a390cd05be337c05b859b1e32334a1a3d29719960b5c2338cd704d6165c66e836517ee17442c0834719a60f3c27384eb84fe3322273c24d03c600cc03382130e9e1bfa1a3ccdd0b2e174494b8ccb08ce335c030917309ce110c1a3844519bd0d1e66d8cd5084201cc41f835706ca2fdc0288617054e169491c8cd103421c543aa8347045a18644d944e780ba02e2233c061002a337c2cd9284880f0db466343f7999a0fc666483cb85563d321b2ccdd0796337c1b2824919a50d968788ccd06ca330c7c38cd7245a331c41f91f9057b108c0c883cd057a00348e243cba1e233347c39232857b0f340c885568573334c665829f00ae20fc20f863719be11042238cd519b601cc1c592491f4a)) (q (ReplayFast.packedGroup 6 0x3f7e01e8f289fa713348e04cf599ea058c0b08d4099eb00140af8cf49f9f109c219842d1db9155e1d983af0c1e4bba006d1c5001a155a675c06f00e633aa541c4e9087e2a0a7e4d29f1f893e262968f889f871a5c25892e90ce2370a385c42107f6116c385807c9b873f6c6e14f5780e23d5a7dcc6731f531214241802a99b319b466c4fa592b20b3c4be421f807e087a791d0d7016e3c8a677c57119de1c9a20cc41922253e66220908a9f2701c48114f898842033405790828b8f0f3c2e34f378d06431269acd351e6d02960528f289f07269c1048b24844f089c4b58209840e08227bbc47d095d3db67428c6a9e9b13dc28c84f29e9700c406280628e2701343894f2381c611a24fac58b13e93c764079035218d3c5e7e982569e2b19ac33785c08047008c20e4f0b9e162bc43038a0e9e17181430189f09e0b17fc4184b1d9e160f7458e4ef581823e5a778d20d24253b9626384ae9baf19e46eb4ec98bfa2c2a3b5c2a30a621daa74ec5fd0dd5314633b8c508f8719dc3e14e978d123242602c23317ee0e346024e6d81b23eca71acec9005615fc4574e01836e4ab26f7ce2f1cfa092c72c4de58baa18aa6d1c5f51689364e2fa8c4a9b0b3e1c0a04d73926a12f4495401d804e007408c4d359e824ba2677c62721fd33a6026859120e1339e026821e99c73d948e34cdf817a42ca66ec4751e39336e07e823299b303ec1434cd78992459266ac0bf00f9334e347847d0a2e132c2574ca7994e041432a877905f1329e33e87c3906e1f0c65344ad88fa12b2668c5f515bd333e63d8a5c999b17dc57d44ad895a13ba665c5f5128d33262fa8a62998f17d45984cc58bfe17f45794cc3846632de45c8c04895b11f42564ca18cd612c263dcb0b19de250a602c10f022e00aa435c18f10d520fe3008c048ab313fc2ac46358c6a20fa15ec0cd057931360c89002988b1a0c63d4c27817e447251ec0251479302e19c8c0a942b140c50a481b8b02206a407c42925991e7636c879c84431b6440741f183e2088260bc0bd2265304e0178c4c97ef13246c24989886a26225afc44121850e1e0be8386877705bc1dd4b5d81ae4232111c1ed04452d6e19a8fde934b19f44d24a778cee39b23f1c6070fc51de633d8778947b006453b4a158d8a3f3a3f3c6050fcd0bbe1778da2924713f467147178e2e0602421c5f1088a210a464c3311d1522f606991128247034c091488380923e0a435c0bf2335217e207916d1ef60dea0e5c1cb06fd2166023838f081e0ec2429c1a9232d0ade15b85ed2245212e35088210fde208c33b8466908312ec7cc444b836e112a36bc4c70dad20fe78781b88fdb134c70042bb8d1a311494092ef05761fb21c0c339070120f62ff8e96904b140c7bb480f8a06436a2acc4d10ab1201e25e8fae8fbf184c89a47d58c021baa3e7c681255d156623a85588f9b1334259479d89fe201a3c0c6011dc91d66082848e85d70eb41d980471e71015659b86191671004e12581e300aa09b401b806f0ea6004c382874b0dc2415c43f821105d617fc07f8e728eaf1a4c258456195620414491414f8ac20fb405c8523029d1d3e03b8efd04f91c9e2f882b70c611c9602591988e2b11dc262851721d60e3c25641f78d1e07da388c67b22851b5e23a915500960ec41c684b08b17162c4f246398dae481a31ac60b1e19186e1a582ed22a517962298d648bbf06dc40b45bd84163d1a2dcc20b0b0516ce169895a8b1712e44fe45838cfa186a29ac605041e1fbc3b985348acb0c742a8c4cf23dd15362118de489d706440de44e7804a00a46298d1307650e0618c838089bf061c021818489870124022818888cf1bac3288582882303d43ea44078a3a156c21b84b287ef180c2fc8b3087e303c40ad43e5808632821ddc0f10346056a1c3c0d3011f010c04743678a36053a1b2c60b25a50d1e33e8f1086871944782431f86760612188c9a10416137c17b430d88fe0f1c25843098bfa1432159c4ff0ac50a3e3248b44850b10fc8d942438c6a18e474e42418d220c4211cc5fd0aca18ec4078582846713248aa422f8c0e01dc65b421984ea07e682f82f683e717d42ef418d8c3218ea08ec7751bd9046e12883d881cb082c4d340b1873e099c01540a18d7219ec51e409f8c2638d204dc42503421faa046c339070502263618f6c80b7033486a401f866a007a016c0d5050646c200fc0891fbd00561f2800b8c1643fa004c40f23b1001600282ff003e130a002c3650012001402d800b199a0394151801480170234668801f1996002c661836517ee016c05d81f30656331480f802d00660864664408d80b6038c66b801f1996002c661836517ee0014050809d01760aa48ed8cdf00c61bdc93d8f4a803f007c667406186421ab409d401f80b6001414f8ccd054a33441b38a1519860d945fb805b0176007c66490090dee0834002809d182d007e00282a519a20a7c00f8ccc801700141b28bf70016332c14f82a5049a33346688cc9199e007e1b3805c801700141b28bf700c2002c66882a1250633342738cd680170014050808c8013001402d80df199a0a8466882a319be0a7c9388cca800b016c05d836517ee001404f80090016468421284270162336c66f8ccb0136333c8b38cd08013046c666836517ee093c0048cca801700141b2811b00b603940058cd5198e) (q (ReplayFast.packedGroup 6 0xa1645c828489cf22e4273441191721042143c8b9050d2d6e45c8d66803f22e400f4ac991723ec253bc8b92315016645c805891bf22e478448c9917244ea45bc8b91865228645c906490ab22e46da484b91723702420c8b916b51fee45c9006839f22e40e747f591723d823e0c8b91a39044645c811085cf22e4173473b91723a12353c8b91d150a2e45c828a8cd322e468945559172492a274c8b9206511ee45c91b488f322e48cb446b917222821b8c8b9222d072645c81c886d722e479d40b9917202e2015c8b900550cc645c8478861f1ffc3fd42fb8dd63dc4679922103fa03f48139183057e0c3a175c09524350b8604a8b44835b34143268d8e802f2104325864d0fea005a0ccc4531591056625d8b44829712dc69640b18d0e486204ac2eb01620e9445c86b9159e1adc56d81ad05d611dc058857107560cc44958683117622dc56382fb04c2279404a807716d205641f683ef09da3a144648b610ce62a940cc8f5504ce09945af82cf16da00ac5bb8b6501ce10c415482e1029602ec7d14159917211dc27c83ab09ea099c0ac83a300550cc645c833502aa30041f78e8a85f70bac35c8acf09f202c435b8adb0756326c133892281631ae456782eb08ee1adc56d82fb21fa056445c83a701610bee35c8acf05d62b1c17d8ad508c2114c1b58c010662131c6c1436b958e1adc2358ada86632b5c56e86b9159e0bac35d8c011b0612dc42542fb8d722b3c28b86b9159e0bac27c847709de13446c142eb91721adc56d86b9159e0bec175826707520e847d4802b02b243f2175c6b715b60bec1758ad5035a2b1c230845306d60dc4198846b84c224ac4f28077247a2dca198c6b715b615c430486b9159e0cd419888df09d245ac33585cb0d4d0dc62858ad50c922b747078f6686d70bac2308ad5158e114c17d86b9159e2fbc1b5847b0a562e4442e887710662a944c682d3178d0dae56686b9159e194c3248add1c1e21dc495836b20f10bee5668ad7075a1adc56d81ad0d722b3c1f4833104c2279449586550d76194451b8105041e489417d4331866a42dc55642eb8d722b3c28b88b90d6e2b6c35c8acf05d61a042b88331229e19a4338826707523ee2198c6b715b60bac30486b9159e13dc34081d7154a326c5668ac706621b5442a91351256471c4f28a37020a0b3c03b8b79000a0aac7fa43318d722b3c23e8add0d722b3c56686550c92452c495836b14ed0bae45c86b9159e13dc35b8adb15ae0cc41f4860b229e13cc241815704ca0b9c17543318d6e2b6c35c8acf0ca22b1c1b886d50aaa2154198833312562a944f28a37059e01dc1078d3686e32b1c324865115ba3c0c00b436b820a28da0d6c8b90d6e2b6c35c8acf06d619fc0d6847708d60dc42b884c722ca012c1d18e8517f111ae19590fc86e31ae456781ad09f211dc1b88ad506d61adc56d8ac708a6131c6c19165180213d407e892b028a1cec5b341ad88d606b41b886b715b61ae456787c10ae22e0c27d83e920c60d925c4c44720b12e0e35b8adb0f8215c4235837115aa0dac33f86b9159e2b1c230845308fa1a3c42e8d63200a1a9c43c8c108f831adc56d86b9159e0eb427d83e906561e12235c6b9159e11ac1b886b9159e1adc56d905b08c22b541b583ad08f612dc23e868f095d11ee35b8adb159a2b1c22986b9159e194c35d8bed08f613f449584890f821eb4201807716cf09844f246a7931a2b6433f8d6321c229e41168bb288f71adc56d85710c122b1c22986b9159e11ec8b5915709dd11ee33f86b715b61ae456786a710aa44d492c892b13ca2a940db847a8aab1ae456786d50d6e2b6c27b867f18c22ec430483ac86d71ae456786550c922b741b584b70aaa383c8b280fd14ef1f9451b45558aaa1ae428b8ace8aab0dac35c8acf06e2383c235c32b06450dc635c8acf06563efa1b5cadd067a1adc56d86b9159e1aec7308ad5146e0dc4285846b159a1a0c27c8b831256339456b860914ee2a942aa925906d62e246018165074a098491e8b6694ef1aec7be879114ed339656e86bb10952e0e35c8acf15aa142c2358acd08ee1adc56d864902aa43f46728ac688d71ae45678649170603f4082892b08d64a4a1b8ce6115aa1adc56d86b9159e0dc45668477229e2b1c230845309922fb21b8ca371cc22b7435b8adb0d722b3c5c180fd020a24ac42a929306e21b6a831c44706564162730cadd0d722b3c35d8a3720c62b3423b8e610a29418e35c8acf170603f4082892b03a64a4a82fc3352511416e27d83e9065613ca491c8b91f5243dc015485590aa17a44915051866a456a827c673208b22e48314bb189f641fa4abcbb112ae20fa5dbc22d176d11ee29c847b1de5410e30686d2a07b22e48a5825d1f5140ee185910c97d7037c5f550398d36469480450378c92194c83c47218db20ce439050358bf248525a4c24b169140b634489289bfb0cd46fe50278676022c309829aa0470cec3088dae812f025c03248418c06210280fc195037906362fa818ca01709446404da583aa369270ec2671f51293e0258a4e987f19e461f4973865a19ca134c6870d1225ca076c66f0cd619c42e2826901d930ee70e86ad1c491de63bc82f90caa196c61d47ed8d221fb2405c59d101618f2804c5ff2469400e3408e6318653fb634186570926220a0f5c57503d616527f4c3fb1025) (ReplayFast.packedGroup 6 0x24846598aaf074a2aa47b980771e5e2a8a233c6890d3a20843b9801720b2298c17487e501fa119c31f89ab1282421c8ae8b0893570ba434487e501fa1a7441087731b66240c84387efa2ba27e231fc6890d3a20843b9881b1355119e82c801714c60ba434487e501fa1a74410877308ce06e431f8941210e344c584463f9b6628144818cb31a2627e2233d059002e29840dc863e82871a7441088230fde119a00bc143002e41643448a6305d22b7c1d287e51fa2251a56fd05914c60ba400b81430d121a743f288210ee62ba456f810520a12b7e4a086890d3a20843b98adf14c52ba63448a6305d21f9407e8d1295bf40f447b4143a0b2005c0a186890d3a20843b98a6315be17fc344869d10421dcc591414382861a2434e88210ee641648314143980e416400b86890d3a20843b98a63028617fc56f414397fe416400b8333099230d4496814315d130d62ff8c0682871a240a1869d1042184482c8a6322a207f43b9922101fa005c34c8c1f057e0a6c1bd88bd1d75301e00b86890d3a20843b98c0716452b7e496908715bd301e5ff868902861a7482c801710521fa434c8fc324361ae404a8c3515ca24dc0db84bf1d852ffe00b90590a7a18fe344869d10421dcc531922101fa18fc591cfa3243518fe344869d10421fbc4118cd72436119c60341438286005c82c89210d12298c17487e501fa04148ae8aae8287416455a8699002e2484554868914c61a741748cb30fca209c4148aaf01fa1e843f484c9154612fc761844d07b206bc190805f0285005e82c86891f3a1a74410882b0ee61e4400b8bff14c514ce2fe8b22802f416457d85ff002e486c31f8aca802f416434c8f7b002e14cc5748adf23f6312c57245338bfe14cc00b86992436312c61a45339ef61a2484184bb0d121a7441087bd0359005e7bd90590d121a74410877320be14cc56f801715d114ce82c86890d3a20843f788230a662c8c30184668a67416464686890d3a20843b9905f1ef63ea400bc4bb0d121a7441487e90a6647ec00b4c8d9ef61a2464684bb21071da490c4c8da0b21a2434e88210ee6417c53186890d3a20a43f48c8d159614cc5944f9da0b22af238fc4530bfe20f48de871f0c8614c415181951f3942060fe9150a0ff322c2554fc38c220ccc7e14c4b8c221a0462549b9908226e401550798d32175283ac06d21e20a6a832c25d196d10061ee84009abf1adc6af4a4788ee291c1915063a2ba417e6b88a62a0b7375c54d50598d6e28362fa921a935726ac6f68a0c9f533ea458450519612265c81ec20b19e540de33b8a4b8bea292a6d1cbeb204d312e36d905e92cb312c4b24bf98d6e368a58bc6b7243526e60a88bf916c1253e4a7895f040e26e2589c077206d27be5028ec313dd005e5898b17002e2b9281bc44f080515ce2b78572a06719f48c840178976005a6d2c3371b4933762628cdc868719241a146e7819a1b9a2a6c0c50a9919a61d08668904b1b6441242b38db20aca803c4fd20a13f4e28f8fd2947b009c51e4ceb80e233aa139c67d04e50c6e35b920084830c6c12044678cf2119a7d6c0511f591b5e34786d68577172c15d414f88fa053a1a1c6bb0685139e00d84e6a00b032c929405b832a016a3b6c0c70ed9197633e865c8dcf108c3734a1f8c12287a54bc5fd0bea2a5a801c44f1de53fd65a2903705e53fb60e481849fbb19cc8158493208d3f0e36d8d7e8a6713f49499051035e021c299850b20790b9603a840285230a441724f378be63cdc29e4fb98db23f727d8c3dd1f6d3c56338866b24ca3c527d4c60315bd3e8e35b8f670ed22cfc843894682af055c7d184f30ce2361a7d1c15709e903b633280ec89bb11bc26e4ad18d6e2b443b44b27961a12ec5934f6d922617e448c4f6b952a12ec5444049809200aa7b3c6b7153d2b0e28b855882d705140b545fb8bf6277c2fc89e28bf717ec3038ac29ec3184c79b4b6d8ade1a4c23a8c4f07462db279dc4c91b6906b679681ac9e6725dc643896a9e5b194c2444f0986761f3a668c5ff19a134d62408d3493db18042ff89ec9e07140c36c8f6a9d1f18447ac4d0ba1d6322c6854af58bea17fc57a4e8b8d6e2cd2724c3311c913a1635b89b29cc33ccc4ad436386c6428a11fc23f0c5d392665b85149c6b1a042b88e489a6b1a5c80745738ae634d270ec0ab016a077a68cc0fd1a3237f270dc4f70da5351619c8d44856713440ee82b29b87011c0c54dc19c3600aa1a8c35106a602e26dac5051b6a126c1cf8cb69b6b0e9c1984d83a1de04ea6b3cc4f0761346668c92929a17145c685474f8c0e1d3a6b1c601237134de2ff8dcc96b71adc5984ac188fe2d6a0ccc1991581347615f89289a2714141194d058a2e3dda680c5010ac533961f785f099b30cec64dc08b0a12061a619cad7146e17f4286898c811b1b640ec808c980b301456e4c118db248ba602c09515ae29e42fe921a8c4f189431380b8980719e490244e3872e3cf20b4c16909c503ee07d83a7005530060548f2c97ff33cc91081fd01fa460c680902697f306a4747409381aa024a45cc8b91c392fbe45c8fec908f22e44234bb391722ffa5d8c8b91f852e4645c8fb8970722e47d44b77917233625b9c8b91b852db645c900296d322e46024b65917238d2441c8b911052d8645c8f6c908722e4421414f9172053a429c8b910a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18a431d82a30eda175448f91491889247e11a82b301c60374268891f12d51db67218d2f197e09b43b64ce5846a1a0430481d6986328dc2278a409627258c4a58961162623b25edc4bd0ed228be90d8a8893bf486c53d49db947612fc51749358f7a1eac33b87fd0ca6025424489fd126a2c4c57148ff93ce17fc30088ff0eb226f248ec5ff0c02379c4ef48d9a2ea337a11ac01704c208d23f1c6d1053508d600b862b0ae23bdc46c823507420ea41b285a70ae21a0439d8267172108d688688d905ba1a64190823518a63d943f18fa318d201043fa90eb1c1d1f8e00b862b1dee08d47b28ce318a648f488688d905ba1a6419086090ae21a045ed8c691bde01040998b830fea33942d38973233a30c43f189db123a2d125edc6a110421ef47308f7c846b005c46c83a3046a12dc8b28267196d08d6886869906420b7411a84c91bdd08d646c84f9074608d47cd84b7095908d634c8e61131a0c8411a846115522f645a24235846a0eac1d1902e846b1a6477b8017221a0eac91e82dd0642165c33b8e2f17b6396473e8d1703c63f4400982349d771a4c45b48d9802e3bdc46c83a9074215c4340869304ce22da46ccef7002e18ac16e910d0d320c8475788d918d243bc05380ab24d2169475d85251f853f461d1862b0d021cec13383310b413f0e2d38041239a12d275dc0170c563bdc886869906420b7475788d918d243bc05592690b4a169c0208ebb096e473425848d98cee263416e899312b623e446c844f24893aee34c8017221a48f416e83210d42209c41186f11f5231a487780a70156076c7e1926919c63d942d2815b0c2e30c475d89309f87005c1d183ab04ce39227d4c6771cc237344d04fa5840645427d1c98d1f3b12f44cd4f9b931a12fc4d34f7d835a266a7b9d0ef01b204f27b6d219186b30d44a9c4bd0129236635c8bbd11b2254a797c9e70c0217fc25e89de80470fa41b2872718e210ec0114f2d89122b32795cf2d0ff93bde00b8eeba0f218aa401c803107a3b1e1ed8ca49d7717fc80482e09d5f16a479085a4994b185c2d24ca38bfe4172566cab113fa2b8c8018acc93b724c4303890693871b6470d4717833e1c5a148c2911f490d6e77b84ae86030c04652429185a6276a13bc27713860d6a022c0450521279e30085ff13cd2be66518af8861f0f7418749db859a276a5bbc66f16ed177630085fd12a90c3e2ee830f0b39177e16985de9d4f19b42f8491fa21a291a48ec2d317791f8e48e891f0fc623f24f8c6010bfe27c274dc2e71e712d362fa8b4c992b0afc64a464587ba1912033c03300cd33968228ce5005539a622387269c331ae45904e078dd606b461a4de7897e27a26e9c679206136ae8b990890be1153e76d854f21f5359e30085fd141d34860b28de69a272c0c2ae4c8d9c3a3152491c517124532060aa84fd09060fbc27a403b80763ffa638c0a9015618c2625c60113f930d635c8b00983f329476583cf1d8d12b628b84ac980f486c54d45cd9dd61732578c5ff0bfa2bc25ffc19f1ba52fe630c8b2c93d718042ff85fd13d52c9e757869c807b00f47954397872e12c2591c38d1acd2a8e5518a6c963b0f1c0764b098d260a1c2e44b03887211922d1c5a323cd2ba61c68f5495bf38341e78e06908715c4304884295a715dc560cc2f158200aa557c02707652aa622a844f131d1736562845315a508d69398235053e3a6a180cc3d0602320a2a2c5450b992a8e2298a7294c3298463b4a8b809a0ec2538d287202e02f468a45cd9d4e173464c4a619ca60f3c72b4a47948e4a94638824f1c49291e726900b1c31288602583b2940b02fc7cd49ef990239a41e78e6e84ff09fc51041c398c6070c60645458a8a325c1e68c928a8b0f442a249ab8d2e1334682499989fa1f3a4a0c1c909bd11de23b8a47071e13d244fd189050e237a3f7c687164d18fe2ff8a7e8343180490c4017802e2a7c00b86b70bea06845a285fb951212f453c42d18a2e43ac23e907e8343005c0d086b722ba03f42fa8c51144d042e0858c5083430b440d083a50bf506860d082d197f2005c7b541a1802e3dec0d0863f05a21e0e53d84bf14d90b4625b91650d6e19dc2fc883724320b443d7864d0f06245c54583dd1a4215e23c1c6b70cee17e441b87af097e2c74538463f8d6e03f42fa82d198a2288c25f8a1a8343005c7bd86b7168a1a842fc8f6d105220ac5338a7b1146227c3f48791036e36ac7be83610a7210944b781a105420b448248783069117ee00b905a88cf3dac5a24017a0b2298c8a8801704061a2417487e50bf6119c47b8105132d119e82c8a6305d21a243f280fd22ba119a00bd05914c60ba434480170fca03f42fd8467120604143f745fba0b2298c00b84670d120ba43f280fd03a64a4c5658dd92435119e82c801708ce298c344869d10421eac3b98cf3037218fc41487e9128217ec6f6860704de26641d288f7210e307c58149999332307c49645fb940a240c65981b713f20e942fd84bf13dd250682c801714c61a2434e82e90fca03f441087730372486c4a08ded1356298482c801714c61a2434e88210ee60ba43f280fd243625046f688f694c3421c4cb49ab8d12416434e88210ee6298c00b82e90fca03f40dc921b128237b435c899f20b2298c17486890fca03f466b4941940a240c5008cb319ae27e231fc9d9156a) (ReplayFast.packedGroup 6 0x32c54286b714de2d120acc5f50c7d032e06582e5038606cc5118b3f02b106ce0828cb318a21adc54840cb85ca070c11a89191226245c2fa84bb08a61a84065862910420cdc30882bf0f5606ca172c1c3012619dc344869d10460b9466887690dd50b96344869d10421dcc33381c3210e1ac433386890d3a20843b990871046070c33b82e51b3623da172c6670d121a744108773210e08d417286d910460ba40e186810cee38f458b8903066e184470d8dcd126d0b9634481c301260b94668908285cb1a2434e88210ee6199c0e1908705ca1ac62fa85ff12590b9633386890d3a20843b990871262199c344869d10421dcc84382e9103e1df418388290fd2209c3788823038608d41ab86771b3624f442b82e48ccf070c2fdca630bea1a2459f9218880704148f9908685cb12ec38f41ada28a06b20e1c093038609842fd82e18d42100c41041c384c2024c88686890d3a208441387a103860b843b9866723ca3cbc6f682e48ccf024c201c7bd11fe24d2170c6991462261c17084610cce1db435841c384c208d436c86890126070c25b8f2f03ba3db427b8f8c85cb48647ce809483871a2434e88210f7a024c47f86890d3a24d441041b5889e14c208dc6771c0d032e6e486770d422084065811b1586274c81989cc823726dc6af8a62819725346af89748127024c30881c3046a032c08d8783066e19dc2ff8a95097e114c04a881922e21eb40da411b8196070c08d8aed097e2b1a08dc0930bfe1a2434e88210f56184411a83370a62113c04a92188197024c88681c308c2032c35088270f42046c1728a7b14da1db42fa826114fd0b9608d8093046a44340e1840301961dac172476d88aa0f643148251049e385a3b5cac70d4220843b98cf3104e1e8430884610d0211541ea83d90772017c128824d1cae27bc4ef8e4a85cb046c0e18aec82371a8441087ab0126184411a83370386046c17285ff05c21a8441386f110421eac22681b3057e190a172ca73089e0b9208dc5ff0806046c04a8dea8237100c35088210bfe209c3d0877301961a24679844f023624a2201c23501260cdc0e18403143a288c50d869f097e113441087ab0c220b962ff82e48807070c11a8093066e1a2434e88210f56100c4ed861115fe17fc29844039482024c2018689046a17fc17086110d3a20843d58337089a14c668e81b288071a2434e81c3012608d419b8a3b10421eac308896d15fe0b9631481b5857e06ce172829a8197024c3b5876d04d6070c11a8357080612fc55486a10196209c414896f10ce23bc43286f10fd217fc7618d91107a190c0d981b5086636e2201c095130217fc3ce40cb8d121a7441386f101261dac3b68611038608d406582bf05b2100c2988b8d130114c6344869d104e1bc477444038d121a7441487e910421dcc23084870d0248842ff898111e211548bf8539183a444c69489df1a29032e344869d10521fa441386f110421dcc3b581c308c2024c3b68611046a0cdc14d807500da2184201898111e221bc22a86430c7648840818deb0a72032c29882a316a606cc7d644038d121a7441087ab05c22aa420148618bea17fc13089908edb070c4b8898f0d121a74410903304c2268a3b5c1c3012609ac11a83571f22259c430886312c223b44ae89630d421a2441487e91d8606cc0da86a110521fa422685ff0c521dac81c4093838626744dd82bf0cee024c25f80950eda29b45518d648edb12fc04a891d2435024e0e184610eda26744dd8093057e26944de89cf14f6245c5398203089e01dc67c49bd896e1a2434e88210ee637b44de89ca934b276c4b68a2315fe40b24cec1c3133a1db44ff89e1139e273423085ff134a26fa4f0c1c3148e1db44ce84c913c1291e344869b10421dcc4ce922101fa17cc4dd86991b92132481485710c5645941d585d524d23f442f849ff933a1db43008ac293d31a249138dec933b070c4ce876c93bf12541bc49bb8eda070c2648a47137627844ef89cb93d212fc04a921b139527a64e786891922486c07e86b922ca27fa4efc1c308c20b341018b991c46277c25f921b1545277e5cc89df243629ca4efcb99089e277a4f0c461158626fe4df82e108aa2fb45a249bf939e27844f48deb089e2fb24ddc4610cee26744ed8aff1bd20b344dd84bf137d2bfe2278ea91465291e0e1891d0eda1a646e4862b0baa0eac88684c9148e37bc794812b015645949348fd10b49269625b86a1104e1bc417084550c8612dc5a289a517b2094409b8b529587080c4d249bd8bfe18044f4499d8d42261c41387a108c20b845a286b10c923aa4494811b17411ac64df8a3b089e1ac24c3c5ff0c0226f24b6c5ff14751db626481c31cc211843b6879d0d72192432a80950fca2aa407e8bed22ca12fc4ce479d968a486c4b884bf12d91db6730896712c22bfc333c7ab162513467178c9904a239f20e1c2350f3a0acc21c846501c6035c6ee81c284d3184414d41c396da13446e4823505661e7421c846501520374071876d22ba03f406b80bb0892077434c85d5048e31cc0e182690d3a24a441088270ee61eac3788b130c76324417e82a3130e32bc33344d1846a457426886d90d3218ac24985d51586247e75787568edb08d4159879d0872119406e84d122ba045c08788c901fa035c22484ff06ae1a643508821104e1dcc3788ce51b92)) (q (ReplayFast.packedGroup 6 0x50c3258649240900f60ee84cd1b0a00f47dc86d1182114c608284b598a2192432a87e488ef009c69a4317849e0c5a07dc39f01f5119e2818fec87ef19ec80643f58d0616d218bc4230b8d076e25e8cac83870b343a7410b8216070c18b803b03b60fd44d741db8076062c28683f71999062e5798b5b164a0fdc0ed410b8216070c0c583f59bae26ca0c5c3170612042e0e1831700762bcc5ad83f70216070c01d8af307ee2c2c0c58ad6878f14344c941db83b62d120e1c26103850d0e3018d56862f070c1308a63007608266eb8a5c838700ec0e1820913d636cc286895a85e70d0c17942098076070c4b58209068627ac179c6771e860d0c2c2864b2431070e0e1803b14ba26bc50882030d320c642eb8e3083b712fc56b41c383b600ec0e14235a4464afa0edc235041200ec17983431aa220840ed42f384120d0c4f5921b13a908d601d8a5d15363e9450841db8d3a36cc5a141c392b626bc6d9896a83672e8c5da824d16ad032e36c8808807700ec0e180cb0ade3632065c1c30ade032c308803b0d2a06cc34082ed06662c148718fdd20ea011c130829b17d611b47f586a110421ef42448cd10ed22d12065c1c3019615bc6c6803a831712f417940cb8386032c01d82350d2a1a0417683350372140c0c540cb8386314c315803b0d2a15bc0d98699078e076c707831701950f1e34082ed1fb9032e3508821104e1ef437880cb1e590c5e4f389871cc21a8441087730f7a122432d8e3d05c317fc4f9423583860b840d9803b1b9215bc3408235096e0c5c6858ed6862f372433b8c352432193c6b987fd101a2b346239146846b08d41768f6885c3070c6718c530c5600ec34c81db1c1e0b820edc6090d2a1a042668d051d5e1f345d88d970a3e179c0208cef0172076c09d41c383863dec34c83170366070c77586db03720cec4cc8ed70d4220843de8acb168a2bd43438cd11f5e46142ff8ae4862f070c7bd83168723030c38543678226370a18bc1c3066a00ec17686970a061a040c5d02b21c6411c02381d30315070e0e1884d00750bce33b822110421a6c3248c1884431ef479541c38386088434c8de515a21fbc314921884431a6401d81c3096e379468586290441070e77581c319a2332457a8cad0d0e17fc8c2892c851f158451642359fea2d1435c86b7149a30ac179422195964864343894514be1f0c58641c3851e363c35b8b3f0ed232b44a341b58ae636320d9c14f007506b62838d448333184411a40938cae471a01ec1dd0126133401e8140829f0c6430d411b958200ac33883c7096904461a582ed062d024e0ee84cd027900ee0498f7b022200ec0ac811b1ece119a08dc0930076005c34085031d1e00ec6e4811100763d9c5a28bdb14f100ee088803b1ed62a5454081b30d4100ee130809302221a6401d89768223053c08d81110d1219dc34e8821165e1ff435c86b7133d044608880930236005c30884fd18160cec0aa8a4f08ee0ebc1c888548223024c08d81110371046e34481110d3a053c4d381b3132504460498111096e046c30881ad002e302c0cc41ad84c2046e08d814f0d121a744118fa88237024c08d8093022212dc50a814f0d12024c34086090d3a20843b9896b244203f4088854f03a612dc28b855a8223024c2818681022218440d68f59002d06b6130811182223724344869b104619dc0d68acb0dd506b608880930237005c2fd82348223182404986811e06140c08d83ab07460cd413389b9092e044208dc1ad029e3984344869b104620843de811a835b182404986811e06140c19a81551902293c45c836716c1053e0e1814f01260fd400b81ad0c221a047818ed6833308845818824829f053c04983f5002e06b430886810d123c0c34d88210f561844049833b0c7e33445718531036a066231fc69b10421ef47d78ae7159634c21fac2610359053e0d68093029e0fd400b46298bea17fc57d43f589fa1844605833b02aa314c5278b8310a9053e04981ad067626641fa86110d321b6c605825b029d0fd604984fd0c221a047ac82e584c2005a0d6c1ad0d12487c17280930372005c31484b7104a11243408f030bf608841fa8dc9035a1a2434e881f0efa280c49482bf011a0cf41a68ecd20261ec44f983dd142d18a6340809305ca005c0dc8f030bf637240d689e9140237aa2fdc1b903b2140c19c81551b12137c8c3916f0e42423c41242e58d32024c01d81ad0d121a7441087731bda27cc344869d10421dcc6f681b3141100ee2b8862b221a182434085031e060c8416e803b18d212dc2ea8f6518a601047c3806d21de03643fa802b0ac616941c886c50b4e25cc0c341ad835a17ea11ac6811e0506b60d681c39ef6024a0d6c699035a1a2411a81c30d3a20843de8a310912194c1308987168908d61308699012608d425b8503064218ac88682dd0baa3d946298c6900824734491891e846b140c130803b8642443416e8def18d204b419a803a835b182434480930d023c0c0d68f7b038728e452181b30d3906b630480930d023c0c3448d4d0d3a20843de81ac8367209c37888210f56200a065c6531689024e0e1809305ca032c5448f6702b206cc3e18a2683673d9c0ac86771232242448988ef036623ec3759219040634920d9c2350d020cdc30889c3122a11bc1ee8911097a3b3c1b740cb83860b940ac80930d32) (ReplayFast.packedGroup 6 0x3c72b842300ae0e2c0688cff001e395c1fd806f01b2378c06d8e470176035c709803710fe09b438187090dda1e4c802874707c239442ec8c431cb614b416481c081af16442eb84d3215d003e05d8bad01c6035c06e8e4719fe31dc017835b1cbe003c7da806519be384c1cc8e6504463d6a007c35b1cbe037463b80e11bc6035c67f80e31c8e112405d8bad0dee1be4382800f0f060e6472c82c31a960c942a584971e360e34124804b0b6e16c42ab849f0861152e63b8051005e01bc21784970096401472e8e510a96384c4c890568a97259c2c883f9043a09ac03e432598ee0e6472c802f0a7e012c72e846107f221fc03e8e1304d60c921ccc3d1045739741248e52842305740b08dc501e2152a057d1cb10fe09ac15b8e12801f003c06e80e10281003e4c0800f1caa02bc4bd400f817611240718e4701ae33fc0708de301ba31dc1ad8e5f096e1e0c1618d4b1302362c37c874b0e0a1bdc106802f01562eb41ca917304563d5424f83991d3e3f14079800f1106132426688b91c26260c4c2898b20ae09b46598210815f03846f187830176038c72380d719fe037463b86fd0e8e1bdc02880af054239444c381bb132305841958dc4930f038c1648e4685871bf43a386f90e0a1bdc0288bab175e059411888971af206f40dd8e1304d60b0c15b8ff1015e39524c0ce530dee08341ad8e5f130210a42178e550a7e362c842817b1b89260637b8795077e431c1c48e55080a3e624bdc4a11cb514ae60b8c768863195c441435b81c6391c15180dd18ee014406b8cff005e01bc0708de301760d6c72984310a5639641e891410dee1e0c3f5452b81c2378c29587838322362a295c35b1ca610c40718e470546185c06e8c7700a2035c67f802f00de02ec38787051f5a037463b80d719fe03846f180e31c8e39946348591009a10cc0138b090ba110ce1d8872507f222346a5435b81c6391c15180dd18ee035c67f802f00de03846f180bb01562eb41c68f5506b6128424f8e5b1b1610cc0ca8fad02ea31a40738f3f0f050d6e055838d1eaa038c72382a301ba31dc06b8cff005e01bc0708de3175a0d6c6c5852b085a39542028f130a2e1182295c191071a02ec7d6817518d2039c477878286b7037463b80e11bc639640718e470546014406b8cff00de02ec0538e5b0a5610cc0ca9097014605740b084d706b637124bac741018e14bc16981c084ef37f419e82768ed71a043b545b58b6a06e22e2c5c10b8a111480c497184360b74714496f8d1a1aba18dc5f5063508a611491830676326c07883a912dd08a61148971074219a40458509067604340a8818892e316446d14229867607448c18c9b01e208a44b7c3a112db09740154969836e1e4439f8361192a31023bcc67b0ef11e06101878092cf16441d6496389664184115868f08fe12ba4b0c4ed21f11d3e33c874e892312441d9495f92be258462e83cd18bd25861e783d11c15257e7018c5907a638124aec62107c1253e0b08d1a83ab075405c494d84362e8c49bc969126e30b46ce89c4926f26b46168a0e926b0e8401d4931963a2b0248fc677123d24b636a904a92471a3472048d18c02234248fc6bd1a46486248ec5cb20c1245e3de877316f52456166822d1e0e37b242ac85512f60b344eb491381b243ba488c217042a00aa484cadf18c501a606280689207034c65548ff80ae01cc2148fbc8027078c009824b21611ac6358895f1452080c4eb48fb896212cc23e8f5c91e30a6c155840c8fa7172c6e5462993ee265452245c7894e3cf20abc1570b69008e27d860b04c2008a0abc33509fa182c1f485c71b6e055c331866d1e3e18a23b8c5671df21f4c3f8862c8b3b16743b8922091df12a42538f3e91db3b448c748b9899e20d2437cf7b25ca444a13bc2cb04ed219e05b902090cb3f5493a486180322aba416c43b0c61172641685c8885f394c2178e5a90ab0b4c16789548a7306dc29c484da38e1a6a423cbeb0535210667a8dbb19ea33b469c483d874632da334cfe10056085c334482587560cc2404c10514b1200e1d18e488fdf13fc5b447c38c0227123d8c56b06351e761d2803a85df0bbc4264783809a00aa3b6c6811c32357417685711ed11dae28490688ed3250c52e810516151d3e33d867d14891c8616e85d71c510bbe23a82ef16d10906176834b04811c7e85a83b08abf13dc28c855f1e9908a619c81d104511c2e31385c08d6316044a7469b9ee604fa333c9fb14c518fe02083b28c53182c79c85f1010a211a30dce690be117ee045833b0c1614246d190272306061c12d825f21ae03c4171925f245516d619a85c70cda16d22bfc151021a06122bec57d17fe35da2bec1970336367a287c267005508a6089850e803f0ce42bf857d003e210402582288b8f0fa455645b58a120fa41b28db702aa055c5c44585805230522b0c267108114c610d810a878f19e474e41dd99b63a5a0a1c5fd0285062e4818cad13f105b60b6803b03ba2bca0b6c1dd007614c40b68585078e16d40c543c78ac205b629885c70b0a17fc13083c703ba00ec4a18a1100ee2c940db84c902da03f48b28b190d72358a2e3c5310bfe16142dad15d01fa12d22c2c03b03ba29722b0c03b0a7914c62ff803b03ba250c585853114b90f1e01d810b157207760ee85fd078e29022a7c4d71e41077630181438cee))) (q (q (ReplayFast.packedGroup 6 0x6fe2108e54835702ac02480a901f6378c23d8e47001e395c11884d282f706ac72a40fb813631dc017805b1cb20124071800f1cae14bc8a086f90dfa1c0438287470f7621ac6e280fb07f20fec1cc40fb81c6003c72b80bb014e223403d845b1a961084108409b8136394c02480ab175a0e342e38e5c8137034467f806f01b2378c06d8e4700b63964024800f1cae02ec04d83f907f639541c785e712c2135c6e28161031e03ec0a480ef1b1503ee21180570a5e1ccc39690490e820b240df409b801e395c21180d91bc6016c72c804901c61b9c3db87b51f761e94382909901a233fc06c8de3111a352c05d80a700f60e440ae816109ae019e1f88dc480b7019c06d8e47001e395c02d8e530c6e397c06b8e5c80cf0e2467f800f1cae016c729804901c602ac05380a9175a10c46f1854308f6026c72e806701f6395429284d71e39019e7238e1300ce3fbc43f40fb871e150c02685911a7e1c9424883b102f6127407d409b81560124054805b1ca60e242188de308f6391c63b8cff01c6003c72b83f907f639541c784a30df61e0c04d806689470fe4024838919fe003c72b83fb1caa0e3c4b08dc51da62a0c05580a900b6394c2188de308f6391c2118057175a128c3398d8b0bd6065c4668e5e886331dc007809d1cad0f0e6e28399983639521c8c0bb014e223403d880f08610e260078e5700b6394c0688c7701a60ade6f1809d8a9a362a02dc4a10093003c72b80ab175a396c02485291cb2016c7298e5d094a127c271405b801e395c72d845300b5026e2c88a8a80b7016c72a80a7015202ac0078e570a5a378c1b88cff01be391c04d826b04da384c15b84d28137029c05480ab001e395c2968de306e233fc06c8c7701be391c21280e310261c1c7dd86fb0f06019c1e185970b22174202dc00f1cae14b46f180df1c8e029c05480ab06e233fc06c8c77084a038c1c5805b23523fa202dc00f1cae0fec07180a904d609b470991230bb20f843d386fb059a304a024c00f1cae396c21280e30092394c04e8cff00b6378c06c80df18ee391c01783891caa0fec04d8391058223a21c4c0d918ee00bc06f8399001e395c21280e3017606ac22d88e90f6a31a4382881304d60ada111c19f1b15016e1cc806f00ae003c72b842501c602ec1c4805b0f66088c22d43898732003c72b842501c6144c63b80db1c8e0a8472883890f6e1ed47dd87050aa6431c72a4553817602a42f681ab10fe384c891826b06561d2c03f41ab87f206aa1c4c0e3001e395c05d8bad08b60fe41fd8e5d07123952289c195001e395c21280e3017602ac1ce87b70fba116c1fc83fb1caa3f2c934439d81c61bec60b439980ae003c72b842501c602ec72f83991c8e037c6f1839d1caa0e2c1fd845b1f121edc3da85530f4a25721cece5f0732391c06d80df00ae0e741cc8e4701be378c0ca800f1cae109407180bb0156187c2a987b70fba116c28983f90b47135c934455381c63eec90b439d98ee378c037800f1cae038c02d86f7182d02760248e531cb6027472d80471caa0354068800f1cae02a41ce80670512448c10e852b8b22287a033cc7718d2019c709439d8716003c72b842501c64aca04ec0d51c8e003c72b842501c602ec5d6809d08b618dc1fc8e5d1cbe0e267cc85530b4e0e72051c007228102760698de300ae003c72b842501c61edc3d98fbb013a18cc02d409d81aa391c0688c77001e395c05582a31cbe17b420783f3071220742cb904c80931bb402487070df616c472380db0b4631da024ce5b014614ac72a8395013a31dc06d80d91c8e378c1518e5f1f3217b41fc8f5f10fe223427d8e131a9634ec0f68048813b14ac72a809d001e395c21280e30176168c37b87010fb61eec876474b82c237122d1c0e3182d14ae0078e57084a038c3a587b70df6168c72380d501b614ac67f47839cca304a3a5c0e3001e395c05d845b07f633fc06a8e470b470a8c2d140a381461bb667f80d51c8e16c60078e570c6e397c72e85a918e1028e0078e571cb6109407180bb00de362c029819f0145168e72f82491cb9026e63b805100de003c72b842501c602ec1fd845b0f663e4c04d85579b8a0b0e1958e5081471fac05187b309ae116c1fc83fb0585038e0078e5701c639641e983cd18ee394c72e80db0492152e72384d38c6e397a218cd4b0423084472a40e381c63972161cf211ca9038e071824901c6003c72b80bb01562eb41618e5b1e320e342d18d8b033e10c472380d501be33fc6f1852d0866352c025873a886705947cf835e8863397c1ccc00f06b718dc72b43258c6e391a161c4a101c7003c72b80bb14c2394c06d80d101b2015c2118e4719fe378c72e806f01c61c1406b8e5f05460c9206bc0db1c8e015c0078e57084603646f180d119fe01bc0718703200a39443c9823101ae396c1618e5507160f842ec8c428587036c72380d91bc6034467f806f200a39445d682c2864b1e0c38740d781b2378c0ca80d6858717b41938fab0b4249b2118c00f1cae088e1fc83fb1caa06ae1c78f9881c701040d583f907f639541c780e3075e125c6a541ab911a04b46a540d78082034467f806f01b2378c06d8e47001e395c21180570176035c72a838f025a352c6c5816501d2038c38387030e1227048028747105e04e472881bb05fe06ac72d40e3886608c42c88e1281af) (ReplayFast.packedGroup 6 0xfe402587970e0a01ec0ae816117163712068c04f1ca60adc09480a3809e394c72c80d718ee03ac1fc80df1ea2043472b80a31bc601e4068809c8147108c1e886e70f6e3eec37d80a3077d043620a840519fe019c72a40eb809e394c1e880790002411c1c78e5500ce431c67f879b070e444c0bb87471bc605746e288c3031e396c85584631cad037e37e83d111ae305c72b841519fd013e0258079175a41c406f8dc501d6471c07380f31b16013c2b78c2e809f065c1c691731e82395472d908509b2013a07dcd8b032e03d4079838d175a162479e8eef0cae107c21b84431caa395c72d84a509b2421472c872b0a52341a075c10d00f2012c838838d075e00040158f29045203ac27382491cbe07842c080fb000246c207dce1307f2391c63481b119fe10541ad40eb99d23972071c6fd0e120314028807107f2000470984e7184e3ed41248cff1c8e397c20a916d05be3f3c14e904881bf01e40259071071a0ebc3078bad01e200ac06f8e59023214240bc86d3093e12948ea40df800201e406884b721de0502068c0f102de471a03cc0fd090e01e472b84c91cb2362c06a80d718ee03240688115028228cc49281af09821f1c3e5820d0dfa421460b837317ae059a068c0d11ca60e3424c849300f2395c06b8c770192132472c8d8b01aa2eb42948e5b08863d047aa80df1b8a42147a886fd06e6384c4778cc281bf012c078828a81af00047ef40d580020f4c7ef8c7681a303442648e5900f2395c1e68d8b01aa31dc0928de30a5e2b5206ac8d70a9a3d446f1908507763712068c4c91cb201e472b83cd08460ee40008d8b0966148c29080b9053a0af46f1812518ee032436e8dcf033a3714728816f069a2e1a04ecdc5210a362a03cc461000201e4729843708d1026e13688d880f3101472a8429082a0a5c67f807900ae13241fc8de31b1600040a08fb321e2384c723887f0e0e1c0c4e09005210a155a03ed0851b8901e62648e59082a101467f8e55024a31dc033c3d1071610a49598c1680b70fec792404987f20eb2007c427084a397c4258e5a8003019c67f80d118ee014406a8e470002396c02d8de3032a003c72b852d084a0124337866b0ce202ec5d68973064e3714728807106b235f2033c0011cb6016c6f18195001e395c296842501c602ec03e845b0f721d1c0de809b1a96016c6f18079014e05740b080668137003c72b80011cb6016c6f1852d084a038c05d803502ca01f43cc807a80fb01e40078e5701560fe41fd92691ca9016e0008e5b0156029c054837119fe01f46a5809b0e62016c6e2819b02c603ac0a3409b814e02a4055837119fe03641ce8c7680fb036406f80790002396c02483bb1b8a066c025807d03de026c7f28e9e8137012405380a901560dc467f806f01b231dc01780df1c8e003c72b80011cb610940718a7105420c9c728407d814e02a4055837119fe01bc06c8c77005e037c723800f1cae000472d842501c602ec6348e13182629c413686f905461c1472f8fe902f601f203cc4d700f2016c6e2809b19fe058c6a5804b0092135c03c805b1b8a026c67f81631a9603cc00083232125026e000804909ae016c1918dc500f205740698de302be352c07991c880f3003c72b80011cb6109407180bb013a33fc04d8de301b2037c63b8e4701ae362c03c8c2900b6371203cc02f00a201bc39887330df61c248248c13058201e206bc0010446396a04dc00f1cae000472d84250176026a04ec00f1cae000472d84250176034c6f1809b8a5a065428887870e9206f202dc0490cde19ac3388bad12e500060078e570002109c211822b1cbd0006024800f1cae000404d8e590942394c6c5809d18ee235c7a8805a813b394c024866b01c602ec05580a901b603647238de3032200341518e5f01ae312204dc09b096e01243358671008212c41c6873a8137000463b8d8b001e395c04d8de30a5e0cf407180bb17562ebc0c8809d0e5627047a887bb0e8a1bf422d81c1194601a204ec05b0091026e02480e30156029c054837119fe305c37b820d1b16016e84283291b89000605580a91ca2000467f805b1bc6036423d8e470542026c0ce8d8a813731dc0178e4700de012407180bb202e399463481ef231d016e72880e3017606bc0c9805b18ee036c723837f0542026c72c84a11ca600346c5409b80b631dc06d8e4706b20a840c9800119fe038c0078e570a5e01bc4558a0480b7064c0008cff00de038c0078e5701760144017809b1cb2016c8a086f7041a1fac19f81211b150006071800f1cae02ec06880d501a631dc7238de306b2064c04d8e5911ba016c00081aa8137128404e405b8a5e3f1a024c0e3001e395c05d804900b6396404d8c7701f633fc06a80d31c8e378c2978231042208748a08e510dfa0d640c9912c84632eb421384230842397c7298e55094e12a420787f8843b03ec67f804700b6396404d8c7701a6378c0078e570a5e0354723804901c602ec5d6821122821c0431b87bb1cbe397422d909107f247342d0421181f633fc0698de3013631dc0078e570006084472f821d013b0274729421d81f633fc0698de301aa026c63b80e3017609246c58e9f2141084607d8cff001e395c06a8324835701440c9900512e903ee0d580ab009202a407d8de308f6391c04d8c7701c6472c135826d1c26013410e85911cb9)) (q (ReplayFast.packedGroup 6 0x1bf460b8c77008204cc6f184c90a762232006c00d1cae1014022400d802231dc264800c8023030c03c8e530846003c6a5803500ca1bdc3ca83bf0022362c46b8f51001e352c000854d208204e46f18e511cb60a141b582af0a9502762079113110e45b2006d16d19fe030c03c838f1ca6108c02083af07f20274729800f0002362c259813d087e0a1414e800d033a1554728409d801e352c0998de31b1622340c880df0e0501e61c784491ca6003c6a583cd14c23964020885f026613241d78cff1bc60fe444691e31b1501a6000807900d203ea03cc0011cb602748778078813b10f4000809d1e42135c05182b91cad028e0078d4b000210946c5871708ae14b4226807d1bc633fc0b89112813b10f41fc8405081e395c67f80c3084a362c03ec06f001e352c00080e9033e3e5c0c0829d0e462ecc382888d1bc501e663b8069001e352c0188dc500f20fe4202840f1cae33fc0618d8b02c6028c03d4079a2e60e3c0008f211f7e0c8c89b90a7075e0eb43668e57009a443c01d85cc80d300042508e5907a6395c789840509da3efc231404f82ba05945ae8cfe808b10d405740439cb206bc00784b7027900be8688d8a801f010c017804f0002003c20c850109ee33fc0228e5300f201a472a8f130816347c72b8e5b0ab610bc72f80c3077637142be8d8b1eae03bc30f8fc880f3011472980431cb20f341e880d11cad01160078499005e01148e34069805e0004007841919fe013c27b852708520e2c0348c771b1604946f183bf032202fc094879b20de05847a887471b8a473c6ba83f1067e06a47284069805e0004007841919fe010c02dc0671cb1003e02d8e57001e394c0218e591f0e31dc1e8805b1cae3e1c63b802f16ba33fc0258c170dee1bf410687cb00d2121c08c80f1013901a60218e59232a013a02dc00f1ca6010c72c802f0002108c1e6805b0f6e1ecc37d80791caa01a467f8c1718ee04946c58de30322037a034c40f011d016e0078e5300b601a40218e59079a108c027852700fa31dc064845b07f2411a03ec00f1ca6010c72c83cd084611240278527024a362c7dc8de3057a0644066829d01be1d046ba82c901d501a60218e59079a108c000838f1caa01e43db80fb009e149c0648069021a116a03cc0431cb20f348d3405b9ca6010c72c83cd084600bc0278527000201e41c7839f1caa444c67f80c300b501e62438e53008639641e68423009e149c26087c70f921e543db90c71caa12cc28b843f21f249ac1fc8cff0186116a007c0431cb200bc0278527008a003c63b8125238e121c6c580791cae156c06a84c10f8e3f4c28b820d07e201f203cc00f18ee362c022802f238e013c06b8cff024a378c66e87150a3e0fc46e281611135003e022802f009e003c72b886d238e038c1d2807881c710dc057c00108c9003e06b8cff008a0e34021804f001e0fe41fd8e55095a3c82007c0431cb20f4c60b87010f761bf43a386f90e0a02f4017804f0a4e116c21284270842396c72f8e55112202bc6e28e4710d6003c6f140d78086396401780011f162d7472b80d718ee03241e980690f6e1bec1b982891c25011600080e701e2362c6e28197008a33fc7e2872b0f7603ec034c02f16ba395c000808f00863964027852701920f4c0714045871a362c0788dc5032e03d407980e7008639640278527175a3f144e08f510e8a1bf44358de3024a31dc60b83d31cae397421b8f3c80871334027402f805e33fc0be8de302ee37140c78183008605740278001008a10548d7806901a33e1c63b40699ca6149c5d680c5037a1d1437d80691c260dcc7da83d11c8e3964439841680d30a2476d4045805e33fc0be8de302ee37140c7807102ba013c2938e57019a06f43a287490df61eec0688e5300ae108c84b814118ee2984034837301c60b1c70980451c8d050672b80d11ca6108c0178cff02fa378c027852702ba03340968e59079a0502068c00101a203ee8778c7681a300bc67f817d1bc605dc6e2818f009e149c0ae8e57019a06f43a487bb0e8a1bec0c185030002017c068806906e6384c14c8c6101c601148698e9e81c70fe420781bf08b5034602f838d005e33fc0be8de302ee37140c7804f0a4e057472b80cd037a1d1c0c1804302be0f4c72e8e59092e1504392904719d203ec64d80e3005500be027815d0a4e035c63b81471bc600bc72b80d107a6133472c40d1817a305c06886fd1cb61d1c80f402f82ce37140bc81471bc6035c63b804f175a00bc72c8497082e104c1d6858f1cb900be05e815d0a4e000401791af1ca60f4460b86fd0e8e06f446181931cb6394421c8852805f00bc05e8bad07f2104c03d8f1f0e12396c3a388c282cf051c6f180d718ee00bc05e8075009e140c0ae85270002051443581870e8a1d0c36286fb13821c1460b807b07f2057c689804f0a7e396c6c580ef0271057e2818563249e1284530414783a6013a0a0cd8b0253064427580df0e81048660b80bd219d04563a082c5038104361fd8cfe81d7103472340df8f2a08341df80111f890346066802f182e1be437e87050e8e01ec8cf886b07f20f0a051d107210901e62eb8e5c809f013c72980a3025a31dc03c81291bc6362c2a684611cad01e6051804f1ca601e463b80d11cae133c06f81291bc5037e20a8cff080a395472e84290716429463b80bd005e) (q (ReplayFast.packedGroup 6 0xbca021c2270017175c00588550062086c16e8e291d022f3c35883210086013c4d78d9900a204ac02d4051843636647148205191e31cc11e80c505fe018c028806480c7086c71484bf097a3e0c3f7862880b706bc25b8c6f0276017c2cb805b0c02284202dc6bd1e2245c48be875f084e0334452825480a31bdc1068c4c809f0b7442a8e8106420bfc10d8e290d620d846f9878d024e04c43788d551b32323c01c80e9023e3d4437e804f12aa018c0648ef2809f0b7442a8e811be636641908031043638a435880430b2e0bfc0988c8f06c2049c6aa80e9023e1ca47c782371c9e0c2c743819d1382014c3c686f11422080c4ab8ef31132032492d4043843638a402183610f16208c34e86871416384452b404385fe2f3c021804f13521774058404f843638a40278a0b0406295a027ce81191e04ac6aa8d99179e1a1c0d0910900da3442021c21b018a36648f0805f18e6393c4d4871d0d0e1bba005c8550062086c16e86a110561e4402186b106c2002c2e78e811d320c84097813705fe35546cc8c8f105e3d4437e8f4b23c231ca005c85505ba002c2eb8e808017165c42a80310d4220ac3c880430d620d8441386f105ba0c8417f85d7179e3a6409781371aaa3664647882f018a1c8c3948f510e0a3e3c37e823706e6393c5a289eb1d1235e4688804f0c823a5430b84090015013e12183cf0b763a42021c85504361c82018c21b126e359c637804305220b745cc8031138a16e44ac40438522086c49b82dd1ace31bc507803197323bfa017c5830ccd00461998268801f096405c400d81520ac48b04001801e352c0518c7700a2010c0088de3001a395403980011cba092472f80311cae032403484a11cb6362c01780e9033e1c8c4e08e7f24b61c1414e82a31ca2391c1b682db04d60a0c7f48cfe8063010c000843708ca0fe46c580010086013c67f8437001a395472e82491cbe10b4018805b1cb500c60518c77017a003c6a58031033e01f40c08dc50e46058c83e404f882a46ba022cc3315b9010e0228043001e352c6c580e9001a3954729838b0852015c0088de300e6025c86380790e461e94382880f07c2176404c8e5b09b23714027815d02e233fc01a807b018202043708e4704d60784735404f8022378c0d1819f001e352c074800d1caa10a403981331cb20f3472b90f116ba013c7238ef519fd0266729800d1caa0e2c2148d8b0086025c1e280790e461e941f085d90132165c05640999ca6003472a838b0852362c0218097078a01e439187a507c215ac40787290eaa431c022800f1a9603a402b807300022eac5d78e5f0c4216642ed8fb31c2600e437081e50132136c6e2409980ae003472a8073001e352c074838b00721b840088de3034e00041958e51033a026404e81df10ea150c72b83cd1cb102760078d4b00721c6c38280111bc605740b8810919fe0804040409986ae0d1203ccd8b001e01e46a54097801e352c3cd8f5100f342148208556808b362c729800d1caa003c6a58c77006201e402290c680f3003c6a58c770062010c6c580e9001a3954729838b0852015c0088de300e629841e88e590526397c02d8e5b033e04e485487230e5607843d2879f07c20f142ec86211f2e031c05e8e4719fe0a0c735405b80223cc46f140458f361e7c7a88701012e0602021cd8b0086395c1fc8e530022378c000804519fe016c63b81330966151c231405b801a395402d801121ce378a022cd8b0086395c1fc800d1caa394c21480111bc6003c6a58bad16ba05c46e28197008a391c7c38c770062031c03c90e71cb101e61e8806501be1bda022cb5d008e21cc839404387f2003472a80111bc600041fd8cff008e22f48ec812302ba371402180cf0089010e0cb800f1a9603a472980111bc6003472a80430e46270439788ff02920a7426c8e5b034e0dc42238e5f054601161418e468087065c00781811a95004600880431cae03340068e5508560654039800f1a9601149488d8a808b362c14e80430022395c29680cd032a00040228e4700f227043a28f9480f3003c1af8d4a808b003c6a580e90022010c72b852d019a065416481c10e8a270409c4043802206540078d4b0086362c1af89c11ea21d1437e8079053a02640dd83571f0e31dc0228f4a80f300446c5800f1a9603a40068e55085606540398f9702ea031472390f118ed013e000829d017210ec72f82a90585011616290d71c8d010e007804f1a9500460218e5b0942004404e804500f2298204ece5b000210e484a407980da33fa008c0111cb501160078d4b02ca0112008c4a11ca6003472a800f1a96431c6c58f5306bd00360348011001a33fa034c0a3001e04fa00cc395087a3d5400c88911eee056a00cc395087a3d548b98025003203e407b84af15a647c2022ce5700f2396404e8069014631dc41d826b008a01347fb404584d600048d8804480d30f340348e52813b01e40078d4b006a395c72c8e5507f6027463b80a3800243ba04ec3d3024101e672b80c3001e352c01a807918ee003472a83fb233e04843838a61138212840178e5a80f3395c0078d4b0266378c6c58079018600d41fd835f220e01ea03cc00d1ca900be007802f1a95011663b8e131c8e31a40bf401180220004007809c802313248b6400d871e003c6a5800d00d2128472d8d8b033e06043918f510e0a) (ReplayFast.packedGroup 6 0x7f410c888b10fa33cc89782fd11023464427422184c205a210ec3f90ec205a408988c5007607f410c826111110866037827a83df1eac0f0416982d207bc473416991ce044c038807300de05a4400880510461ebc3eb869d0d4223843268687096e239410888c11df2234c89e82d111b5084608983a5117612f446741698d6e044c33b80730bea178c3258fd68293044c0a481690d3908161308ff682d3044c344816911510786039806f22f5052645981690226050c470889d0d02044c0a181e104d6208410287a90f5601cc037814904523c0c13088d5227a22fa0a4c8210ee61cdc089807100de09844538857225e33cc0a488c6840b1adc2fa8ea10225078641087731126227443d8ded115106fe43e8889225e446c4278021111504f633b87fd12a604f20bac8210cee47aa0b4c14f1165044e0ba88b302d2044c449416990f605a4101889c82d3227433e82cf00de05a20d4d07714a905a610c865503c1044e0d4811300e201cc03788d310b605a4467911b0fb21cfc102416991d605a446d86d509fe06fa0b4c11310b605d40d488eb00e201cc03788d31166447c0db873502d23de4236846f09c2233c285868f1dc906a644e821d11d605d445981a90daa236c88f81b70e7a1e3c956887a83530ccc0ba88b3043a06a446d911f04221ce44678f710f7e2dea0d4c333035223aa10ec11310b5084613c8d7e840b44bc44e41c18cf20c120d4c4f704f23182089c8eb02ea06a408988b3040a21140378893113a19f40e04205822606e40ab88b311b6224c039806f02461d9c3d7820484031d840914113822608a4130821083df17d463a9162822707bc100833b09fa0554803826119d6061c12e8259043a28f40e7811307d63d2210ec4fd067605540c383e3039d084603988e1171e239a106c11300550806045820103df01c403981ef11b5080610084fd11b60834045821108a62302108c33b0cfe01c414692891ba21aa46ed420d93121e12100c1550401081689e88c08403236c045807100e607be03788c11ef6234c467913d224a446a0d4c33503510796037812283c301bc0e0c1230c023bf20ddc20310e106a613c8dae82eb2174475415b8d32002a099c59b002501e688f885080cf01e41d18066824b0f740994079808a0e7c033d06522b901160ba8067092e07047bd84b310ea049409385450089019e012832102ea3dec012847500ce125c89381c11b0201e487583330966147c0ad8ca118d501e60ba84991ef60094199868300f206a400b408f925e2aac0db8aea80cf05d46c0808f19e205d46fb80671bf20fec0dd81c11bea0f342648dfa83830e346bd406780ce37d4591846080cf37dc230808f19e213146fd81c100ce315a0e0c0dd080e11920ddcad702862b120bac4c91ef611d48b281750966069c1c683c9076201340b68e19166e098457c81ba834f12cc57484ae82eb45948ae8f5d02ea069c6c14175a2ba459423a91271ef60094199815b07fe19ac635408f838200947bd84c9011e02ac1f2838706f611d46bd885907260e343ab84b303c244a428b86c10e4e005c0ba41e19ef60094130801715ba01e44af41c19ef60dec012847522ba132466b886f02de3b445ae80471eba00ac1c684ab180a174c14041bf86663d843e786d6837b07b414d41bb9ba62cca0d8c143135d009601281ab05da1a5c23a86831e7e1b7c53b4025804a350c5fb8443099206ac176833308ea3b44893838d16d232dc0158f410d9a0fd40238041062a0a6c235813a804b132423a90b5074e0bb434b8475092e12c4681838d1e8211d43418025113d06ae17688af099215ca0d4c6db2085068636d8f60804b009c0128cb710c206a424082f1004a06820d4c12f09020bc44308b0508ed06860408312833f09740dc419b969a40941148dde832f02a47fd418f846a33da0c1c04d0e3d060634587e10cba167c2368f8482ff39141268cc082fb1184737416f82de449a0bdc945020a2c320bcce37192d05de2de898c82eb14f46378b3716664bb43f88dcd164105be0128db510c1059e19d9042806317d401841659ee2208c0b1d24d05ed0586300805082bf02542de414983fa1e72044c6c1108e02220a3cef1244100860ab802082830cd42bf413f8ade1f4a00ac6250029046e349811a827b19ec110413988fe0e5a099c5ff06dd04a62fc8b4082471804898412184da09bc6f0411f8ade1a043088fe1015e3aec56082ed126104663008b44821b0afc2f241098d860bba07dc48b0d86139207ac5ff123d03ce1ed8fb681e30bf40fe896881df18044f240eb8cfa1f541018c3681d315ac81a40e78bf24842071c67d05f5035e06b8605041e0b3c13e867d0eea0bf40b28ee081af083c302876281ab0e8433440d1859a080c78b8e3c819b17fc25a40c99ab21ab46b540c785a6371a062c5cb12dd02fe35e91710f2211241b081af222902f628087de81631f041a88016815f01342ca40a39baa253c6ff409d989e200a04cc6070dd5025e1a7928a81031a0463e407d844e26bc8f48a1080f70e7c6e04079957e2cac0db894880d3148443b40658d023a3a010c60f0d0208a42da8f03002e0bb40108dfc807b0c6401e4063993e093c741405ba0f6327a028c67d0239013e300867d04063bfa021c5fd041616e432a918080631864169880a8017010c00580310bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x72e19a8c60813b083c04e40df8e32488c06f41659ce6196c3884115874632dc2ba8bef0b2903460578ff681331404032406b807a208433b87fd0d72006201ec03d00d6457407e80250d3a193c325809901a2284431687f70ef6009417c89c681a3026401e806b22ba03f434e864f0c92192c0688a5d0c02300a068c6011ce5026601e8025074a1e740fe80d113ca026451b40d1807a009406889c705c206ea068c03d0d3a192433b809914823dec2279245121d026634e86490cee05943ea406b807a009403581cb14121e7430081fd03762952035c6a1097e30cc01e80250d3a192433b83a50f3a2b1c0fe89e5013228da01ec69d0d0e1a84068803d0d4212dc34e8685061a01ac08a81e10d0215bc10088de83c3198c3368481094e080412e811a822b1a848a6869d0c92045476481ee822b12f4108406b8d3a1a1435084b703c2453401e83330c921a643e68ffd1ff2147428f866303e208042eb81150b7e18343138f1f00d60a04108c17715ad080610b81f9875200ea0f8c66304ba2ec20f7cb0b1336143452441e9933607962de8a4881a32c3425e8ad8807b0344350803d189612f407740d1a29a1a8201ec69d0c92193c01e86a10cee1bac7b8812322e2079425e83d313fa03444cd41e593ca38f44c6403d807a078676b86a08133059404c41cb82862c920dfc1fd0c0206ee48f86490caa3f02049c681012501be0378302832701bc7d0416980de1b920b1c06f0dc105260378fbc825b16447164123a02216cc4ee41158d2a2a1c11f85be81bf16f410588b4812f0ba404b40dd904a20f424d40d989ee145c06540cd8d1e11fc25840a3a02a072a04ec6050b05025e0fc8eec80a74ab42fe820b20ce1e2200ccacf00322c8402981431631014e00c8b2100a61a844108773012e02740fe8cf314a1027604b89a100322c8402986a110421dcc01d8a511bda027204bc0191642014c52880a30076025c49c8cad074a2c0204bc0191642028c01d80971636268402986a1104e1bc41148eeb14061d4446840a3934207f404b8b1b151a053c55982d31342006459080530d42209c3ae8253044a2a3417686871b59025e5468597029e2acc52889a105a6006459080530d4220ac3c888270eba20843b992ad1f9a064c04b81fd040600ec04ec79d14062c041148cad1271025e12981e9054a0d241c2823a8033133c04b809d0daa031400c409d934218e4559809705a6014c528809d1d32172c00c409d812e2c5422a89a10c72014c7918bed1dc616f42e58b18812f00644d08b1b00a6025c58a84d520ee18e45468ab3045a00c41698b1f221a393413082dc812f26840298455012e280c30082cd0c86203442e84cf05ba2f2c5e487fc812f11542938b1b1342014c42e84cf15660b4c04b8e932002219c2928e39151a1c347c040979566149c02984611e4608a449c8c8d036e37c2029c053164212f425f8b01162a457452880fd02862c641d280cd15cd014e029801980322c62029c9a1096e18e45598053151a025c58084b9162a1b540628b1b14a200c448a8b1f04c2280a04bc9a1096e18e4559868f08ea3dec1d2893915ce17fc22785df162a398c04e40538cfe12dc83b8691063a2c5435984b90d860bbc580401994a226842de86510caa0c42003c601036e3b82001c06d1a3643bc05380bb01ba036c06c8eb71d02025c03580df025a05240378dff1b4206440298ebd0a5e346c5ee800302ba028c1f8801909ae3ac421083fb000e1d0c38782c91ae9001e3d2870507be001c66a40038322238c27580031fcd037e877806b01b237fc06d806d1a36356c0b188970e0e27041af8da0812f3aac87780dd1d6e108c06c8dff01b63a0405d80971d7a14bc1e6898d1b420af40c880df0229025e03790ef00d6037475b842300ae03646ff80db1d0202ec0368d1b025a36846ad819102463afc0b180972212225c1ab835905fe1c0c75187eb10f20a8c76041639d02346c0a4c26b04da3fdc7184123832214b42194113837a087a04bc06d025a346c8d6835d1ab501e619c80b3069e053404b8185030e3dd48dd407388a617fc7db8ec7241101c651f890d00ee2712037c07300e2044c03788210d3a193c3508211007623040fe821903f22272039c11311c221ec184889c80e305a4130889280df05a41308761029201bc03c807300e222240dd889480e307f4089812300760804038412380e61eac3b0823103c20872039c0730ec205a408981e519f61a7447286890aee36344404079824601cc3b9811302c621f2039c1ef00e606fc39b814903e229547bd807883e305241ab81130d32019a0f7c0730ec20524037812310f901ce0f78221022606fc3d5876100e601bc0f8803b04461f9c8bd888483e31dcc3b081fd03e233cc6c688a3043222020f7c2210292044c0df83570d320e9400541bf83de088411881bf03fa08d4100822a83cb07940a442358ec20524037888904ea0b2c43842318ec2052403782230462222491f88708463088c3b0814900de08ac3f3923f10c508ae442807190fa01cc03887d12236222c39b816900de44bc0ab884e837f1f4439b811300e201cc037803b037e080603782010291088e3b0821d829201bc11541ef90561e443b08113029201bc1fc81ef043a0884111803b0457048c447422380e601c43e8911b0ee61d8439b814900de) (ReplayFast.packedGroup 6 0x1804167897880930124172815a80930124061408d953601f48a840498092050c04a808d024a06b40b681fd036612fc8a88a8e836705b40fe8143190e2a6a0d6c1250286023402481ad0a0a077454d41ad828631ea092c08d0092050c04a8a9b164a12fc34f8821024a022c0d681d11616336476c8222824b0254592869f10521fa441087bd0ee612fc0858af303fa3b0c63281af01fa3dec9498b0b100e0062058c6d900f1023602c86d902860254046807915e50236016814315361a2465d869d10421eac59885f50a06076436c844f12520afc0468125003205546d2855f0161016636c83370092050c54d82e90d1245443f281fd01fa1da402c816c833b18ac3048571015e08120bbc02d0e7619ca0afc2030596047633e8efe81df0cd40e386468183113c04a40bd8bea059204dc60100d501e601680bc80b33bec28a404d840e3d8a024c14314b900b6016915f026e44fc016c02d03da0134880402d805a012489c8bcc809319fc34080590cfe026c34080490bae2ed2024c0ef0cfe026c08e80490066165c34090b90ea63e9c38286f724ae03042eb901b00f101262cb809b00922d1c5ca8b9f062e18dc5ce8ba30b522e9208ec11d02be2d1c1278b9482bf09445a4411d805a2d2c5cb824d174d03be024802d0d0219fc2e78bcd17e218dc0778bf4813747840af804902ee0674060811d02be012404d40c180921a0433f85d722d1026e340821b0b2e026c2d58bf117c62e8c1288f26813719fc340800b06ae086c2cb809b0c6e2e94128803311622f9204dcbf317c22e7c15182510066026c37b86ff0f2a1dbc1e080c117ce42745b8419d82be01242d785bb17e218dc5fa411d82be012408e817796ae16ac5ac863716a104760af8049023a2f845f185ab0c6e2f9208ec15f0b2e012401686cb0d8e06742d58bf122d2047414d8ba3213a00cc04d817717d1067634086610cbe19fc2eb85be82ef40fc80e415f8b2e01240168bcd178a2d2c2d785ab17822f440bb8b63177640ec5df8b8105520674374815e82ef00b408e8b970d021b2c3638075053601f20afd09d1785047602691d28137094485e4079974600b45e686810d9619fc363829b16ea002c49b853107f221fa024c0490d0219fc03c85d7174600b45e682510d021a0c1d6841507f2026c5ba40798d0219fc02cc5d716ad0126026802d0d021b2c34186c70436161488083b5082a06f2016d139005a012418c8bdc805b1a040af814314ba2a6c8408049023a00b416b815f02861a0454d8e3310421dcc03c88a114ba1a0c58590871286198433f810b221a2d3c02c8441013d01e63408a5d0d062c2c84389430d921afc0e3807882bf19fc3408b3314ca26d41058049023a0b641e586810cfe175c5d1411d8cfe057c08e8a65136a2a8450c8cf70eee1fcc91b411d8d02086c33f89371676359c33a89ad14b6283c08e8a9882bf1a04061c143153601f403fd15114b90126024807f10ce00b4130867f0d0219848869019169d01fe33f83210d02086c03e8b9a8093199402482af055a0c52024cfe305fe00b486b82e320a6103405d8049012a44e45c98bf122d22f742dd830b17ea2f7c5c28427055205a2024c67f0d02002c1358683012a175c5f88b7516ae43240d9804911b10166330865f00b21722016c6810cfe173c016807f0d0219fc4a6407f84c219fc056805517e900b60af817703de209c3788821038600b45ba91e1176a2cf42ec82bf0bfa45e432181cb00fe05dc52f407f8186109c1538535122e0d0c03f87030f46188a0e5c6831619070e0bb8681165905de0bb8b5f17ea47845da859b22e62f8a0bbc6610d8e057c30d87270be2111429b415f815a2fd40af8b350d02050c5fc415f8c321a040a18b3081df02548449168812f140c0e54095931a28dc04b8177043e02548308ad90b9616f456b4097843e025c18e821f01de070c2e588b881df2b5c4c6815f146d025e10f885d154a28dc56a81f7125603bc1088a7905d2070c04b821f012a48ec88740ef8bfa17fc0778ad704522b1a0fbc67d012a001c4f281f70bea098456d41f78cfa02543fe87891c0226320e1cad902ef05dc56d856b0b2e28dc33e841b063505de130817713ca0b3c04a898d009e28da0bbcaa510ba087a04bca3703ee2a9436686cf02ee2b5c36087cf13ca08740e186cd0d9e05dc56b86c10f9e025c4f2422382aa00620e1c6cd0d9e05dc56b86c10f9e2794167860f158e19f42f9809514f2263410181c3125609dc780801883ef07dc3088ad7045618344c6815f14c507de4c6822b044617cc04a81f704622b5c3048a7500a2278a118c15f03ef08ac10f86cf0d9a298c6048609075a07dc10f422b8456183c36786c10d9a1f3c4c6821f0c7217cc04a8a3713ca2b1c33e82cd15de132c56a422b931a088c56b8a371a1e29e2112c7f3076d088e120821e84433aa452a421f95ba087c56d8677012a17d4525921910421a2401e8a78843f2b7410f8b67007a208433b80951a79087e5b38add14f21804175421d8406263210cc67d00e508460bb8ad68403055427e82591b4a02e20bbc09502ed0306060826d05a9034630485710d323bac2ea80d083e319dc3fe86bb0d6e06ec5314035806a06441ae41ef807a2c9a0efc333180238745d981df10ca0d4c19741e184ba15bc176868104022dca0bac1750079)) (q (ReplayFast.packedGroup 6 0x53c0ad4017802e000c13080d0804301b48368112802f005c0108048804703f4044402185da000c13080030aee05a400b81430136284200bc0030aee005c010803b004631140c590be80470bb400b40218006005c0df85911c6a035450f40178006008c29582610007005c001805900ca005c03f80210d6e00f46648a550efe2d1201ec059002e01fc010802303fa17d40dd4021804607f46de8a630d3a20843b981bb22a20bf45428159020a08a448c4017829e1a64032801700b21b6c0458611004201a403584fb02310086045806500b2332401080170bea02344908ab5196606ac558402180ca17d459485f5002e00f4415879100424ab402c808b011a06dc4a3408d8bfe17d41148afa8117005c01e88210ee6008433b8dd9011501a601e80d9104101960328059074a01a403fcdd9004219dc03f88210ee6022e3fe86550d6e285c71e8b3e80ff00f434e86a10c92070a034c06500b2026400b823d00ca016404c8017007a208403482290cee332c664807f14962c3a032c059018603bc0f08059011613dc0778065018600f441386f1004202342ff8095018e113c55e818d157503be6e480c3007a208402c80d9807607f40f840c38116036400b408b80b200ec0fe8acb0116030c2ff80f52436289a061ca81141a2bea046c03d10421ffc57d81f315ed022e01e88210cee022c5258afa811717fc035407f83b60252034c1ab000501660a1806900b22d6c03e891f14b901a6744805980b200f44108143206e2cc202cc06900fe016400b407f84760094024406982862cc40348155028604f2034c0c3225613f40a18a5d0186023403f808b01de01a203fc1430186042c0fe807e80d301a4100415582860892061c01702860084061813d80322cc42fa81748187005c01e882b0f22050c55c8fcd067a37f2010c021012a12fc0aa895b018625fc0a7813d0045055613081550042266c74289b3097606b20aac025000504f60fe8f32804306c401083a50279008601088f902aa07e412e803d104219dc525899683f305540fc825d007a245c41041f99d0a097401e8821199225920aac1b104c206fc0aa896a837f15c4775893503f2099c108415584ba00f4410877303fa06fc17e810512a100860a189af004208a409ec25d007a208c33b813d003234dc4c9413d934e26ac12e4021934e0084730803b0a06097401e88230cee04f40aa8242827b0cd42618ff6804302541d28021003204f44cd425d92d6008c0fe915112ed093e169899a8487373400c424189de006211fcb0d045a266a11ec9ab00d508ee0a18cce846f456448741999d2a093c738407f80fe2a6a058c199124e02c41d6423583a63362090c12104e63782090c27118821ce439e8f710f1e0bf40908360846319f441842258bea1adc603403f844a00fc59942258d6e2c4433d8229129217d453286bd0ef6053c8438aa0807f29942fb86b7044a32a42ec803e845723e4201846f0443334c00c41098d9a1f8a05ec6b7017900b6016810882cf00b40b3421f805a24c210ec02d2085046e016811a842300b475d4207805a413a09cc02d0271081601685ac83ef00b478a41ef805a3c0a0eec02d0c69075e01687de839700b453b41b3805a22da0d3c02d1e1d062e0168fda82ef00b48714169805a3da20abc02d0cad04de016828a824b00b47864119805a44d2083c02d24c9037601686d2819f00b4339403fa5e22ce2001c1070232008c067803f0092037479480ab1eba0cc40018137034d000e2c8800281bb041c02484f909920372083c1ed0045033e02483a51ef6008c02480950b26164408c846102ae041c0bb8125096e12fc1408c8b221a062c1e98cb504fe00b42108c83191e033c14f81b322aa0d8c0938301187a05a463141b3893204ec4818369181a0c041fd8a7a8317164465c8edf1ce216442c9818b09f200640d9824f04fe3a520d9c98f07ba268a0c5c02d22aa0de41b181271d2a3b2c6d88c0f1c19049601681770092008c2c8811902ae041c2308593012a1a8441387a1024a0f5477183b9092a04d41bc8363121236c474a8c1f221a32e46078e70824b008c0fe82210d4220843b98c87024a3d9c0ac921882ef01240118591023211840bb41078046041c1024177812a327475b83d309923af20abc4c90092005c08c8461004616441d1858d0b26041c04a82811b56055c23a817682af3d542db843d0b4904660248023020e07b4401410787560122011c107009200ec0118229037200b400b803b0a12183c0eb410780921e7404a8119003204f401d80230452041c0d9413d897a1bcc4034119809200ec0ab8022820f1ae40ab80188047012401d81070ae218ac3ce81f90742008c35c86bb0c92006434e8365031620844138617027a1bc4762863c80470124083879d04c2070c01d85710c5607e43ce83a10e76008c00c82610d4220843de81191f5e27f2011c02d00460d941338b830b41070e04a84bd0367312c517418b805a008c1b2825f0b4e00ac5c18b9101ee43f2083c04900760e940248095020e062c35b84bd035b1a846c9882083172a2404a804920b2041e5318b0f1b7a1a7440f877d104e1e8441087bd0ee6005c01d84bd195a246447b8ded05d2062c04c893d0912123c22a915108e611c408383d903fe0934037416d89f60062092c64f0d120bdc51340c3897e) (q (ReplayFast.packedGroup 6 0x3c03581ef0a0e00240f781b902a20eac1d1850e80d7007c35c80a3007a387c077403f807e003c03581b9066a074404e82230486027c13380e6813b028c00186b9013a00f2035c03d0006028c10780b100d618140078615014e02e635c8582816307bc01f40a78a060cd4111801f013e099c053832f056a17a4141828104ee09741068466814f0cd411182670a06027c00782f50056137c0ec800a80d71b04007860b00d5028e00780488123003c0dd4085803e020e35c860102be044a00fc2230105002600781b9066a099c04186b9001202ac0e884df248e00540f887fb0742000c0d68dd28013003c8798335010602c40c3801f001202142d1401f866a003c0dc90f30162137c0c3808301720a14053834f0122007c2b08727042228d405140b9801e06e487983350162061426f82670172104400781b9064e0cd426f8141040e4114349872681730cd400781b921e602c426f8267065e19bc17a811b0e4d020e19a824301ba02e404180e904ce027c079867104ba0cbc01582b5128103ce19a8243013e099c00c854901cd03b633685ef050103a612180e904560a02074c0b901060cd412180dd001e03a400c845d0a92061c26f833510923dbc13c84790d4d03a605c80830486003c19a867104d236541f982631ede072400481868107090c13b808281730cd412180dd001e06e487980b904fa0a0c14084471d4d02e6121800f0372027c19a82670172039e26f8141005502e636d80b1838e075204fc26904f60a0201fc00f001500ee1438d2c801f00ec058806704c209640078003007600fc1118169022201a40a681450cf215e42b3867917fa0f6c06c82e7013d00fe01d80b100ce00ec11a803b03a600ec2818335030e0c7c07e8075001e06c401f800304c201a42b380b9100220143df87af1b5210040ad40b981ce0362041c22b003100fe007803f0362000c130806902ea31b201fc2c5007700ec06c80d1001e000c33c803f0106090c05c86db02ce05d411580f3050102e60418243007e02e2041c03b01a2098403480d907ba003c00186b901b219e47db403f84c2088c0a2803b001e000c0348f7b01b20a64063403b83ba098436d8f7b007e01a2019c26100d1003e130822900d200f435b867d001e00cc0688fb101b100ce13080690d6e003c11480650076036401e867d106e1f5c01981451a122db4063403384c20194007806900661adc01e867d0d7a1e440778113255a06bc7e6833d1b9a3dc42819277063e35c402c403b801e00f41308069045201940f8805501b21adc2f080e8801f00cc19a8223048600ec3e786db04ea09dc2a481870106003a019c0330446090c05cc03b04b236941388273017100ce0588229037e08a41308069058200cc7bd82610452142c0768068822311bc06340ed81b2031c056d0d9224a04a2019cf7b016208a413080330d2602b40f840338452314c0198cbd04520984034806505920362019c229016206fc230811103e208541ab826100d21844032833502ba07440a083670fea03b46058f2901b20f741658e3b1dba38246588195006609447f940ed82ee427c2c880ec8223165c0888216842b02c41148261042a165c056c055015a11840df85970baa3b9a10bc26100d208a406c8113061e016210ac6c303e20b1c1668217042a08a42b78591043e42fa166c0b104c201a4114861100ca0cd40df81d101b20b2c15f829b0706021c1938176859704a43d788150c850b260a28644858f1b0c1a5838085530aa4756403b8486088c19a8283007600641cd8a4f12d90a0e111824305050b161118234858705943298bd285830f7406c42bd87ba01a203bc07701b10ade01e886900910ac63008048855f00f408280c2819709bc06542ad9a2a39ec1368e2c85533ad426c8dd0854f088c19a8a5280ef01dc02442a58006082c01e42a3a48a042a150c22b04810a760b6827f05050a662378770812b0f5c04a4297877a0252149c3cd01290a4622c8094851b0f4404a428b88aa0252144c3d301290a1e25c8094850b135c292401989e20062141c4f300310a0627a801884ff0fa400c427d87da006213dc3ef003109e61f3801884ef146400c42758a360062139c521003109c6291801884df145c00c42698906006212ec4850031090e27e8018847b13e400c423b89ee0062115c47d003102ce2c888ec801b02cc0064225849642e2108c6930619046e143811a840317f4644407b8a0a01ea0edc1db0bfe17f40ac8229000501c633e807116dd063e4cd8977045625aa07ac18f01e907e66eb806883e7113404a408f811e41540aa4121836e0482001c003166500fe001803e80e3000c038408f8006023a0f8c003166d0786001893683b7000c3e141c380061db20dfc0030b9906ee00189f08363000c57841ad8006359a0d5c0030521066e0018f0a80ab000c02a4175800635720b4c0031699056e0018ae082b3000c51f415580062aaa0a9c00315d5050e0018904827b000c5154113800626d2085c003140d03d60018a9281df000c55f40d980062bf2068c0031655031e0018b108187000c4a4409b8006271204cc00312b10236001890c8117000c4be407f80064092035c003103638ac599406980062ce2032c003033501660018aa08093000c50c403d8006299201dc1530031005e1698a6a8007000c13080170092) (ReplayFast.packedGroup 6 0x2147429176810b00fc03d899300fe03042ff897f01060f6c1fe87af102a3bcc130895a810700242b886090daa03142d2861b12c5020606085ff0f5a1bc41fe818d0c760f6c65289b280ff132c004407b801241dc001818f08be104c04b407791f201c43018ca680e700fc4bf85810436256c113812305ba2e6406b40718006266a012c003002b00fc034807100e62c1c55b8a550cfa1de407e801515da009401789a6804b1ae435b82431652098415340158a1201dc35c86b716520cd4111818521e6009400a81ce80ef00fc55b822914120b3c0398d69023901ce30085ff141208a4576407194aa2c94072858680d3295449f800300a604143bc86010bea28241308b2880cf17fc00f402f8bfe00ba029c0531616019c4cd8a491512002401f8ab105a61a3c33e88cb099e01a402a8b0700ca247435c823f161a28946708231068e2fec69381810c3a187c07f810303fe0d04148856d032501a62fa8c4b04c22c3a033c009063a133c49184771099014e0298b0700ca1ae40f440658442002202cc3330439014e01f8ab1036e014a02ac28b0bbd014e52480531335014648a891a809321b400440458b12024a01fc85d001100f60048247020e19b461c40358272081480740338012025c0928460805f03045fd402d944a2a3a007ca5511ea16f449d4009801e0022012c27f0c160a74140866d0c35003e01e8003001e030c0638ca70bea00ca00cc3dd01590026004803c801708ac1378223003100260058065037219f4034803f0012183c36686c10d6e000c26681d3018e03642ae8f050a1609bc7bc84dc801700bc0248025007a000c00581c3022600b4075402f829e0096024803d004a000c30080c3005e034401680591b4e289435c8175045608ec137824104fe006403b816a805f030c02c80ef018e0b3c6124025804a00f433e80350c021bac7b8802f2442016201ac099004a00bc01e80eb0091009635c80250d7600bc01e80490006031c08982031c1e0b0a017c003005b0abc06340258476032a001c4c9000600bc23a85850306000c017858503da32da001c045006a1124159802d006a06fc012802f00aa000a012c02d006a00940178449008a0acc0288002808b00b401780031bae01a4022806722ba03f415b4067805a00bc2648035037e05bc133807a808b00bc01680450666019c0d040518516014202ac0711e7500d602a803480e3097c0fc40559e7600b401780031bae099c034403580aa118401a802d005e01148ae80fd056e000a01ac02d007a1b642ac826f0d7200bc8ae80fd006a00b4001867918f10156016802f00aa0a940894055805e00b4042405194aa03d40854035805e00b40d8402f80aa00bc26482330d9a0144038805509923dec017802d22ba0e940df8461004a01cc135869b1b620c848868e71006a0dec481813a806b0d5c695807f006a383203fce6d06ee0da465c8e951d9634345b5407387563fda038c055005a00bc8ae83a5037e11846b640518ae61652017c0550466164401783a5005a0362017c08100fe00bc0168055047a1ae48ae83a5037e17fc0388a550cfa01448b882bf021101c60168055047a1ae4283915d074a06fc2308071007a042433e810c80e31ae40388073010502060168507018500be01686d10a0e1b0c1d28475075648f445e918d007a0e0c33e832704c202040174083857a3eda03fc05509921a6c0168025064101561d2802d004a0e8c087811701fa143c03f8175007a289402c402f80fe0152016c08b01f6020c2e88475098e1d5c045915d098e4b94230808301f6122c059823d0d721b4436186cd08ea07ec31c8249071a153c102871f21fe01040238f37005e0a6c1968beb005a250c11b8f44805f1ae416e807d005e215461d808d9c460a24633408b821e045c23a868f098e12bc2588443071a04dc78c40838d1e131c04180c50b961b0408a80fa81071a3c26391d6805b0df496082891081009626481b5005a1b0c2b2802d0a0e08f4368802505da350c0418d870529020e264816e804b00b428280250336141c0018083011a022c0a14083804a0784041408b841e02e411e4083805a1414012819b0a0e000c11e86b909fe1b4404185830135020e0cd8c6f0d720bb41978cbd067a08bc047402d810600b43f640858bae38fa041c233021e2fdc1c6811716ca01a46eb800280d70a2c1ba405583e201540344065807e182400440518546054a00fc0c10c85002608980a30012016400782b1003e1ae4028803c8013028c3008009018e19ec00f86b905da0cd4032832f067a028c0078cbd00d606ac788406b8d72180440c87650139019603582ed0316019202ac0550f6101ae0a88145007e15c446483a900d501960a8814d028a0024063867b003e1ae4007803f066a020c3b5814f0db6021403280a118b6142c1ed83a90056098c1738e9b24c2052c2ad4085801e053c0d5801f0d72028c042813d009e022a042c00f007e020c0a781ab003e002406380a3012202140ed40918cf61ae4788833d07521582041c145003e0024063867b0d7200fc05180830122206462d86f107b6169430b883f003e1ae400480c70cf6053c04888190eca028c04ec13d0f02022a041c14500d7003c0dc81ef00d2007c00480c708de19ec051857902aa020c0ac4009807a00240518203022500260518601007e)))) (q (q (ReplayFast.packedGroup 6 0x170a01cc0010262027c08d8e991d2a0a24647403581b20002005c6b908de002c01a80010cf603640e083c7187e17f437a87bf1e8e300c246864b0cb2079c2b480390202289c03f830700de058c3a98225017e45c42808c30806b2974005c00101b2002c082846f01961de420185ff14fa180403c89d0805701dc01a85bd010900a616782d31295008635c80648003006400040178bfa1de2008ca5f0b7a2cb2000c0010092009408480448003001c00080bb02160264065802500060044169828b016a00841438f870199004600080bb0132032c00180250216001c73e8bbd050e00fa000c007000200dc08882d31cfa004473c808d00510046149828d00423e1c64240018222478400080b70152001c00880c7012e00840258468800347840038001045a00ac04d80c3002e3a02015c02b0023001c2e8806d00b637bc001804900220054067811b0516162c3008bb922e1016e83580210092004a015c0071eb6016c41680730056008202dc0071eb60004031805b01ce00a678d802881cf18dc78d802080b70004031805b0b3649fa067c09f02362ef2066cf5b0e261342063cf5b1f6637ba04bc28905263c64649407581f203dc067404b8196039a022c28b004100a601082891909006e014801b00e900ae14482931925004e1458024800b000c0108005025e00ac0018021000a04ac097801301e2163c1d68613004500fe0f28b0a803b00740228a2080570014009802b14420eb4092801c8057004c002802101e203242c480931c56012c84f80cd208d004e00380050d82008400980d1018e000c010812b19723b8c1468ed5071a012c51090470ae6055c01580d503d6027c0cc4017807e005a004c097001104a601f81de82472474004412183520022066c0cd001103160628008811300fc044411b807e048a030c03f00c102fe05f8008822f04fc0044115807e25c2089c03f10cd044641a8008821f00fc7f1410d807e4002085c9230011042601f8f22820f00fc2fd4103807e0a3a07fc03f1c3903ee01f8c0081eb408c00440f385760022078c839001103be01f86b081db00fc86040e9807e435a073d1ef0011039601f883281b30c7400440d78d5e0022068c6a90011032e36a800881931a9400440c78d460022061c691001102f6347800881771a3400440b9807e299a05ac03f156102ce01f8aa6816300fc47e40ad807e0b8a055c03f06a9029e01f8a2c814b00fc55a40a38b960022050c03f1391027e01f82dc813b1ab4004409b8d6a002204cc6b30011024601f89dc811f00fc4ec408b807e29a202bc03f14d5011e01f8ab8808300fc55e4037807e2aea009c6ab001100160018009004235b406480471ac20a346108d33122635040c890ef017601b4002831d21e2354c02b8b7d16fe01046a7829f0116351c01b824b026609b40f18013052e05243a682390425022e2c890ae8083002487780a90082029412385cb237d011e01f8d6d011a3084023808b000633a46a3800704a2219c6a940478006002401f8d6d0b5e353c2e58597011a30841248d6f071a2df45bf83b31a7e0eb40238d4707f20014126801324e6354c3a982dd0e0a09ac409408d80120e3487780ab1e32172c001863e81170024064828d1e32358202cc24300b10216029893280ef014c47940758ac2067a02ec03f00b901c68308008806b014c48540218012133c004803f006a1a3449186b30d821b14038806d004223c4004803f006a248c038868d0d661b0436280211c5a01b44968eb305ba3e0c1568287000627d2010c021043501c60018009006a3cd47598c97051a3a942d7800104923ae4491859719d241c47168179008e49cc68a8fa70dee337a01ac00900e2000c8b980751d6e3c6467480ab016a110c34785510d860a841548077090203dc01a4077801200fc2a886c50d861b04436838d052a3d3c20e9047075a210c04481b880eb01c487780ab1e3101ce222863080e33acc752828d192e01b4759828d192e34548778eb721e239ec5ea8bd918e2174475c812d026647840004023807e086c03e812305ba023403d4007800e01c2005c5fd194d001e003896b0046041400589a7050e02f413089b2800f002401f868f12d6008c082815d090e19f44bf800b134e256c039812305ba001c4d78e8516f215c4049402391f20cd400589a700ee23e4042896b0cfa008c4d985f5050e0a2c05e837501fa06bc0c2803b0445008e03b88f9010a002c4d3896b0116008c11482191325008e4b589af0bfa008c0fe8582804700fc03b85fd043a002c4d3896b0bf6264c22983f70ef201d4011408b92b600fc4bf896b0cfa002c4d386010ffa20341458ef2810b002434786b91d0a0cd411180ed013e099c52781b2810300fc10d807d02460b745cc407b807e086c03e812305ba389203bc07b00ee23e203dc03f12d6041436886cd0016269c4bf828700f6264c0b686b9242604843e2895b0ef603c203dc28703e61d647bf853880ef002c4d385090486264c2ff803a8033133c004400b810226bc03d899300321ae411d896b001601da00cc009003201ec4c98081135e180c36a896b00ee140c0b3807d0b05006604089af00f6264c4b5807700323dec4cd4019801202044d7807b132625ac03b89b308be22b4224850b003209ba040c07100121b5403f80c5136201ec4c985ff0102) (ReplayFast.packedGroup 6 0x162483a830f18fe02941468dab1ccd009e00180070002009c0078019020616741308040804f003c01a8056802717fc653400f805200d4007891b001e00040038029006209844a3400f802e00640008007006a003c19d8229221a009c07a87cf04861ae41168011001a19f4017800308c200940098ae3050e39ba013c0190002001c007867d002e0b4c11480351502009c0178a9f0d720162007c035001d00a600b80190002001c0ae867d05a600a43c4880d1c02019c013802d15f601e4034402d84c20002013c5f5004d00a6001815d122e014a007c0070002006c0228a9a8003001c000800f005200d40288018801f000c00c80290002080c029810505fa1ddc3b2800f04063bb2007c019000200d448a8056800300d400180290092006400080b1020a00b4008800f013e0284116859d011e15c4886809302363522000c029120e00d408d89d5000600a40248019020a00b4008800f045a421c6118777035e1d740188255142e017c2b88093000100b600d8a10805300d400b809f000e006c00c867d023600a401689d5012208b4715910d13e62ea4017402d802e001c00c801b0052046c04f867d122a18040138a9f1c5618240278a81006603045e340299422245454d4017802e004200dc0190086001a00cc0070032004401c80a314bd00662cb91e10022003405382d300360064726822d006a289a00cc019002200342cb801b01da39dc086811300220034274805d01b605fa00cc011001a029c169802914aa032c2cb801b0032186452e8a63010645cc8f0802d055602b4074810f08a2102c2b1402d9c9a166c7464029807200d40088017001a149c053801b05a60a2c2258a27121e08b4715910d02f900762e880108037000c25b80a7005a00440078039014600a404f8a49138e297c00d867b0c0229540908a27045a00c45318609010644340048ba922da00744878cfd1a42352201cc01914b900b6008801914ba029c0518a5f006a289c018826114c5006e001828714910066053801b00520044006858100f601f44e3820105120062013c6b70c32204200dc0030022005c2c080a7149217f400d890f00aa375c52a8a630666002c11d821c8037004400b81a700060eb200cd2370dc6013200ac00b00c90046008801514c608240018011000e029c00a8a630bea00d45138a490cf600c452f8b3f0032031436092ef03fa385408f89c6802b067413080268023006c01f80150022001c01a802d013e3f847ec8039176e09847454039802a048c01e402d800e0b4c5e7401b802a004435b819d0081005600880810d6e194400380df007100460018007002a00442de8b0a8023001c2de805b000e01c400a802d0022001401f8161164a011c50882d3215a3384612833d198a250c00d91832222012a02dc00700e2005401f867d03fa01f41058b25008e0b4c6128943009600bc579404b802a011c01f80e3020e331a016c015007e001c013802d0416011c022c03100730984598402d800e08b417491a30eb6094c16990bb008d009e08d802c802b01c405e8045007e006401e8fe1006a091400a82290ae6009a00ac003002a004c2308ee31ce20a1c11f4027800601146e581fd0c2202bc01f801901ae1b143618035007a19f40498cf30ef61af402d802700ea012c07d80390d4d016e001801501aa004c23082611dc60a1c668404b8276000c7b2802700da3ecc86e88fa807b000c308803f0032001c01a80bb000a15bc08b80f303fa0ee41c6891102ae33cc3bb875d0f42005409d805f04ae0254143803c808b01c404f811b00323a64001803f000e0054001828702c227f201fc03f006a3d9c02282610101011601a819d1ecd00fe01a803f0c0217d44ea8261153d00fe01a8071152a19f401a800700ae0a2c5fd403d8006093c05a402d80fa0452015c1650ca61954907402385160304059400180c2000200bc0d10001003e0648000801b027400040058006001400680a3075900160228001000600f400680a301a206bc3a780d9004600fc0eb826102da1ae401586b9001e001452a81050096005c016404b8bea14ca002c6b905160a1c002880900d5003e0078b5505160a1c1ba404980a62402011c001001a00f409880a301a2027403c8022808b000400680d1034e00fe000803d001a04c4051809d004500f60018001001a0274070803d235e3cc4259403d8002038400680d1007a10dc0fa81d7007e003407085f3007a16a40518e8921fe10dc62a8265039a2b2201fc001023600348db8449014606bc10d803f00020034070803d086e07d479880a301a2389c15c841310c2388406e82a109b236fc0d18173052900fe40b80ee807b00040068f31013a12ca006c001026a003201cc1a50155003605d80d7019600e401a800d01fe03ec130862f007a02ec06b80cb006a00e4886800d01f603fc07286c50d8218bc0fb85c1025215ec069829b0dbe072a01ec0bb1fc215bc8d5400d800200e405d80d70d8a049c361803d0226043c006857b0ade00fc0b88ce7011100fe0c4808716ed00f601a910d0002049c01c80bb01ae1b1401f8171010e07143618e75007a02ec5bb85c4807f00040e280bb01ae1b0c09386c51cea00d4886803d0b8a15bc05d80d70d8a00e4360829b037a339a01ec0bb0aee1c2a01cc0350176035c065803918aa065c21d8437007a)) (q (ReplayFast.packedGroup 4 0x4405180011bda2bdc3bb86f1003d000e002800b0c1e0024007800b000a00440518019000e00045098003004203aa007c00b0a0200141998022801b001400880a30002003a005c035000a0044051800d0032001c33e8001006e003c54e802505a60a1c1458c25128a004c57b846117da00ba002c00b0032001c00286b90ca2020400b80df16b5001600a8027003a001c002800b0032006c33e82d3005e00a403e8a110c020472014c0fd23062bca00ac027000e002c00c801b0cfa00bc0758a11002a2bca013c0190b7a001a00bc01700b1000e001817a8047005c3e74015802e069a009c0171c55003e0018b0c8017003c0018085001600644a1801315e5002e00789430006006c007808500160a1c00a8b248017000c00d800f010a00740038005004606dc00d8019020a00ac3008011001a002c03d8017020a051c01585f302da0462005c017006a0044002800d13a22a5c547825b0a02002c680855d04ea0b9a011c00300360064042810500560b4c008800d1be2308c04f803504c22a5a00dc047001f006489080068003003c00d8047006a005c00080271e12000c003800f0002009c1148023017202d42ff8503048600ec0454023802e000c008800d0452184419d80b50b2e0bfc116910d01ea3c240118461048639bc14380b30b22) (q (ReplayFast.packedGroup 1 0x44051800b000e03d40068019194e2512003c0090006001400880a3000227b40038a12801300d400280110146000454e4007800a0064003800305a6) (ReplayFast.packedGroup 0 0x1400880a3000200dc00280110146000400180070bfe2bda003c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33335 : (runProg 6 (evenMask 217) (s33335,get4 s33335 0) p33335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h63 h64 h75 h76 h84 h85 h90 h93 h98 h100 h107 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33335 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z869,Z5288,Z869,Z869⟩,⟨(R (R Z1949 u34 34) u46 46),Z6718,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7454,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z272,Z4195,Z272,Z272⟩,⟨(R u85 Z1104 85),(R (R Z5463 u63 63) u127 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6814,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7695 u28 28) u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z447,Z4927,Z447,Z447⟩,⟨Z1358,(R (R Z5767 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2388 126),Z6964,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3359⟩,⟨⟨Z693,(R (R Z5127 u84 84) u100 100),Z693,Z693⟩,⟨Z1655,(R Z6190 u75 75),Z1655,Z1655⟩,⟨Z2560,(R Z7195 u75 75),Z2560,Z2560⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z915 u90 90),(R Z5319 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1981 7),Z6743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z7516,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),Z4326,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2220 107),Z6849,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7736 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4987,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5837 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2438 107),Z7018,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3422⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1744 98),Z6383,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2640,(R (R (R Z7255 u28 28) u52 52) u75 75),Z2640,Z2640⟩,Z3656⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z3903 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z964 u84 84),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z6766,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7561,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4551 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1183,(R Z5653 u100 100),Z1183,Z1183⟩,⟨(R (R Z2264 u12 12) u43 43),Z6880,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨(R u126 Z3201 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),Z5043,(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1559,(R Z5961 u75 75),Z1559,Z1559⟩,⟨Z2486,Z7077,Z2486,Z2486⟩,Z3469⟩,⟨⟨(R Z783 u12 12),(R Z5202 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1788,Z6506,Z1788,Z1788⟩,⟨Z2661,Z7313,Z2661,Z2661⟩,Z3712⟩⟩,⟨⟨⟨Z160,(R (R Z4125 u84 84) u90 90),Z160,Z160⟩,⟨(R u93 (R u85 Z1058 85) 93),(R Z5413 u90 90),(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6790,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2951 121),Z7598,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4691 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1232 u120 120),Z5715,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2319 u46 46),(R Z6910 u75 75),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩,⟨⟨Z654,(R (R (R Z5076 u84 84) u90 90) u100 100),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6039,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2505,Z7153,Z2505,Z2505⟩,Z3528⟩,⟨⟨Z811,(R Z5251 u100 100),Z811,Z811⟩,⟨Z1894,Z6634,Z1894,Z1894⟩,⟨(R Z2743 u21 21),Z7406,(R Z2743 u21 21),(R Z2743 u21 21)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z878,(R (R Z5297 u63 63) u127 127),Z878,Z878⟩,⟨Z1954,Z6726,Z1954,Z1954⟩,⟨(R u126 Z2803 126),Z7474,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z291,Z4215,Z291,Z291⟩,⟨(R u85 Z1108 85),(R (R Z5472 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6833,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u57 Z3022 57),Z7712,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4937 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1369,Z5775,Z1369,Z1369⟩,⟨(R u126 Z2394 126),(R Z6982 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3376⟩,⟨⟨Z703,(R (R Z5134 u84 84) u100 100),Z703,Z703⟩,⟨Z1659,(R Z6311 u28 28),Z1659,Z1659⟩,⟨(R u98 Z2589 98),(R Z7211 u75 75),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,(R Z5346 u90 90),Z919,Z919⟩,⟨(R u7 Z1990 7),(R Z6748 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7520 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4367 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5604,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2232 107),Z6864,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3115,(R Z7751 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z585 76),(R Z5000 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1485 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2459,Z7027,Z2459,Z2459⟩,Z3428⟩,⟨⟨(R u71 Z745 71),(R Z5178 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1757 98),Z6407,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2645,(R (R Z7276 u52 52) u75 75),Z2645,Z2645⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R (R (R Z5381 u63 63) u90 90) u127 127),Z969,Z969⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,⟨(R u57 Z2938 57),Z7581,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4582,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1191 56),(R Z5665 u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6887,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u126 Z3205 126),Z7787,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z621,(R (R Z5056 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1579 u29 29) u63 63),Z5978,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2490,Z7096,Z2490,Z2490⟩,Z3475⟩,⟨⟨Z788,Z5209,Z788,Z788⟩,⟨(R u107 Z1808 107),Z6517,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,Z7328,Z2665,Z2665⟩,Z3727⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4138 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5436,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6796 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2956 121),Z7614,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4730 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5734,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z6925,Z2332,Z2332⟩,⟨Z3326,(R Z7849 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5086 u84 84) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1638,Z6067,Z1638,Z1638⟩,⟨(R u57 Z2515 57),Z7158,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3534⟩,⟨⟨(R u1 Z825 1),Z5261,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1905,(R Z6666 u52 52),Z1905,Z1905⟩,⟨(R u85 Z2755 85),Z7419,(R u85 Z2755 85),(R u85 Z2755 85)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,(R (R Z5302 u63 63) u127 127),Z885,Z885⟩,⟨(R u98 Z1961 98),Z6732,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u126 Z2816 126),(R Z7484 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4239,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1114,Z5490,Z1114,Z1114⟩,⟨(R u98 Z2164 98),(R Z6839 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z3048 121),(R Z7716 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,(R Z4954 u100 100),Z473,Z473⟩,⟨(R Z1390 u75 75),(R (R Z5788 u63 63) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R Z2423 u43 43),(R Z6990 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3385⟩,⟨⟨(R u7 Z710 7),(R Z5144 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6331,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u98 Z2602 98),(R Z7223 u75 75),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R (R Z5353 u90 90) u100 100),Z935,Z935⟩,⟨(R u7 Z1996 7),(R Z6753 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7529 u28 28) u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4462,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6869,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3119,(R (R Z7757 u28 28) u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5011 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5859 u63 63) u127 127),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7046 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3445⟩,⟨⟨Z761,(R (R (R Z5186 u63 63) u84 84) u127 127),Z761,Z761⟩,⟨(R (R u98 Z1761 98) u100 100),Z6422,(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2651,(R (R Z7285 u52 52) u75 75),Z2651,Z2651⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,(R (R (R Z5396 u63 63) u90 90) u127 127),Z982,Z982⟩,⟨Z2043,Z6779,Z2043,Z2043⟩,⟨(R u57 Z2942 57),(R Z7588 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4646 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1199,(R Z5689 u100 100),Z1199,Z1199⟩,⟨(R u76 Z2281 76),Z6892,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3209 126),Z7823,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u93 Z631 93),(R Z5063 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1590 93),Z6010,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2497,Z7121,Z2497,Z2497⟩,Z3498⟩,⟨⟨(R u76 Z796 76),Z5216,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1827,Z6530,Z1827,Z1827⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7357 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1092,(R Z5446 u100 100),Z1092,Z1092⟩,⟨(R u57 Z2091 57),Z6802,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2963 121),(R Z7625 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4910 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z5741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),(R Z6936 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3335⟩,⟨⟨Z680,(R Z5095 u84 84),Z680,Z680⟩,⟨Z1642,Z6082,Z1642,Z1642⟩,⟨(R u121 Z2538 121),Z7167,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3563⟩,⟨⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u69 69),(R Z6682 u52 52),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2766 u125 125),Z7440,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5312 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1968 98),(R Z6738 u28 28),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2826 56),Z7497,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4291 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1121,Z5497,Z1121,Z1121⟩,⟨(R u98 Z2180 98),(R Z6844 u28 28),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3071,(R Z7728 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z491 u90 90),Z4962,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1426 76),(R (R Z5827 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2429,(R Z6998 u28 28),Z2429,Z2429⟩,Z3412⟩,⟨⟨(R u7 Z719 7),(R Z5155 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z6359,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2630,(R (R Z7246 u52 52) u75 75),Z2630,Z2630⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z942,(R Z5363 u90 90),Z942,Z942⟩,⟨(R u71 Z2012 71),(R Z6759 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u56 Z2894 56),(R Z7550 u52 52),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5642 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R Z6876 u52 52),Z2253,Z2253⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7762 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R Z5035 u63 63) u127 127),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨(R u126 Z1542 126),(R (R Z5871 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7063,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3454⟩,⟨⟨Z778,(R Z5195 u90 90),Z778,Z778⟩,⟨Z1765,(R Z6493 u28 28),Z1765,Z1765⟩,⟨Z2657,Z7300,Z2657,Z2657⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4114,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 (R u85 Z1051 85) 93),(R Z5404 u90 90),(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨(R u56 Z2049 56),Z6786,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z2946 57),(R Z7593 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4670 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1222,Z1222⟩,⟨Z2310,Z6897,Z2310,Z2310⟩,⟨(R u126 Z3306 126),(R Z7828 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z644 93),(R Z5071 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1614,Z6026,Z1614,Z1614⟩,⟨Z2501,(R Z7132 u28 28),Z2501,Z2501⟩,Z3505⟩,⟨⟨Z800,Z5243,Z800,Z800⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6551 u28 28),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2719,Z7378,Z2719,Z2719⟩,Z3741⟩⟩,⟨⟨⟨Z268,(R (R (R Z4186 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨(R (R Z1100 u21 21) u30 30),(R (R (R Z5453 u63 63) u100 100) u127 127),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u121 Z2117 121),Z6809,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5748,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),Z6954,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3352⟩,⟨⟨Z684,(R Z5119 u84 84),Z684,Z684⟩,⟨Z1650,Z6127,Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R Z7181 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3569⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5273,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1924,(R Z6714 u75 75),Z1924,Z1924⟩,⟨(R u62 Z2780 62),(R Z7448 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R (R Z5291 u63 63) u127 127),Z875,Z875⟩,⟨(R (R Z1950 u34 34) u46 46),Z6720,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u62 Z2789 62),Z7469,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z287,Z4202,Z287,Z287⟩,⟨(R u85 Z1105 85),Z5466,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u121 Z2126 121),(R Z6816 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z457,Z4933,Z457,Z457⟩,⟨(R Z1363 u28 28),Z5770,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2390 126),Z6965,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3372⟩,⟨⟨Z695,(R (R Z5128 u84 84) u100 100),Z695,Z695⟩,⟨Z1656,(R Z6206 u75 75),Z1656,Z1656⟩,⟨(R (R Z2581 u34 34) u52 52),(R Z7197 u75 75),(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5320 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u63 63),Z7517,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4327,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5594 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2221 107),Z6852,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3104,(R (R Z7739 u28 28) u52 52),Z3104,Z3104⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4990 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1476 93),Z5839,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u107 Z2440 107),Z7019,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3424⟩,⟨⟨(R u71 Z733 71),(R Z5174 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1746 98),(R Z6394 u52 52),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2642,(R Z7272 u75 75),Z2642,Z2642⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5375 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z6768,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7562 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4562,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1184,(R Z5659 u100 100),Z1184,Z1184⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6884 u75 75),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u126 Z3202 126),Z7776,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5046 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1574 u29 29),(R Z5962 u75 75),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2487,Z7078,Z2487,Z2487⟩,Z3470⟩,⟨⟨(R Z784 u12 12),(R Z5204 u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1790 u43 43),Z6510,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2662,Z7316,Z2662,Z2662⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4127 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 (R u85 Z1060 85) 93),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u93 (R u85 Z1060 85) 93),(R u93 (R u85 Z1060 85) 93)⟩,⟨(R Z2078 u100 100),(R Z6791 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2952 121),Z7601,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4702,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5716 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2320 u46 46),(R Z6912 u75 75),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,(R Z7844 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z657,(R (R Z5077 u84 84) u90 90),Z657,Z657⟩,⟨Z1633,Z6058,Z1633,Z1633⟩,⟨Z2506,Z7154,Z2506,Z2506⟩,Z3530⟩,⟨⟨(R u1 Z814 1),(R Z5254 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R Z6646 u52 52),Z1899,Z1899⟩,⟨(R Z2744 u21 21),(R Z7413 u28 28),(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,Z5298,Z879,Z879⟩,⟨(R u98 Z1955 98),Z6727,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u126 Z2806 126),Z7479,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z293,Z4223,Z293,Z293⟩,⟨(R u85 Z1109 85),Z5481,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z2159 u46 46),Z6834,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3033 57),Z7713,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4942 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1372,(R (R Z5778 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2401,Z6985,Z2401,Z2401⟩,Z3380⟩,⟨⟨Z704,(R (R Z5136 u84 84) u100 100),Z704,Z704⟩,⟨(R u1 Z1672 1),Z6321,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u98 Z2592 98),(R (R Z7217 u28 28) u75 75),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3616⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3864,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z922,(R Z5350 u90 90),Z922,Z922⟩,⟨(R u7 Z1992 7),(R Z6749 u75 75),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7524 u28 28),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4421 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5606,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u107 Z2236 107),Z6865,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3116,(R (R Z7752 u28 28) u52 52),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 (R u85 Z1487 85) 93),(R (R Z5852 u63 63) u127 127),(R u93 (R u85 Z1487 85) 93),(R u93 (R u85 Z1487 85) 93)⟩,⟨Z2461,(R Z7029 u52 52),Z2461,Z2461⟩,Z3430⟩,⟨⟨(R u71 Z746 71),(R Z5179 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1758 98),(R Z6409 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2646,(R Z7278 u75 75),Z2646,Z2646⟩,Z3672⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z3971 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z971,(R Z5390 u90 90),Z971,Z971⟩,⟨(R u56 Z2036 56),Z6775,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2939 57),Z7583,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4585 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1193,(R Z5670 u100 100),Z1193,Z1193⟩,⟨(R u107 Z2274 107),Z6888,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3206 126),(R Z7789 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5057 u84 84) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1580 93),Z5986,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2491,(R Z7097 u28 28),Z2491,Z2491⟩,Z3489⟩,⟨⟨(R u76 Z790 76),(R Z5210 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1814 u100 100),Z6519,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2694,Z7346,Z2694,Z2694⟩,Z3729⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4142 u84 84) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1076,(R (R Z5442 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R Z2082 u100 100) u120 120),Z6799,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2957 121),Z7615,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4731 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1245 57),Z5736,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3327⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1639,Z6074,Z1639,Z1639⟩,⟨(R u57 Z2518 57),Z7163,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨(R u65 Z840 65),Z5262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,Z6674,Z1908,Z1908⟩,⟨Z2757,(R Z7434 u28 28),Z2757,Z2757⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R (R Z5306 u63 63) u127 127),Z887,Z887⟩,⟨(R u98 Z1962 98),Z6733,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u126 Z2818 126),(R Z7491 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4251 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1115,Z5492,Z1115,Z1115⟩,⟨(R u98 Z2171 98),(R Z6841 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7723,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4955,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1391 u75 75),Z5819,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2425 u63 63),(R Z6994 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3386⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6342 u52 52),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u98 Z2605 98),(R Z7241 u75 75),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,(R (R Z5356 u90 90) u100 100),Z938,Z938⟩,⟨(R u7 Z1997 7),(R (R Z6754 u28 28) u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2877 u127 127),Z7532,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4467 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5631 u63 63) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6870,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3120,(R Z7759 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z590 76),Z5015,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5862 u63 63) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7048 u75 75),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3446⟩,⟨⟨Z762,(R (R (R Z5189 u63 63) u84 84) u127 127),Z762,Z762⟩,⟨(R (R u98 Z1762 98) u100 100),Z6431,(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2652,(R Z7287 u75 75),Z2652,Z2652⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4062,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5401 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u56 Z2044 56),Z6780,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2943 57),(R Z7590 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4647 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1200 56),(R Z5691 u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u76 Z2284 76),Z6894,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7824,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z632,(R Z5065 u84 84),Z632,Z632⟩,⟨(R u93 Z1591 93),Z6011,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2498,Z7123,Z2498,Z2498⟩,Z3500⟩,⟨⟨(R u76 Z797 76),Z5218,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1836,(R Z6542 u28 28),Z1836,Z1836⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7359 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1095,(R Z5447 u100 100),Z1095,Z1095⟩,⟨(R u57 Z2093 57),(R Z6804 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7627,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4911 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5742 u63 63) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),Z6939,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3337⟩,⟨⟨Z681,(R Z5097 u84 84),Z681,Z681⟩,⟨Z1643,Z6083,Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z7168 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5267 u63 63) u127 127),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1920 u69 69),Z6686,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2772,(R Z7442 u52 52),Z2772,Z2772⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5315 u90 90) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1969 98),Z6739,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u56 Z2829 56),(R Z7499 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4306 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1128,(R (R Z5498 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2185,(R Z6845 u28 28),Z2185,Z2185⟩,⟨(R (R Z3092 u52 52) u64 64),Z7729,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4965 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1427,(R (R Z5831 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2431,(R (R Z6999 u28 28) u52 52),Z2431,Z2431⟩,Z3413⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R (R Z7250 u28 28) u75 75),Z2632,Z2632⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z5366 u90 90),Z943,Z943⟩,⟨(R u71 Z2013 71),(R Z6760 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7552,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4511 u63 63) u100 100) u127 127),Z334,Z334⟩,⟨(R u71 Z1174 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,Z6877,Z2254,Z2254⟩,⟨(R u62 Z3181 62),(R Z7763 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5036,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u126 Z1546 126),Z5899,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2481,Z7064,Z2481,Z2481⟩,Z3455⟩,⟨⟨(R Z779 u12 12),(R (R Z5196 u90 90) u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1768,(R Z6494 u28 28),Z1768,Z1768⟩,⟨Z2658,Z7302,Z2658,Z2658⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1053 85),(R Z5406 u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z2052,Z6787,Z2052,Z2052⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4671 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5704 u63 63) u100 100) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,Z6898,Z2313,Z2313⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7830 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6029,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2502,(R (R Z7135 u28 28) u52 52),Z2502,Z2502⟩,Z3509⟩,⟨⟨(R u76 Z802 76),Z5245,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1871,(R Z6555 u28 28),Z1871,Z1871⟩,⟨Z2722,(R Z7390 u52 52),Z2722,Z2722⟩,Z3750⟩⟩,⟨⟨⟨Z269,(R (R (R Z4187 u63 63) u84 84) u127 127),Z269,Z269⟩,⟨(R (R Z1101 u21 21) u30 30),Z5457,(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7692 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),Z4922,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1312 u28 28),(R (R Z5749 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2382 126),Z6955,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3353⟩,⟨⟨Z686,(R Z5121 u84 84),Z686,Z686⟩,⟨Z1651,Z6142,Z1651,Z1651⟩,⟨(R u121 Z2548 121),(R Z7183 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5275,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1928,Z6715,Z1928,Z1928⟩,⟨(R u62 Z2781 62),(R Z7449 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z5294,Z876,Z876⟩,⟨(R u98 Z1951 98),(R Z6721 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u62 Z2790 62),Z7470,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z288,Z4211,Z288,Z288⟩,⟨(R u85 Z1106 85),Z5469,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u121 Z2128 121),(R Z6829 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨(R Z1364 u28 28),Z5772,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),Z6966,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3373⟩,⟨⟨Z701,(R (R Z5131 u84 84) u100 100),Z701,Z701⟩,⟨Z1657,(R (R Z6226 u52 52) u75 75),Z1657,Z1657⟩,⟨(R Z2582 u52 52),(R Z7208 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5323 u90 90),Z917,Z917⟩,⟨(R u7 Z1986 7),Z6745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2863,Z7518,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2223 107),(R Z6854 u52 52),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3106,(R Z7749 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z583 76),(R Z4995 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 (R u85 Z1481 85) 93),(R (R Z5842 u63 63) u127 127),(R u93 (R u85 Z1481 85) 93),(R u93 (R u85 Z1481 85) 93)⟩,⟨(R Z2451 u127 127),(R Z7020 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3425⟩,⟨⟨(R u71 Z739 71),(R Z5176 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1755 98),Z6398,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2643,(R Z7273 u75 75),Z2643,Z2643⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3923,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R Z5376 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6769 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2935 57),Z7563,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1187,(R Z5661 u100 100),Z1187,Z1187⟩,⟨(R u107 Z2269 107),Z6885,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3203 126),Z7777,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R (R Z5050 u63 63) u127 127),Z599,Z599⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5963 u75 75),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2488,Z7088,Z2488,Z2488⟩,Z3471⟩,⟨⟨(R u76 Z785 76),(R Z5206 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1791 u43 43),Z6514,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2663,(R Z7322 u28 28),Z2663,Z2663⟩,Z3715⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4129 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 (R u85 Z1064 85) 93),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6792,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2953 121),Z7612,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z386,(R (R Z4707 u63 63) u127 127),Z386,Z386⟩,⟨(R (R Z1234 u84 84) u120 120),Z5728,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2323,(R Z6913 u75 75),Z2323,Z2323⟩,⟨Z3322,Z7845,Z3322,Z3322⟩⟩,⟨⟨Z663,(R (R Z5078 u84 84) u90 90),Z663,Z663⟩,⟨Z1634,Z6059,Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z7155,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1900,Z6650,Z1900,Z1900⟩,⟨Z2746,Z7416,Z2746,Z2746⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z880,Z5299,Z880,Z880⟩,⟨(R u98 Z1956 98),(R Z6729 u52 52),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u126 Z2807 126),(R Z7481 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z294 u69 69),Z4226,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1112 85),(R (R Z5487 u63 63) u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6835,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u121 Z3046 121),Z7714,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4950 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,(R (R Z5782 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2403,Z6987,Z2403,Z2403⟩,Z3382⟩,⟨⟨Z705,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z705,Z705⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6322,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u98 Z2596 98),(R Z7220 u75 75),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z926,(R (R (R Z5351 u63 63) u90 90) u127 127),Z926,Z926⟩,⟨(R u7 Z1993 7),(R Z6750 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2874 u120 120),(R Z7526 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4430,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6866,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨Z3117,(R Z7754 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z587 76),Z5008,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 (R u85 Z1490 85) 93),(R (R Z5856 u63 63) u127 127),(R u93 (R u85 Z1490 85) 93),(R u93 (R u85 Z1490 85) 93)⟩,⟨Z2463,Z7031,Z2463,Z2463⟩,Z3441⟩,⟨⟨(R u71 Z751 71),(R Z5181 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u98 Z1759 98) u100 100),(R Z6410 u28 28),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2647,(R Z7283 u75 75),Z2647,Z2647⟩,Z3675⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4050 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z973,(R Z5393 u90 90),Z973,Z973⟩,⟨Z2041,(R Z6777 u52 52),Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z7584,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4586 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1195 56),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6890,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u126 Z3207 126),(R Z7792 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z628 93),(R Z5058 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1581 93),(R Z5990 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2493,Z7100,Z2493,Z2493⟩,Z3491⟩,⟨⟨(R u76 Z791 76),Z5211,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1823,(R Z6526 u52 52),Z1823,Z1823⟩,⟨(R (R Z2713 u100 100) u120 120),Z7349,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3732⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4146 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1088,(R Z5443 u100 100),Z1088,Z1088⟩,⟨Z2083,Z6800,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7616 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4905 u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5737 u63 63) u127 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,Z6927,Z2336,Z2336⟩,Z3328⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5090 u84 84) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1640,Z6075,Z1640,Z1640⟩,⟨(R u57 Z2521 57),(R Z7165 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3547⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5263,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1911,Z6675,Z1911,Z1911⟩,⟨(R u85 Z2761 85),Z7437,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5308,Z897,Z897⟩,⟨(R u98 Z1963 98),Z6735,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2821 u120 120),Z7494,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4275 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1116,(R (R Z5493 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u98 Z2173 98),(R Z6842 u28 28),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u121 Z3059 121),(R Z7725 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4958,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1392 u75 75),(R (R Z5822 u63 63) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6996 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3388⟩,⟨⟨(R u7 Z714 7),(R Z5151 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z6350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z7243 u75 75),Z2608,Z2608⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R Z5361 u90 90) u100 100),Z940,Z940⟩,⟨(R u71 Z2007 71),(R Z6757 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u56 Z2881 56),Z7547,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4474 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5634,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6872 u52 52),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3121,(R Z7760 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5020 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5865 u63 63) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7058 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3451⟩,⟨⟨Z773,(R (R (R Z5192 u63 63) u84 84) u127 127),Z773,Z773⟩,⟨(R u98 Z1763 98),(R Z6442 u52 52),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2655,(R (R Z7288 u52 52) u75 75),Z2655,Z2655⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4094,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u56 Z2047 56),Z6782,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2944 57),(R Z7591 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4659,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1203,Z1203⟩,⟨(R u76 Z2287 76),Z6895,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3302 126),(R Z7825 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z5067 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1604 u127 127),Z6014,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2499,(R Z7126 u52 52),Z2499,Z2499⟩,Z3501⟩,⟨⟨Z798,(R (R Z5221 u63 63) u127 127),Z798,Z798⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6549 u28 28),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z7360 u28 28) u52 52),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3738⟩⟩,⟨⟨⟨Z247,(R Z4170 u84 84),Z247,Z247⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5450 u100 100),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6807,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2965,(R Z7628 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z422 65),(R Z4914 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5743,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),Z6941,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3339⟩,⟨⟨Z682,(R Z5098 u84 84),Z682,Z682⟩,⟨Z1646,(R Z6094 u52 52),Z1646,Z1646⟩,⟨(R u121 Z2542 121),(R Z7170 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3566⟩,⟨⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1921 u69 69),(R Z6710 u52 52),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7446 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R Z5316 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1974,Z6741,Z1974,Z1974⟩,⟨(R u56 Z2831 56),(R Z7512 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R (R Z5502 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u107 Z2216 107),(R (R Z6846 u28 28) u52 52),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7732 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4980,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u76 Z1430 76),Z5833,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u107 Z2432 107),Z7016,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3415⟩,⟨⟨(R u7 Z722 7),(R Z5165 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R (R Z7252 u28 28) u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,(R Z5369 u90 90),Z958,Z958⟩,⟨(R u71 Z2016 71),(R (R Z6762 u52 52) u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7557,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4526,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R (R Z5649 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,Z6878,Z2256,Z2256⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7764 u28 28) u52 52),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5038,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1553,(R Z5947 u52 52),Z1553,Z1553⟩,⟨Z2482,(R Z7072 u28 28),Z2482,Z2482⟩,Z3456⟩,⟨⟨(R Z780 u12 12),(R Z5197 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1771,(R Z6495 u28 28),Z1771,Z1771⟩,⟨Z2659,Z7303,Z2659,Z2659⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4122 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 (R u85 Z1054 85) 93),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨Z2058,Z6788,Z2058,Z2058⟩,⟨(R u57 Z2948 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4679,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5707 u63 63) u100 100) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R Z6899 u52 52),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3317,Z7834,Z3317,Z3317⟩⟩,⟨⟨Z652,(R (R Z5073 u84 84) u90 90),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6030,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2503,Z7138,Z2503,Z2503⟩,Z3512⟩,⟨⟨(R u76 Z803 76),(R (R Z5246 u63 63) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,(R (R Z6562 u28 28) u52 52),Z1879,Z1879⟩,⟨Z2740,(R Z7393 u52 52),Z2740,Z2740⟩,Z3753⟩⟩,⟨⟨⟨Z270,(R Z4191 u90 90),Z270,Z270⟩,⟨(R Z1102 u30 30),Z5458,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6812,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7693 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,Z4924,Z440,Z440⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5752 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z6960,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3355⟩,⟨⟨Z689,(R Z5125 u84 84),Z689,Z689⟩,⟨Z1652,Z6149,Z1652,Z1652⟩,⟨(R u121 Z2550 121),(R Z7184 u75 75),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩,⟨⟨Z864,(R (R Z5276 u63 63) u127 127),Z864,Z864⟩,⟨(R (R Z1945 u34 34) u46 46),Z6716,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7450 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z5296,Z877,Z877⟩,⟨Z1952,Z6724,Z1952,Z1952⟩,⟨(R u62 Z2792 62),(R Z7472 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z290,Z4214,Z290,Z290⟩,⟨(R u85 Z1107 85),Z5471,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z2136,Z6832,Z2136,Z2136⟩,⟨(R u57 Z3020 57),(R Z7703 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,(R (R Z4936 u63 63) u127 127),Z460,Z460⟩,⟨(R Z1365 u28 28),(R (R Z5773 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2393 126),Z6967,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3375⟩,⟨⟨Z702,(R (R Z5133 u84 84) u100 100),Z702,Z702⟩,⟨Z1658,Z6266,Z1658,Z1658⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z7210 u75 75),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z918,(R (R (R Z5326 u63 63) u90 90) u127 127),Z918,Z918⟩,⟨(R u7 Z1987 7),(R Z6746 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2864,Z7519,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z320 71),Z4355,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),Z5601,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),Z6863,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3114,(R Z7750 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z584 76),(R Z4996 u100 100),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 (R u85 Z1484 85) 93),(R (R Z5846 u63 63) u127 127),(R u93 (R u85 Z1484 85) 93),(R u93 (R u85 Z1484 85) 93)⟩,⟨Z2454,Z7023,Z2454,Z2454⟩,Z3427⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1756 98),Z6406,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2644,(R Z7274 u75 75),Z2644,Z2644⟩,Z3665⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3931,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z968 u84 84),(R Z5380 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z6772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2936 57),(R Z7578 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4575,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1189 56),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u107 Z2271 107),Z6886,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3204 126),(R Z7780 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5053 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1578 u63 63),Z5974,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2489,Z7090,Z2489,Z2489⟩,Z3472⟩,⟨⟨Z787,(R (R (R Z5207 u63 63) u90 90) u127 127),Z787,Z787⟩,⟨(R u107 Z1805 107),Z6515,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2664,Z7325,Z2664,Z2664⟩,Z3725⟩⟩,⟨⟨⟨Z164,(R Z4131 u84 84),Z164,Z164⟩,⟨(R u93 (R u85 Z1067 85) 93),Z5432,(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨(R Z2080 u120 120),Z6795,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2955 121),Z7613,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R (R Z4719 u63 63) u127 127),Z387,Z387⟩,⟨Z1235,(R (R Z5731 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2325,(R Z6922 u28 28),Z2325,Z2325⟩,⟨Z3323,(R Z7848 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5081 u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1637,(R Z6063 u28 28),Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z7156 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3533⟩,⟨⟨(R u1 Z821 1),Z5258,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1902,Z6654,Z1902,Z1902⟩,⟨(R u85 Z2749 85),Z7418,(R u85 Z2749 85),(R u85 Z2749 85)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5301,Z882,Z882⟩,⟨(R u98 Z1957 98),(R Z6731 u75 75),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u126 Z2815 126),Z7483,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z295 u69 69),Z4231,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1113,Z5488,Z1113,Z1113⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6837 u52 52),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7715,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1388 u75 75),(R (R Z5785 u63 63) u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2405,Z6988,Z2405,Z2405⟩,Z3384⟩,⟨⟨(R u7 Z707 7),(R Z5141 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6323,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u98 Z2598 98),(R Z7222 u75 75),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,(R (R Z5352 u90 90) u100 100),Z928,Z928⟩,⟨(R u7 Z1995 7),(R Z6751 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7527 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4442,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z5613,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R Z6867 u52 52),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨Z3118,(R Z7756 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u76 Z588 76),Z5010,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5858,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2472,(R Z7032 u52 52),Z2472,Z2472⟩,Z3443⟩,⟨⟨Z758,(R (R (R Z5182 u63 63) u84 84) u127 127),Z758,Z758⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z6411 u28 28),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2649,(R Z7284 u75 75),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨Z976,(R Z5395 u90 90),Z976,Z976⟩,⟨(R u56 Z2042 56),Z6778,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2941 57),(R Z7586 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4587 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1197 56),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z6891 u28 28),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u126 Z3208 126),(R Z7821 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z629,(R Z5060 u84 84),Z629,Z629⟩,⟨(R u93 Z1582 93),Z6002,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2495,Z7102,Z2495,Z2495⟩,Z3495⟩,⟨⟨(R u76 Z795 76),Z5215,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1825,(R Z6527 u52 52),Z1825,Z1825⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7355 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4147 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1089,(R Z5444 u100 100),Z1089,Z1089⟩,⟨(R u57 Z2089 57),Z6801,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z7623,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4906 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5739,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z6928,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3333⟩,⟨⟨Z679,(R Z5091 u84 84),Z679,Z679⟩,⟨Z1641,Z6081,Z1641,Z1641⟩,⟨(R u121 Z2535 121),Z7166,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩,⟨⟨(R u65 Z845 65),Z5264,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1914,Z6679,Z1914,Z1914⟩,⟨(R u85 Z2764 85),Z7439,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R Z5309 u63 63) u127 127),Z909,Z909⟩,⟨Z1966,Z6737,Z1966,Z1966⟩,⟨Z2825,Z7496,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),(R Z4286 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5495,Z1118,Z1118⟩,⟨(R u98 Z2177 98),(R Z6843 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7727,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4959,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1393 u75 75),Z5824,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2428 107),(R Z6997 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),(R Z5153 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z7244 u75 75),Z2613,Z2613⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z941,Z941⟩,⟨(R u71 Z2010 71),(R Z6758 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u56 Z2888 56),Z7548,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4509 u63 63) u100 100) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5637 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2242,Z6874,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7761 u28 28) u52 52),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z592 76),Z5032,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1541 126),(R (R Z5868 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2479 u64 64),Z7061,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3452⟩,⟨⟨Z774,(R Z5193 u90 90),Z774,Z774⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z6443 u52 52),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2656,(R Z7297 u28 28),Z2656,Z2656⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5403 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2048,(R Z6783 u28 28),Z2048,Z2048⟩,⟨(R u57 Z2945 57),(R Z7592 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4666,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1210,Z1210⟩,⟨Z2295,Z6896,Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z7827,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z641 93),(R Z5069 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,(R Z6022 u52 52),Z1606,Z1606⟩,⟨Z2500,(R Z7130 u28 28),Z2500,Z2500⟩,Z3503⟩,⟨⟨Z799,Z5241,Z799,Z799⟩,⟨(R (R Z1842 u34 34) u52 52),(R Z6550 u28 28),(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7377,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨Z267,(R Z4182 u84 84),Z267,Z267⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z5452 u100 100),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u121 Z2115 121),(R Z6808 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7629,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4917 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5746 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z6942,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3351⟩,⟨⟨Z683,(R (R (R Z5101 u63 63) u84 84) u127 127),Z683,Z683⟩,⟨Z1649,Z6099,Z1649,Z1649⟩,⟨(R u121 Z2544 121),(R (R Z7178 u28 28) u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3568⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u69 69),Z6713,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u62 Z2777 62),(R Z7447 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5317 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨(R u56 Z2832 56),Z7515,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4325,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2217 107),(R Z6847 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7734 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4984,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u76 Z1439 76),(R (R Z5834 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u107 Z2434 107),Z7017,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3418⟩,⟨⟨(R u7 Z723 7),(R Z5168 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1743 98),Z6382,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2637 u52 52),(R (R Z7254 u28 28) u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z961,(R Z5371 u90 90),Z961,Z961⟩,⟨(R u71 Z2018 71),Z6764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7559 u52 52),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4539,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5652 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2259,(R Z6879 u52 52),Z2259,Z2259⟩,⟨(R u126 Z3200 126),(R (R Z7766 u28 28) u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R Z5041 u63 63) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1558,Z5958,Z1558,Z1558⟩,⟨Z2485,Z7075,Z2485,Z2485⟩,Z3458⟩,⟨⟨Z782,(R Z5201 u90 90),Z782,Z782⟩,⟨(R Z1787 u43 43),Z6498,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2660,Z7309,Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨Z141,(R Z4123 u84 84),Z141,Z141⟩,⟨(R u85 Z1056 85),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2071,Z6789,Z2071,Z2071⟩,⟨(R u121 Z2949 121),(R Z7596 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4689 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5713,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2318 u46 46),Z6900,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3318,(R Z7835 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z653,(R (R Z5075 u84 84) u90 90),Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),Z6031,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2504,Z7152,Z2504,Z2504⟩,Z3515⟩,⟨⟨Z808,(R Z5247 u100 100),Z808,Z808⟩,⟨Z1893,(R Z6594 u52 52),Z1893,Z1893⟩,⟨(R Z2741 u21 21),Z7404,(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3754⟩⟩,⟨⟨⟨Z271,Z4194,Z271,Z271⟩,⟨(R u85 Z1103 85),Z5460,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6813,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z446,Z4926,Z446,Z446⟩,⟨Z1341,Z5764,Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R Z6961 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3357⟩,⟨⟨Z692,(R (R (R Z5126 u63 63) u84 84) u127 127),Z692,Z692⟩,⟨Z1653,Z6151,Z1653,Z1653⟩,⟨(R u121 Z2551 121),(R (R Z7186 u52 52) u75 75),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3579⟩,⟨⟨Z866,Z5285,Z866,Z866⟩,⟨(R Z1948 u46 46),Z6717,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z7451 u28 28) u52 52),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33335 ok33335)
