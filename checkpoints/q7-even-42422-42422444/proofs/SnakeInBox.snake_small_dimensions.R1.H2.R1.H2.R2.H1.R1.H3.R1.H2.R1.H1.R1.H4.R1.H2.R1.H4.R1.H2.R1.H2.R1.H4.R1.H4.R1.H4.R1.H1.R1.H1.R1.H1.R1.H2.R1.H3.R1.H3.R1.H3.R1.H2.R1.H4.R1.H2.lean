import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s26047 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008908580441292858) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 9371972920119112007752) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458688525) (lf 828753600833699860) (lf 51132458688525) (lf 51132458688525)) (lf 2040055)) (node (node (lf 352267) (lf 1117018061242564708) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 134702523547656) (lf 7449600047) (lf 7449600047)) (node (lf 1745049) (lf 6494019617145101828134) (lf 1745049) (lf 1745049)) (lf 3277079)) (node (node (lf 801725406134829203) (lf 819749697295401004) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11585104751532957909018) (lf 7305631303900850290696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457348640) (lf 3490125)) (node (node (lf 10478164982626674442252) (lf 918834386655871030) (lf 10478164982626674442252) (lf 10478164982626674442252)) (node (lf 1613893) (lf 6493920523659648335884) (lf 1613893) (lf 1613893)) (lf 109412288176133265261609002) (lf 100064618266635))) (node (node (node (lf 1335431) (lf 1026930675532202056) (lf 1335431) (lf 1335431)) (node (lf 1333122667527847972) (lf 9150593979034708475980) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1062962225558880396) (lf 738672809240461334) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1007723)) (node (node (lf 253969) (lf 7527046284777389129752) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 90168208719908) (lf 11879686289) (lf 11879686289)) (node (lf 16711753881) (lf 891803992664358950) (lf 16711753881) (lf 16711753881)) (lf 3244321)) (node (node (lf 10256524826167014998022) (lf 900814490588217388) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1548461) (lf 7231871349203642138632) (lf 1548461) (lf 1548461)) (lf 57731139018789) (lf 3342687)) (node (node (lf 10805829787) (lf 7527172404258653405242) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 6272613637970259607564) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 1026904286984699928))) (node (node (node (lf 4630618117) (lf 1117004865827602443) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 9371954912317672259668) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 738678306798600224) (lf 16040714443) (lf 16040714443)) (lf 14093884496544902398014)) (node (node (lf 1433735) (lf 8486340027006813945880) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 6272523563778688778248) (lf 169328146415636) (lf 169328146415636)) (node (lf 761941) (lf 108864000032838) (lf 761941) (lf 761941)) (lf 3391797)) (node (node (lf 18143619751945) (lf 8412724198492798189612) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 792708308187611144) (lf 105015911309471) (lf 105015911309471)) (lf 57731273252903) (lf 3441003)) (node (node (lf 10805780625) (lf 8486511182484352008250) (lf 10805780625) (lf 10805780625)) (node (lf 15503794375) (lf 101164465848332) (lf 15503794375) (lf 15503794375)) (lf 1949872) (lf 954857688331354156))) (node (node (node (lf 581639) (lf 1144030862913814612) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 9150621011627589025888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832804037) (lf 8781397866791225835556) (lf 14832804037) (lf 14832804037)) (lf 3178761)) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 828744803935240200) (lf 135802505322647) (lf 135802505322647)) (lf 17114603743) (lf 3350935)) (node (node (lf 10805780617) (lf 7822257256844736544822) (lf 10805780617) (lf 10805780617)) (node (lf 104466222612640) (lf 7453376393276635529224) (lf 104466222612640) (lf 104466222612640)) (lf 1108016365720617126) (lf 3539321)) (node (node (lf 1351717) (lf 9150503904843137646664) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 6051252713483388846100) (lf 13490512069) (lf 13490512069)) (lf 2023651) (lf 954863185621057590)))) (node (node (node (node (lf 286731) (lf 1035930178205564986) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 1117002666804592712) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132727140365) (lf 882806691967041556) (lf 51132727140365) (lf 51132727140365)) (lf 17114783927)) (node (node (lf 1400971) (lf 1117019160485757030) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1103472078591655956) (lf 16040468655) (lf 16040468655)) (node (lf 2040009) (lf 792724799251415078) (lf 2040009) (lf 2040009)) (lf 3490073)) (node (node (lf 5704458261) (lf 7527109346167288709164) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559963) (lf 6125057697579801018376) (lf 105016045559963) (lf 105016045559963)) (lf 123709958095008) (lf 3244369)) (node (node (lf 1279072873855746060) (lf 8486457137089800208438) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 55531042086981) (lf 7305577262904345001996) (lf 55531042086981) (lf 55531042086981)) (lf 7315742821) (lf 819738698689216523))) (node (node (node (lf 1597579) (lf 109958276907019) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 9150611993433217990732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 891795196571336726) (lf 1695823) (lf 1695823)) (lf 208915397443676)) (node (node (lf 647199) (lf 9150359763266782461976) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 134701583761450) (lf 1466419) (lf 1466419)) (node (lf 14832722075) (lf 101166479114282) (lf 14832722075) (lf 14832722075)) (lf 3260711)) (node (node (lf 10268893331) (lf 8265060173910305767468) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672815) (lf 8191102041038283653128) (lf 69823216672815) (lf 69823216672815)) (lf 13134550210374361710628) (lf 3514795)) (node (node (lf 10671579287) (lf 8486403096093294919738) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 6125057699778824273932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13503584176538181550126) (lf 83569997447179))) (node (node (node (lf 11074084997) (lf 1008922874092453972) (lf 11074084997) (lf 11074084997)) (node (lf 11068532857727317475340) (lf 9371972926716181774420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 828755800662294560) (lf 53331750412361) (lf 53331750412361)) (lf 140203773386943)) (node (node (lf 1695919) (lf 7527172385566955733016) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 630578719991365640) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810637) (lf 130854232637520) (lf 1810637) (lf 1810637)) (lf 3522869)) (node (node (lf 84122774184073) (lf 9371954890327439704108) (lf 84122774184073) (lf 84122774184073)) (node (lf 140200551833759) (lf 101164197216264) (lf 140200551833759) (lf 140200551833759)) (lf 108203214755541699262988326) (lf 3285391)) (node (node (lf 2617548835) (lf 1026922976736215098) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 909804097522712588) (lf 1646665) (lf 1646665)) (lf 974931) (lf 1026915279751708683))) (node (node (node (lf 1630343) (lf 123154362876000) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 9150621013826612281444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1827015) (lf 765702103586127908) (lf 1827015) (lf 1827015)) (lf 3326217)) (node (node (lf 11879456905) (lf 9150593950447406153752) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 5903651732698609958920) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 140202833862815) (lf 3162439)) (node (node (lf 1269787) (lf 9150422830154240180278) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 8781541966586139164680) (lf 1597507) (lf 1597507)) (lf 7047274597) (lf 3391869)) (node (node (lf 6778363941) (lf 8486457146985404858440) (lf 6778363941) (lf 6778363941)) (node (lf 110514207752328) (lf 828750302298767380) (lf 110514207752328) (lf 110514207752328)) (lf 2040053) (lf 1008906378532012043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994971498381370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 8412670172889455689804) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939107644646129676) (lf 882786897804951572) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2039929)) (node (node (lf 81000834017446539126980612) (lf 136347495776267) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1103472078725873686) (lf 12819226791) (lf 12819226791)) (node (lf 16711950549) (lf 891813892429758502) (lf 16711950549) (lf 16711950549)) (lf 3293467)) (node (node (lf 83572884127876) (lf 837764095804915756) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816351084699) (lf 7010501413119470108680) (lf 102816351084699) (lf 102816351084699)) (lf 7181492323) (lf 3424597)) (node (node (lf 4228128799) (lf 1026920777712959542) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 666609717644263436) (lf 125907571876035) (lf 125907571876035)) (lf 7315693613) (lf 900803497418096664))) (node (node (node (lf 7158066364012550996100) (lf 1008918475777507404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 9371981929517390020684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 7305631313796454940698) (lf 7449747535) (lf 7449747535)) (lf 1941725)) (node (node (lf 1187975) (lf 7822239225953552613400) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 134703328395332) (lf 12550856883) (lf 12550856883)) (node (lf 122060556288154) (lf 7453376415266868084784) (lf 122060556288154) (lf 122060556288154)) (lf 3375405)) (node (node (lf 10671546515) (lf 9150503889449974857772) (lf 10671546515) (lf 10671546515)) (node (lf 12819325103) (lf 828755799051681800) (lf 12819325103) (lf 12819325103)) (lf 1099008066820260036) (lf 3424613)) (node (node (lf 14966579351) (lf 8412634134196832010298) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167501956) (lf 8191093036038052151308) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 17114718415) (lf 819749693805658123))) (node (node (node (lf 13221601413) (lf 1035944471588290644) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577771) (lf 1117009263874359380) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 891800694129475616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 140203706269886)) (node (node (lf 3288473613) (lf 8486403077401597247512) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 6124985639985762959368) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 909835983359918150) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 10805780631) (lf 9371972904725949218860) (lf 10805780631) (lf 10805780631)) (node (lf 12819308721) (lf 7453340364479616499720) (lf 12819308721) (lf 12819308721)) (lf 135805726941383) (lf 3359091)) (node (node (lf 11476967587) (lf 1116994970223198266) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 6124994653782087483412) (lf 57729796874311) (lf 57729796874311)) (lf 1007667) (lf 94567328989228))) (node (node (node (lf 684626317392527492) (lf 1117015862219309152) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719399) (lf 9372063007504822370404) (lf 3288719399) (lf 3288719399)) (node (lf 1630359) (lf 101166076461092) (lf 1630359) (lf 1630359)) (lf 3162383)) (node (node (lf 1543675923) (lf 9150620972045170425880) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 7231817306008113594376) (lf 12416639129) (lf 12416639129)) (lf 17114587343) (lf 3293511)) (node (node (lf 12550660251) (lf 8412616117599299239990) (lf 12550660251) (lf 12550660251)) (node (lf 5570617411) (lf 1071931485487497224) (lf 5570617411) (lf 5570617411)) (lf 66527500738633) (lf 3506557)) (node (node (lf 125355399856260) (lf 8412724213885960978504) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094859710474) (lf 720657311219318804) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 8523817079) (lf 100062672109579)))) (node (node (node (node (lf 1335429) (lf 954873081225707592) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 9371900864724097204300) (lf 3288637449) (lf 3288637449)) (node (lf 121509793800333) (lf 81370840432660) (lf 121509793800333) (lf 121509793800333)) (lf 25233924200)) (node (node (lf 918813498284261508) (lf 1144050653250650123) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719405) (lf 134702523777060) (lf 3288719405) (lf 3288719405)) (node (lf 16711852185) (lf 101166210678822) (lf 16711852185) (lf 16711852185)) (lf 3440925)) (node (node (lf 116558232961156) (lf 7822320301741961707564) (lf 116558232961156) (lf 116558232961156)) (node (lf 846779546229620890) (lf 6272640657369000624136) (lf 846779546229620890) (lf 846779546229620890)) (lf 15504007363) (lf 3211615)) (node (node (lf 6375596059) (lf 9371981917422762115126) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 7010456379322219577356) (lf 117111747322053) (lf 117111747322053)) (lf 1941677) (lf 954846689523597323))) (node (node (node (lf 2483101701) (lf 1035940073541779532) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8412724220483030745172) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 828753601236353050) (lf 7449731143) (lf 7449731143)) (lf 2089087)) (node (node (lf 1302667) (lf 7527109335172172431384) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 134706147213416) (lf 12550824083) (lf 12550824083)) (node (lf 6510321749) (lf 104465953325118) (lf 6510321749) (lf 6510321749)) (lf 3506477)) (node (node (lf 1253401) (lf 8486457131592242069548) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 765686708812726280) (lf 17114325175) (lf 17114325175)) (lf 1099008066820014244) (lf 3359079)) (node (node (lf 6509830169) (lf 8412670162993851039802) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106405347334) (lf 747674510937079820) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16040960177) (lf 900814492534374444))) (node (node (node (lf 1105927) (lf 116557561544788) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1026943867457142880) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456545771588) (lf 828753601907441700) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 3350935)) (node (node (lf 5435957257) (lf 7822338305145354944536) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841255) (lf 7305577260705321746440) (lf 105015642841255) (lf 105015642841255)) (lf 12913288357932668928030) (lf 3506491)) (node (node (lf 101715094446217) (lf 1116987273641803820) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685090977) (lf 7453367386077380771848) (lf 12685090977) (lf 12685090977)) (lf 1108016365720846534) (lf 3424633)) (node (node (lf 12013854883) (lf 8265060189303468556360) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 675621314945531924) (lf 44535120437257) (lf 44535120437257)) (lf 13651140118577370775602) (lf 837769590141796363))) (node (node (node (lf 900803498022609030) (lf 1035953267949748324) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228243499) (lf 1103463281693196296) (lf 4228243499) (lf 4228243499)) (node (lf 135254830006422) (lf 891802893152731172) (lf 135254830006422) (lf 135254830006422)) (lf 3326223)) (node (node (lf 12013707411) (lf 7379517379178834346028) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 693629116385280008) (lf 136351858475160) (lf 136351858475160)) (lf 1843297) (lf 3244363)) (node (node (lf 2214813709) (lf 9371846809433940754486) (lf 2214813709) (lf 2214813709)) (node (lf 15235326147) (lf 5903624713299868942348) (lf 15235326147) (lf 15235326147)) (lf 61030211084331) (lf 3408255)) (node (node (lf 3691307043) (lf 9371954905720602493000) (lf 3691307043) (lf 3691307043)) (node (lf 1679437) (lf 7231862348601457147924) (lf 1679437) (lf 1679437)) (lf 8523800631) (lf 900822189384204346))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 1035937872572366920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132727140421) (lf 747678908983590932) (lf 51132727140421) (lf 51132727140421)) (lf 16712130743)) (node (node (lf 614411) (lf 1144039659006836836) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 134699302060040) (lf 11879702699) (lf 11879702699)) (node (lf 1843401) (lf 828755801064947750) (lf 1843401) (lf 1843401)) (lf 3326231)) (node (node (lf 1220629) (lf 9150404810258172526636) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 720650712538939400) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401323032608) (lf 3539277)) (node (node (lf 1279072873855795220) (lf 9150503894947532996662) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 46734412161093) (lf 828743704692031500) (lf 46734412161093) (lf 46734412161093)) (lf 109412288176133265261412394) (lf 774702707851493400))) (node (node (node (lf 1597575) (lf 1035937874518523976) (lf 1597575) (lf 1597575)) (node (lf 1333122666856742920) (lf 9371954907919625748556) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1062970472097464460) (lf 828753600967917590) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1007675)) (node (node (lf 385035) (lf 7822194189957278826520) (lf 385035) (lf 385035)) (node (lf 1450157) (lf 134702523793446) (lf 1450157) (lf 1450157)) (node (lf 1117015867118911640) (lf 91266445082662) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3277089)) (node (node (lf 10256632912558071889926) (lf 9150485875051465343020) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 7305658325498614562824) (lf 1564735) (lf 1564735)) (lf 59930162274341) (lf 3408225)) (node (node (lf 10805829783) (lf 7822320309438543102010) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 7010483400919983849484) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324327) (lf 1035911486239457304))) (node (node (node (lf 2483200005) (lf 1117004867103031372) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 8486529211176512684116) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 6272640670563140157472) (lf 14966972615) (lf 14966972615)) (lf 140204310388959)) (node (node (lf 1695879) (lf 837753100688637976) (lf 1695879) (lf 1695879)) (node (lf 20669825044) (lf 6493884492663606050824) (lf 20669825044) (lf 20669825044)) (node (lf 761933) (lf 1071965575314260038) (lf 761933) (lf 761933)) (lf 3424565)) (node (node (lf 1261025489527685140) (lf 8486511174787770613804) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 140200551866551) (lf 882806691161735176) (lf 140200551866551) (lf 140200551866551)) (lf 61029808136231) (lf 3457387)) (node (node (lf 15100813465) (lf 1008908578226700346) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 882782498147827724) (lf 15503777987) (lf 15503777987)) (lf 1933488) (lf 1008900883591462956))) (node (node (node (lf 1122439) (lf 1026943869403299936) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 1117015860944126048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14832803989) (lf 6494019616045590200356) (lf 14832803989) (lf 14832803989)) (lf 3211529)) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 135801968320663) (lf 7305586267904576503816) (lf 135801968320663) (lf 135801968320663)) (lf 15101321375) (lf 3547567)) (node (node (lf 12416458905) (lf 8264979114614571089974) (lf 12416458905) (lf 12416458905)) (node (lf 104466222547104) (lf 891787498379329544) (lf 104466222547104) (lf 104466222547104)) (lf 9076870067985174806694) (lf 3187075)) (node (node (lf 368677) (lf 9371864833728054919240) (lf 368677) (lf 368677)) (node (lf 110514274869385) (lf 6125039689778361270292) (lf 110514274869385) (lf 110514274869385)) (lf 2023603) (lf 954863182198259723)))) (node (node (node (node (lf 548875) (lf 102261695397899) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 1144024264971468872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 891813891221798932) (lf 59928820162573) (lf 59928820162573)) (lf 2023655)) (node (node (lf 1663115) (lf 1117019159478976523) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 738671711003901972) (lf 11745452199) (lf 11745452199)) (node (lf 1646745) (lf 792724800862027814) (lf 1646745) (lf 1646745)) (lf 3195163)) (node (node (lf 696341) (lf 7822257251347178405932) (lf 696341) (lf 696341)) (node (lf 105015911276715) (lf 6272631650169745866760) (lf 105015911276715) (lf 105015911276715)) (lf 1859683) (lf 3260753)) (node (node (lf 1302559) (lf 954863183674900534) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 7453151215494289850380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7315742797) (lf 819738704393715736))) (node (node (node (lf 1335443) (lf 1117002667811340360) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 9371972922318135263308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 82470352060438) (lf 5436465227) (lf 5436465227)) (lf 2007277)) (node (node (lf 647215) (lf 6863008534118911098904) (lf 647215) (lf 647215)) (node (lf 450611) (lf 16443179112) (lf 450611) (lf 450611)) (node (lf 14966939803) (lf 909820590197129258) (lf 14966939803) (lf 14966939803)) (lf 3457321)) (node (node (lf 100615985504407) (lf 8412634126500250615852) (lf 100615985504407) (lf 100615985504407)) (node (lf 11732412989545260630046) (lf 747672311913824264) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 13134568224772871192612) (lf 3539297)) (node (node (lf 12819095707) (lf 900822187169611834) (lf 12819095707) (lf 12819095707)) (node (lf 8412634141899923931268) (lf 6272631652368769122316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718439) (lf 1116976279532273688))) (node (node (node (lf 13221568645) (lf 1026937272333533268) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786243596) (lf 1035944469642133588) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 101165808025632) (lf 53331750395977) (lf 53331750395977)) (lf 140204243271902)) (node (node (lf 7600842271574581133446) (lf 7822320290746845429784) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65424633159703) (lf 630578721601978376) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 7305793463174249873470) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 101715094462613) (lf 8486529189186280128556) (lf 101715094462613) (lf 101715094462613)) (node (lf 9371806279240076607646) (lf 101164197412872) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 131407143526599) (lf 3309935)) (node (node (lf 2885984291) (lf 9150611983537613340730) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 76972793921548) (lf 44535120453701) (lf 44535120453701)) (lf 974899) (lf 1035922479140667403))) (node (node (node (lf 1122313) (lf 123154631311456) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 9371981942711529554020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2023647) (lf 828759099465662500) (lf 2023647) (lf 2023647)) (lf 3178765)) (node (node (lf 11879587985) (lf 8486529178191163850776) (lf 11879587985) (lf 11879587985)) (node (lf 9076626847213796245654) (lf 6051225685288554807304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827023) (lf 3211591)) (node (node (lf 3959676955) (lf 7527172402059630149686) (lf 3959676955) (lf 3959676955)) (node (lf 4765294659) (lf 909801896888844296) (lf 4765294659) (lf 4765294659)) (lf 66527500755017) (lf 3416479)) (node (node (lf 94569074278532) (lf 954873079279550536) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 7010483405318030360596) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 1008906381418037302)))) (node (node (node (node (lf 1106053) (lf 918844280247222279) (lf 1106053) (lf 1106053)) (node (lf 3288653833) (lf 8486457149184428113996) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114897932) (lf 891794095449096212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 206716307161192)) (node (node (lf 95117487743109) (lf 136348770959466) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 134700241584150) (lf 16040452263) (lf 16040452263)) (node (lf 15101239449) (lf 909828290939273254) (lf 15101239449) (lf 15101239449)) (lf 3326235)) (node (node (lf 954846693886673028) (lf 9150422824656682041388) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844221098) (lf 7305649318299359805448) (lf 855787295844221098) (lf 855787295844221098)) (lf 15504023779) (lf 3490133)) (node (node (lf 6375612447) (lf 9150611981338590085174) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 8781316788803793485836) (lf 117111747289283) (lf 117111747289283)) (lf 7315497005) (lf 918817895927611416))) (node (node (node (lf 1089541) (lf 1008918473160097803) (lf 1089541) (lf 1089541)) (node (lf 837765199746654346) (lf 1117004865827848268) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302214727) (lf 7453205266386399789082) (lf 5302214727) (lf 5302214727)) (lf 1941693)) (node (node (lf 1302673) (lf 8412535036313332006936) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 134703328591940) (lf 12282388643) (lf 12282388643)) (node (lf 14765605018) (lf 891809488611885104) (lf 14765605018) (lf 14765605018)) (lf 3391789)) (node (node (lf 12282159251) (lf 9371864818334892130348) (lf 12282159251) (lf 12282159251)) (node (lf 17114325179) (lf 7231889363602151653384) (lf 17114325179) (lf 17114325179)) (lf 1099008066820260004) (lf 3457381)) (node (node (lf 14966841503) (lf 918836585679126586) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 6272640659568023879692) (lf 1630279) (lf 1630279)) (lf 17114718383) (lf 819749699509993516))) (node (node (node (lf 11074183301) (lf 1035944469373550603) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1144030862041235540) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 87967910199328) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1148553160883421374)) (node (node (lf 5435957261) (lf 900803495471939608) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 6493920521460625080328) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 999907975907491910) (lf 69825498701903) (lf 69825498701903)) (lf 3391803)) (node (node (lf 101715094462601) (lf 1035922479409578028) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819308705) (lf 855758701360300040) (lf 12819308705) (lf 12819308705)) (lf 135805726941351) (lf 3252619)) (node (node (lf 12013838499) (lf 1144016568390074426) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 828744804740546580) (lf 44535120453641) (lf 44535120453641)) (lf 811091) (lf 1116987273641295883))) (node (node (node (lf 7379382255801213173892) (lf 1144037459715145824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 1117019159479009382) (lf 4228259887) (lf 4228259887)) (node (lf 2023575) (lf 855774096133701668) (lf 2023575) (lf 2023575)) (lf 3211535)) (node (node (lf 1812127763) (lf 1116976278525526040) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 7305604282303086018568) (lf 16711622839) (lf 16711622839)) (lf 17114587295) (lf 3342663)) (node (node (lf 12550627475) (lf 8486403093894271664182) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 999873891047030792) (lf 6644359235) (lf 6644359235)) (lf 8121032805) (lf 3539325)) (node (node (lf 1026915284114751620) (lf 8486511190180933402696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 6125057704176870785044) (lf 13893214411) (lf 13893214411)) (lf 8121147495) (lf 100064887128118)))) (node (node (node (node (lf 1597573) (lf 954873081494143048) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 8412724216084984234060) (lf 7046832165) (lf 7046832165)) (node (lf 130305886822541) (lf 828750302432985110) (lf 130305886822541) (lf 130305886822541)) (lf 16712130745)) (node (node (lf 7527046280383705464964) (lf 1144050654123114616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 101166076616740) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 16711950537) (lf 1071957877524906022) (lf 16711950537) (lf 16711950537)) (lf 3473693)) (node (node (lf 116558434312324) (lf 8265042159511796252716) (lf 116558434312324) (lf 116558434312324)) (node (lf 855786745484361882) (lf 6494001586253917896712) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504007331) (lf 3244383)) (node (node (lf 4228112407) (lf 1116992771199942710) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 7305604284502109274124) (lf 125907840344261) (lf 125907840344261)) (lf 15906676941) (lf 954846693215076376))) (node (node (node (lf 4630585349) (lf 1035940071326973963) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 8486511196778003169364) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 765696606027989018) (lf 7449862223) (lf 7449862223)) (lf 69826438225983)) (node (node (lf 1433739) (lf 7822257240352062128152) (lf 1433739) (lf 1433739)) (node (lf 837769598262853778) (lf 5460866824533992112136) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510321741) (lf 891820490707484740) (lf 6510321741) (lf 6510321741)) (lf 3522861)) (node (node (lf 18143619768341) (lf 954857686116761644) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325167) (lf 828759097586614280) (lf 17114325167) (lf 17114325167)) (lf 1892455) (lf 3457383)) (node (node (lf 10625756950164884619280) (lf 954865382698156090) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106338197510) (lf 828755799320117260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1949932) (lf 918828887084204043))) (node (node (node (lf 73735) (lf 1117009264881107028) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 9150612004428334268512) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531274456545771540) (lf 7305658340891777351716) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 3514795)) (node (node (lf 3288604689) (lf 8412634115505134338072) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 666607517010395144) (lf 105015642841239) (lf 105015642841239)) (lf 1576329145188204574) (lf 3522875)) (node (node (lf 10268876937) (lf 1144008871808679980) (lf 10268876937) (lf 10268876937)) (node (lf 12685025441) (lf 882780299124572168) (lf 12685025441) (lf 12685025441)) (lf 1108016365720846502) (lf 3449251)) (node (node (lf 15235080355) (lf 8412634141893413404744) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 6272586620770541846548) (lf 57729259970569) (lf 57729259970569)) (lf 2023669) (lf 837769595577647158))) (node (node (node (lf 1138699) (lf 125351439925259) (lf 1138699) (lf 1138699)) (node (lf 7449468971) (lf 1103464381204840456) (lf 7449468971) (lf 7449468971)) (node (lf 1843413) (lf 90166933454884) (lf 1843413) (lf 1843413)) (lf 3162391)) (node (node (lf 10403111059) (lf 7527091331768779194412) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 6272613635771236352008) (lf 1531963) (lf 1531963)) (lf 53332689952801) (lf 3342667)) (node (node (lf 1812111373) (lf 7822338321638029361206) (lf 1812111373) (lf 1812111373)) (node (lf 13624729795) (lf 6051198665889813790732) (lf 13624729795) (lf 13624729795)) (lf 59930564976683) (lf 3473791)) (node (node (lf 3691372583) (lf 8486529204579442917448) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921925) (lf 738671708118220820) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647) (lf 918836587893719098))))) (node (node (node (node (node (lf 548869) (lf 1026922978950807610) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 9150620998433449492552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 828755799856988180) (lf 59928820162629) (lf 59928820162629)) (lf 17114783975)) (node (node (lf 1155211) (lf 126450951569419) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1103463281961631756) (lf 11879702695) (lf 11879702695)) (node (lf 2040033) (lf 828759099599880230) (lf 2040033) (lf 2040033)) (lf 3408153)) (node (node (lf 204821) (lf 9371765739143089799212) (lf 204821) (lf 204821)) (node (lf 11585104749883086422042) (lf 720650714149552136) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15101321377) (lf 3178833)) (node (node (lf 1279072873855795212) (lf 8265096208204882935862) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 55530505183301) (lf 7010429357724455305228) (lf 55530505183301) (lf 55530505183301)) (lf 109412288167125515646877738) (lf 774702701744422923))) (node (node (node (lf 1204363) (lf 1035937872303685643) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8486529206778466173004) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 747680006884605974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007725)) (node (node (lf 385031) (lf 8412490000317058220056) (lf 385031) (lf 385031)) (node (lf 11879686289) (lf 134701315325990) (lf 11879686289) (lf 11879686289)) (node (lf 14967087307) (lf 1071947978162110502) (lf 14967087307) (lf 14967087307)) (lf 3326241)) (node (node (lf 10256632915856673923078) (lf 9371846803936382615596) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638576148527) (lf 7453232278088559411208) (lf 34638576148527) (lf 34638576148527)) (lf 13134568226422340206660) (lf 3440993)) (node (node (lf 12819112095) (lf 8265042167208377647162) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 7305631306099873546252) (lf 125908377182341) (lf 125908377182341)) (lf 69826438291503) (lf 1035911484024225803))) (node (node (node (lf 9463472261) (lf 1144026464867303500) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 1026937270387376212) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 828753601639006240) (lf 16040714439) (lf 16040714439)) (lf 140204310388927)) (node (node (lf 1433759) (lf 9150422813661565763608) (lf 1433759) (lf 1433759)) (node (lf 1499191) (lf 7010393326728413020168) (lf 1499191) (lf 1499191)) (node (lf 1843421) (lf 122058139484240) (lf 1843421) (lf 1843421)) (lf 3473717)) (node (node (lf 1261025489527668744) (lf 1008900881645305900) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200551866527) (lf 891813890416492552) (lf 140200551866527) (lf 140200551866527)) (lf 108203214782563847118798918) (lf 3506539)) (node (node (lf 15100813457) (lf 9150593969139103825978) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 891789697402585100) (lf 15503843527) (lf 15503843527)) (lf 1007735) (lf 1008900880973791243))) (node (node (node (lf 1237127) (lf 1035951068658057312) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1144037459111002208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295802005) (lf 828755800930730020) (lf 14295802005) (lf 14295802005)) (lf 3227913)) (node (node (lf 11879456909) (lf 954846691000483864) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 675614716265152520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17114603743) (lf 3178821)) (node (node (lf 12416393353) (lf 8412553067204515938358) (lf 12416393353) (lf 12416393353)) (node (lf 104465954111648) (lf 8191246156226359771144) (lf 104465954111648) (lf 104465954111648)) (lf 66527500755045) (lf 3219847)) (node (node (lf 6778363941) (lf 8265096218100487585864) (lf 6778363941) (lf 6778363941)) (node (lf 13490512009) (lf 6272613642368306118676) (lf 13490512009) (lf 13490512009)) (lf 1859763) (lf 954863185889493046)))) (node (node (node (node (lf 286739) (lf 102263910383674) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 9372062992111659581512) (lf 3288653861) (lf 3288653861)) (node (lf 100344237589254090412032012) (lf 101165002719252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577781943)) (node (node (lf 1155085) (lf 1117019160754192486) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 134700107366420) (lf 12819226795) (lf 12819226795)) (node (lf 2039961) (lf 855785095410728998) (lf 2039961) (lf 2039961)) (lf 3244315)) (node (node (lf 117108257235091) (lf 8264979109117012951084) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 6493992579054663139336) (lf 105015911276699) (lf 105015911276699)) (lf 6913040483) (lf 3342673)) (node (node (lf 2214846491) (lf 9150539923744552026166) (lf 2214846491) (lf 2214846491)) (node (lf 97926681079912863791333380) (lf 666609716033650700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315742765) (lf 837753097467133963))) (node (node (node (lf 1597587) (lf 1144024265575612488) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1035940071595622476) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 6272613645666841002010) (lf 5436465223) (lf 5436465223)) (lf 2007261)) (node (node (lf 81605370723245044590002182) (lf 7379517368183718068248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 483379) (lf 134702925938750) (lf 483379) (lf 483379)) (node (lf 14899970250) (lf 101166881767472) (lf 14899970250) (lf 14899970250)) (lf 3195179)) (node (node (lf 10671562903) (lf 8486421102795223040044) (lf 10671562903) (lf 10671562903)) (node (lf 96114251522628260181950494) (lf 8781397851398063046664) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 13134568226422339960868) (lf 3375461)) (node (node (lf 14966579355) (lf 9150485882748046737466) (lf 14966579355) (lf 14966579355)) (node (lf 8412670170696942895236) (lf 828752500785184780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911055) (lf 1143997877296545816))) (node (node (node (lf 10000375941) (lf 1026937269984591883) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292645) (lf 9150621005030519259220) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 7305793446681575456800) (lf 53331750363153) (lf 53331750363153)) (lf 140204243271870)) (node (node (lf 1187857) (lf 8265042148516679974936) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 5903624711100845686792) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 891820485338775620) (lf 15101305037) (lf 15101305037)) (lf 3408183)) (node (node (lf 88520954929289) (lf 1026915280154820652) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819341497) (lf 1071957875511640072) (lf 12819341497) (lf 12819341497)) (lf 131407143526567) (lf 3342703)) (node (node (lf 2886000675) (lf 9371972912422530613306) (lf 2886000675) (lf 2886000675)) (node (lf 57729259987013) (lf 5903633724897170210836) (lf 57729259987013) (lf 57729259987013)) (lf 1007715) (lf 1035922481624170540))) (node (node (node (lf 4899151881) (lf 1117015861950873696) (lf 4899151881) (lf 4899151881)) (node (lf 1433647) (lf 1117018059967381604) (lf 1433647) (lf 1433647)) (node (lf 1826967) (lf 7305703376888051138596) (lf 1826967) (lf 1826967)) (lf 3195149)) (node (node (lf 792721505079361672) (lf 9150611964845915668504) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 9076653869361651826838) (lf 6125012661583527231496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2089183) (lf 3227975)) (node (node (lf 3959644179) (lf 7822320307239519846454) (lf 3959644179) (lf 3959644179)) (node (lf 5033730115) (lf 909801898499457032) (lf 5033730115) (lf 5033730115)) (lf 8121032807) (lf 3441021)) (node (node (lf 125355869642914) (lf 9150539933640156676168) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175202411205714526218) (lf 7305631310497920057364) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007253) (lf 1035927978913873974)))) (node (node (node (node (lf 1138821) (lf 918844284206678088) (lf 1138821) (lf 1138821)) (node (lf 7046832167) (lf 954875278302806092) (lf 7046832167) (lf 7046832167)) (node (lf 112713566560397) (lf 891794097059708948) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161192)) (node (node (lf 112711552868493) (lf 139647305891946) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1103472079396962336) (lf 16040583343) (lf 16040583343)) (node (lf 16711852233) (lf 101166210482214) (lf 16711852233) (lf 16711852233)) (lf 3375389)) (node (node (lf 116558434312338) (lf 9371783753541599313964) (lf 116558434312338) (lf 116558434312338)) (node (lf 855787295844221082) (lf 738665111048454152) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369789635) (lf 3539285)) (node (node (lf 2080595991) (lf 9371972910223507357750) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 828744804203675660) (lf 125907840311491) (lf 125907840311491)) (lf 1941733) (lf 918817891967762443))) (node (node (node (lf 872488965) (lf 1008918476045942860) (lf 872488965) (lf 872488965)) (node (lf 837764100167843978) (lf 1144026463994724428) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6375989323) (lf 6272631660065350516762) (lf 6375989323) (lf 6375989323)) (lf 1810621)) (node (node (lf 1433745) (lf 9150404799263056248856) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 134703462613062) (lf 12282388627) (lf 12282388627)) (node (lf 14899822746) (lf 891809490222497840) (lf 14899822746) (lf 14899822746)) (lf 3440941)) (node (node (lf 12282224791) (lf 8265096202707324796972) (lf 12282224791) (lf 12282224791)) (node (lf 12819292335) (lf 7305676339897124077576) (lf 12819292335) (lf 12819292335)) (lf 1099004218327990436) (lf 3506533)) (node (node (lf 8191210140627843104918) (lf 9150503897146556252218) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 828753600296828940) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 140203773452495) (lf 837764092583575563))) (node (node (node (lf 13221666949) (lf 116557293109332) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 9372062998708729348180) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502259728) (lf 6272640672762163413028) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227907)) (node (node (lf 2214731785) (lf 9150485864056349065240) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 828743704423596040) (lf 101717107859607) (lf 101717107859607)) (lf 69825498701855) (lf 3440955)) (node (node (lf 10268893321) (lf 9150620983040286703660) (lf 10268893321) (lf 10268893321)) (node (lf 12819243169) (lf 855758702970912776) (lf 12819243169) (lf 12819243169)) (lf 131407143297191) (lf 3375481)) (node (node (lf 15235063971) (lf 9372062984415078187066) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 7305586274501646270484) (lf 57729259986953) (lf 57729259986953)) (lf 811059) (lf 1116987274916986924))) (node (node (node (lf 900799099506311300) (lf 1144037459983581280) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 1144040757645885542) (lf 7449485359) (lf 7449485359)) (node (lf 16577716423) (lf 882795693897973796) (lf 16577716423) (lf 16577716423)) (lf 3244303)) (node (node (lf 10134659219) (lf 9372062965723380514840) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 7453178234893030866952) (lf 136901614297241) (lf 136901614297241)) (lf 17114587343) (lf 3457353)) (node (node (lf 837756402512576650) (lf 900819988146356278) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 5534689831825006821388) (lf 13356277955) (lf 13356277955)) (lf 7047258185) (lf 3359103)) (node (node (lf 125355869642884) (lf 1008916274808094792) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980291) (lf 6493992585651732906004) (lf 13758980291) (lf 13758980291)) (lf 8121147447) (lf 1116992772206690358)))) (node (node (node (node (lf 1138823) (lf 1008916276754251848) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 8486511192379956658252) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464516) (lf 7305631311597431685142) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136905708437688)) (node (node (lf 918828891648401546) (lf 6862963498122637312024) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702701) (lf 134701180911652) (lf 11879702701) (lf 11879702701)) (node (lf 15101141145) (lf 7305793449980110340134) (lf 15101141145) (lf 15101141145)) (lf 3490077)) (node (node (lf 1237015) (lf 8412616112101741101100) (lf 1237015) (lf 1237015)) (node (lf 1548475) (lf 828753600028393480) (lf 1548475) (lf 1548475)) (lf 1035953273856082082) (lf 3277151)) (node (node (lf 6375596055) (lf 1144014369366818870) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 7453178237092054122508) (lf 125908377215173) (lf 125908377215173)) (lf 15906676909) (lf 1008889888475185176))) (node (node (node (lf 1409392645) (lf 112157300195339) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1008922871877861460) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 891797395594592282) (lf 13893198023) (lf 13893198023)) (lf 14093884496544902529118)) (node (node (lf 1695883) (lf 8264979098121896673304) (lf 1695883) (lf 1695883)) (node (lf 20669939748) (lf 5682227753418909384712) (lf 20669939748) (lf 20669939748)) (node (lf 794717) (lf 107764488405060) (lf 794717) (lf 794717)) (lf 3244337)) (node (node (lf 13745439023113) (lf 9150539918246993887276) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 7305703361494888349704) (lf 17114325151) (lf 17114325151)) (lf 61029942616135) (lf 3359083)) (node (node (lf 10805829785) (lf 9150539925943575281722) (lf 10805829785) (lf 10805829785)) (node (lf 13893181639) (lf 7305703363693911605260) (lf 13893181639) (lf 13893181639)) (lf 15973843120) (lf 954857688062918700))) (node (node (node (lf 188423) (lf 1117009263874179083) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 9371972933313251541088) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200348022960848916) (lf 747687703466000420) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3547567)) (node (node (lf 5436088337) (lf 8486421091800106762264) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 666607518621007880) (lf 100617327796375) (lf 100617327796375)) (lf 1843423) (lf 3277119)) (node (node (lf 12416393365) (lf 9372062976718496792620) (lf 12416393365) (lf 12416393365)) (node (lf 12416589985) (lf 882780300735184904) (lf 12416589985) (lf 12416589985)) (lf 1071983720075411622) (lf 3473785)) (node (node (lf 12013887651) (lf 8486421118188385828936) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 7010456383720266088468) (lf 57729796874249) (lf 57729796874249)) (lf 2007267) (lf 900819990092513334))) (node (node (node (lf 106507) (lf 125353654567012) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1103469878763061256) (lf 4228243495) (lf 4228243495)) (node (lf 1745097) (lf 999889284209819684) (lf 1745097) (lf 1745097)) (lf 3211543)) (node (node (lf 12013723795) (lf 7822239236948668891180) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 6493974564656153624584) (lf 34638576050203) (lf 34638576050203)) (lf 53332555735073) (lf 3391821)) (node (node (lf 6241345549) (lf 8265060179407863906358) (lf 6241345549) (lf 6241345549)) (node (lf 15235342531) (lf 6124985642184786214924) (lf 15235342531) (lf 15235342531)) (lf 61030076604459) (lf 3506559)) (node (node (lf 6912663591) (lf 1026930673317609544) (lf 6912663591) (lf 6912663591)) (node (lf 44535388921869) (lf 738671709728833556) (lf 44535388921869) (lf 44535388921869)) (lf 17114800375) (lf 954865384912748602))))) (node (node (node (node (node (lf 155659) (lf 1035930175722176523) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 9371981927318366765128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 792714905257377812) (lf 44535388872717) (lf 44535388872717)) (lf 2089207)) (node (node (lf 1269899) (lf 126453166194790) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 134699570495500) (lf 12819243183) (lf 12819243183)) (node (lf 1843353) (lf 7305703377987562766374) (lf 1843353) (lf 1843353)) (lf 3424537)) (node (node (lf 5704458261) (lf 7379535393577343860780) (lf 5704458261) (lf 5704458261)) (node (lf 105016045559979) (lf 8781370829800298774536) (lf 105016045559979) (lf 105016045559979)) (lf 15101304993) (lf 3211601)) (node (node (lf 1279072873453092876) (lf 8412670160794827784246) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 55531042054213) (lf 7231790286609372577804) (lf 55531042054213) (lf 55531042054213)) (lf 1941613) (lf 819738704125280280))) (node (node (node (lf 1335435) (lf 1035937874786959432) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 1026932872340865100) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062970472097415308) (lf 7305793441184017317910) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 893021)) (node (node (lf 385055) (lf 774702705905336344) (lf 385055) (lf 385055)) (node (lf 1450129) (lf 134702523826218) (lf 1450129) (lf 1450129)) (node (lf 14967087259) (lf 7305703380186586021930) (lf 14967087259) (lf 14967087259)) (lf 3227943)) (node (node (lf 10256632915856606773254) (lf 7822338316140471222316) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 747672310303211528) (lf 69823216705591) (lf 69823216705591)) (lf 13134568226422340206628) (lf 3490145)) (node (node (lf 14966595743) (lf 8412616119798322495546) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167502018) (lf 7453205258689818394636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13503516619794991923246) (lf 83571944275992))) (node (node (node (lf 10000343173) (lf 1008922873824018516) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786292772) (lf 9150611997831264501844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 747685504442744864) (lf 16040845519) (lf 16040845519)) (lf 140204310257855)) (node (node (lf 1695903) (lf 9371783742546483036184) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 7305541231908302716936) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810645) (lf 12348883024) (lf 1810645) (lf 1810645)) (lf 3506485)) (node (node (lf 88520954929301) (lf 9150593961442522431532) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551833775) (lf 909828288926007304) (lf 140200551833775) (lf 140200551833775)) (lf 108203214782563847118798886) (lf 3539307)) (node (node (lf 1008894837821472912) (lf 9371954898024021098554) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 891789699013197836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974947) (lf 1008900883859898412))) (node (node (node (lf 1368199) (lf 1035951066443415563) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 9372063005305799114848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098999269653250196) (lf 7453250307880231714852) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260681)) (node (node (lf 10805715081) (lf 9150539907251877609496) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 675614717875765256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202833862863) (lf 3195205)) (node (node (lf 6789122479188201341064) (lf 837769593363054646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366442483872) (lf 891787499989942280) (lf 103366442483872) (lf 103366442483872)) (lf 57731273498697) (lf 3375485)) (node (node (lf 827429) (lf 8412670170690432434248) (lf 827429) (lf 827429)) (node (lf 13490495625) (lf 6493974571253223391252) (lf 13490495625) (lf 13490495625)) (lf 135256306630834) (lf 1008906381149601846)))) (node (node (node (node (lf 548883) (lf 1116994970222805003) (lf 548883) (lf 548883)) (node (lf 2617548809) (lf 8265096220299510841420) (lf 2617548809) (lf 2617548809)) (node (lf 100344827939109294114947084) (lf 7305793440084505690132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023607)) (node (node (lf 5167751181) (lf 1144040757645852683) (lf 5167751181) (lf 5167751181)) (node (lf 16040452267) (lf 1103469879702585366) (lf 16040452267) (lf 16040452267)) (node (lf 15101239497) (lf 882806693175001126) (lf 15101239497) (lf 15101239497)) (lf 3277083)) (node (node (lf 117108257235077) (lf 8412553061706957799468) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 828752500516749320) (lf 105015911211163) (lf 105015911211163)) (lf 7181475939) (lf 3391829)) (node (node (lf 2214846487) (lf 8412724203990356328502) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 8191020978444014092300) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7315693645) (lf 837753102903230488))) (node (node (node (lf 1597603) (lf 954875280517398604) (lf 1597603) (lf 1597603)) (node (lf 6862972516324592599178) (lf 9150621000632472748108) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 7010483408616565243930) (lf 6376005711) (lf 6376005711)) (lf 2007229)) (node (node (lf 1187979) (lf 7527091320773662916632) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1103490773510832196) (lf 3959873587) (lf 3959873587)) (node (lf 14899970202) (lf 7305766433879904206896) (lf 14899970202) (lf 14899970202)) (lf 3244331)) (node (node (lf 12282175639) (lf 918828889097732140) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 6494019600652427411464) (lf 12819325111) (lf 12819325111)) (lf 125909316706469) (lf 3391845)) (node (node (lf 12819095703) (lf 8265060181606887161914) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 7453223273088327909388) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911023) (lf 1143997877564981272))) (node (node (node (lf 11074117765) (lf 1026937272601968724) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9371981933915436531796) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 891800692518862880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140204243140798)) (node (node (lf 1140957193) (lf 8412616101106624823320) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 6051198663690790535176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 107759119499332) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 101715631349911) (lf 9150611975841031946284) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819341489) (lf 7305766411889671651336) (lf 12819341489) (lf 12819341489)) (lf 127008828350631) (lf 3482023)) (node (node (lf 11208532131) (lf 9150620990736868098106) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 6051207677487115059220) (lf 40136939708425) (lf 40136939708425)) (lf 1007699) (lf 94565113888779))) (node (node (node (lf 79791760533807327459983364) (lf 1117015860944044043) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 1144039658134257764) (lf 3288719403) (lf 3288719403)) (node (lf 2023623) (lf 792723701350400036) (lf 2023623) (lf 2023623)) (lf 3326221)) (node (node (lf 1204243) (lf 9371972893730832941080) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 6493947543058389352456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826975) (lf 3260743)) (node (node (lf 10404224882845061103626) (lf 8265042165009354391606) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 74773770665992) (lf 5033746499) (lf 5033746499)) (lf 7047274569) (lf 3473789)) (node (node (lf 1026915284114751620) (lf 9371900862525073948744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 7453205263087864905748) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023543) (lf 1035927976698888203)))) (node (node (node (node (lf 1204357) (lf 918844284475113544) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 9150539935839179931724) (lf 7046750217) (lf 7046750217)) (node (lf 121509793849485) (lf 909808493958610964) (lf 121509793849485) (lf 121509793849485)) (lf 25233924214)) (node (node (lf 774698310208405636) (lf 1144050653854679160) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 134700912672800) (lf 1450033) (lf 1450033)) (node (lf 14295834777) (lf 999900283486847014) (lf 14295834777) (lf 14295834777)) (lf 3391773)) (node (node (lf 954846693886673028) (lf 7527172396562072010796) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855787295844155546) (lf 738665112659066888) (lf 855787295844155546) (lf 855787295844155546)) (lf 15369789603) (lf 3162463)) (node (node (lf 4228112411) (lf 9150620988537844842550) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 6272586616372495335436) (lf 125908377182403) (lf 125908377182403)) (lf 1941709) (lf 954846692946640920))) (node (node (node (lf 1409359877) (lf 1026932871938015243) (lf 1409359877) (lf 1409359877)) (node (lf 837765199679471754) (lf 9372062994310682837068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989319) (lf 6272640667264605274138) (lf 6375989319) (lf 6375989319)) (lf 134156258083004)) (node (node (lf 1695889) (lf 7379535382582227583000) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 134703462809670) (lf 12550824099) (lf 12550824099)) (node (lf 1810525) (lf 96764003221552) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 6715326495144419672198) (lf 8412670155297269645356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 7453250292487068925960) (lf 12819292319) (lf 12819292319)) (lf 9003074083391570215076) (lf 3539301)) (node (node (lf 1318945) (lf 8265096210403906191418) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 7305658327697637818380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1144045712428351662) (lf 837764098019508268))) (node (node (node (lf 13221798021) (lf 116555346771979) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059277) (lf 8486529217773582450784) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 3288473609) (lf 9371846792941266337816) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 7231790284410349322248) (lf 135802102669479) (lf 135802102669479)) (lf 1576312652513787934) (lf 3473723)) (node (node (lf 10805780629) (lf 9371981911925203976236) (lf 10805780629) (lf 10805780629)) (node (lf 12685090993) (lf 7305793433487435923464) (lf 12685090993) (lf 12685090993)) (lf 135805189808295) (lf 3408249)) (node (node (lf 11476983971) (lf 7822338331533634011208) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 8191029990041315360788) (lf 57729796874309) (lf 57729796874309)) (lf 679987) (lf 1144008872681259052))) (node (node (node (lf 900803497552822404) (lf 1035953265466703883) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3154468903) (lf 1144050653250650218) (lf 3154468903) (lf 3154468903)) (node (lf 14966907031) (lf 891802891542118436) (lf 14966907031) (lf 14966907031)) (lf 3260687)) (node (node (lf 10403094675) (lf 6863008545114027376684) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 693629114774667272) (lf 16711622809) (lf 16711622809)) (lf 17114587295) (lf 3195211)) (node (node (lf 2214813717) (lf 9150485880549023481910) (lf 2214813717) (lf 2214813717)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (lf 8121032777) (lf 3383707)) (node (node (lf 1368103) (lf 9150593976835685220424) (lf 1368103) (lf 1368103)) (node (lf 927853687049044106) (lf 828752501322055700) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523800679) (lf 1116992772475125814)))) (node (node (node (node (lf 1204359) (lf 1026930675263766600) (lf 1204359) (lf 1204359)) (node (lf 7046832137) (lf 1008918473831350348) (lf 7046832137) (lf 7046832137)) (node (lf 990904631520952460) (lf 720658410730946582) (lf 990904631520952460) (lf 990904631520952460)) (lf 1040507)) (node (node (lf 918828891447050372) (lf 7379472332187444281368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450159) (lf 134701181108260) (lf 1450159) (lf 1450159)) (node (lf 16711950489) (lf 891803991053746214) (lf 16711950489) (lf 16711950489)) (lf 3522845)) (node (node (lf 84022336846697872777953286) (lf 8486403088396713525292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 7010510420318724866056) (lf 12685107373) (lf 12685107373)) (lf 1876069) (lf 3318163)) (node (node (lf 6375858207) (lf 9372062982216054931510) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 6051252709085342334988) (lf 125907571875973) (lf 125907571875973)) (lf 15906480301) (lf 1008889885857349643))) (node (node (node (lf 2483134469) (lf 112159515033676) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 9150593983432754987092) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 6272631663363885400096) (lf 14966972619) (lf 14966972619)) (lf 14093884496544902529086)) (node (node (lf 1302663) (lf 8412553050711841521688) (lf 1302663) (lf 1302663)) (node (lf 20669939732) (lf 6051162634893771505672) (lf 20669939732) (lf 20669939732)) (node (lf 6241820749) (lf 108863999836230) (lf 6241820749) (lf 6241820749)) (lf 3375413)) (node (node (lf 18143619768329) (lf 9371900847131911159852) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309487) (lf 792708306576998408) (lf 105015911309487) (lf 105015911309487)) (lf 61029942616103) (lf 3391851)) (node (node (lf 15100813471) (lf 8412724206189379584058) (lf 15100813471) (lf 15100813471)) (node (lf 127007486189767) (lf 855785093665898508) (lf 127007486189767) (lf 127007486189767)) (lf 15973843120) (lf 954857684640038923))) (node (node (node (lf 319495) (lf 1117009265149542484) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1035951066711900256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531274456545656852) (lf 747687705076613156) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3383707)) (node (node (lf 5436219409) (lf 9150503878454858579992) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 6124994647185017716744) (lf 105015642742935) (lf 105015642742935)) (lf 15101321423) (lf 3309887)) (node (node (lf 101715631349897) (lf 7379535399074901999670) (lf 101715631349897) (lf 101715631349897)) (node (lf 104466222612656) (lf 8781532959386884407304) (lf 104466222612656) (lf 104466222612656)) (lf 1108012517094375590) (lf 3506553)) (node (node (lf 15235113123) (lf 918844282260521032) (lf 15235113123) (lf 15235113123)) (node (lf 12101532530700077006856) (lf 7453178241490100633620) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2007219) (lf 900819990360948790))) (node (node (node (lf 221195) (lf 1117018059967332363) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1103472077786349576) (lf 7449468967) (lf 7449468967)) (node (lf 2040021) (lf 1071946878650482724) (lf 2040021) (lf 2040021)) (lf 3227927)) (node (node (lf 12013756563) (lf 8412535047308448284716) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 828750301493461000) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1585320401457348688) (lf 3457357)) (node (node (lf 2214764557) (lf 8412634131997808754742) (lf 2214764557) (lf 2214764557)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (lf 109412288176133265261609034) (lf 83571943604235)) (node (node (lf 88859811120685952352403462) (lf 9150611991234194735176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 6494001592850987663380) (lf 42336231399437) (lf 42336231399437)) (lf 16712130791) (lf 1008908580172857402))))))
set_option maxRecDepth 524288 in
private def p26047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cc2394c76b0ed11bf63b586fc8d671dac35946978ed61a5a008c75300211b8e3b18daa8db71b8c36d46c98dc61b2235dc6e30d751a7e371869e8e4f1ca439347138e521c4a380c7290e011a76394869c8e871d3c3a1473b8e9e1cea37fc74f0dfd1bd63a786f48e671d3c39945d98eee176239ec7770e791ce63bb87388dc31b843a647218dc21c82386c6e10e191c7e38f874a8e3b1d2438e46a38e921a8a373c7650dcd18a63b986288edb1dc431447698ed218a23a8c76f0c5119563b686288bb31d442ec40118caa0042195c2fd032e09e41954d5d81e601746ae4de781c201146ac4d9180ce364268fc0891a3d34760448d1c813f021404f409b810a026a299c5eb0a65080e033820287ef022c1fb420b80ce082a103c067040d081603382048413019c1044237811208da117c089045d08c60448230846702241194235811208d21e3c069078d04de032813680e7018c039407980c601e204cc0850131025e0428096813b021404e45318bd614c229cc5eb0a7114d62f585348a6f17ac29b44678bda119a03ac06300e918762f4861c82eb021c0ba4ced809233b2678c04b19e133560338cd49bcb01940d1814f026d378e12486c50d6f1d3c35b4de18b3e2fbe1908262974f2e9c0bc817717152e9e5d3817b17dd377e2cf841c9bbb1c142294505834e14140e34ddb88c6046a36fc71f0dbd376631a835e8df71b8437d4dd780923442038c04700e1375601683ae9ba7079c6724dd180ce068c16a81368cef068c06540ad815a19dc3a4871d09ad339e0448ce69b9f0a3c2db4dcd80c6012403a4db18cee02b2335c04902bd0526335809080e30524038467f89f6135a33ac05b015a016c33a87530cfe36c408f4dcb8102195a6dacd570cc119c60568db50ce1351e02a8d469b931bac37bc7650ded371e044828301950a9615280ca9b8b03ac0e34dc385be0d2a374c6e90ec61c1422a4dc180ce0a140654dbf87b2113a6dec19700fe03cc16486569b7700d40484db78856016c1b78db69b73016c6dbc3d3076d36d63b1870508a136ce07285c28cf319e4056412180b604fc0904db1858a080a6d7c4fb19d136b633287088cb319641dc4dab8ce202b26d4c05302ba04426d3c2a306c5369602d803b07b601ba6d1c4fb08a9368602d813f02491b763a486dc9b3f0a242db46f38dc21bca335c66b015936760e881ea8ce719cc0564ce9815a115467486709b370a242dd4d61839e35826a4c0671a9108a604082288da71dac36946a19ad61a826ccc2a303d5365e38686e10cdd365602981109aa3021407282591aa1364e082810b11c9364614282028c2b18546c7c6290eae1dac3b446ab8e9e1aaa6b6c0b3017e35b2360c6170eae1dac3608d8d82060afa32dc65b0e2535261428d489b1717c430a4d898b4216f23acc75b0eb1361e15f86c90dc61d8430b470f8ed61c3a6c2c2ad057d360e2f886169b030ab415e4d7f83560d2a6bec50d0aca33926b2c2af064e0c0269cc0e31ac91dd63bb87751a71358e0708d629af7073c0f54d4d816602e46a64d77855a35da353c7530d4d19963a986649af30174090465780ba195a6bbc2bd1a5e0c02368c7770da135d615e8d739a6e1852336c7650cd935066a08d388cbf197c3ba8d308d5b1d94356466b8ce21d8c3354d63810a358a32cc6f3015a196433c4d718cea02b2376c7530dd935be1b783ba9adb011c0384d699ad202b26b3cd67015935ae3a9867e9ad319fc3a986749acf19dc340811e8caf02b433a86570cfe049a6b2c0851a9919ee3b1867a9ac7011404b4d5580ba35526b0c2911abf019c16982028d1f1d243474d5d832a047a6adc29105d5356603180708d171d943454d578ec61ba26aac0f31aa702b433a86570cfe04826a8c04f012d353e33d87630cc107d604481f48e7f1dac39f41f5851a08ca0f6c1ed003207d26a6c04d012d352e03382911a93073c101407780c601da6a3c465022d351600d8d43805e07aa6a0c7750cbe1d9e3b3862899bb17c466e46cf8b56193232ec65d0d9d34be69786d09a7f07640ed85e68cb7196c3af4d2b897a34aa69ec12f05d534ee2f9856b0c2534e62f88d309a6f1d5c69ac76b0d8134ce0ea80308c8317e432046cb8eee1b2a698c61f0c8134be3bb86be99f70afc361c62919f61b0a696c4c90c6d34ae0dc85009a53165c31b47118eb61c42344c65b0d11349e18a8317056e08c228ec51d0bcd349634c8d238eb61b0a690c2a7053e032a28ec02b005a147268fc1df051e08c268ec28b0461346e267859b07421072392c4ff0eb21d6c3924d19862a0c6468bc08903a20a341184d1586660c52689c4770201344603180e900e1343e190831d1211051e0a380f50221343650b85731421342e088802b03e1342618f83189a0f0c8431b4d05816e031c0e34d0380d2182c1e34d018dde1a063a4868099ff02f4061803099fb18a43988cfb8eb61db20eac1d303aa179a67cc5bb0b860a2467bc447019533d6266842299e710ac229414d81ce068c0a681c682bf039c031815f00e133c6073806302c20f9c0394cef82ae128a38bc7630e2d33b603180e900e933ae22786e919d31d8c3824ce7851e08ca672c6150a4e338e3ab872f8ed61cba670c6290d6e1d3c3b74cdf899a18da66ec6150c7e336e3aa8cd98eee1dd266bc5f50c2d33560eb828b0415) (q (ReplayFast.packedGroup 6 0x89c3b386d105fd3a660ee81df0bcd3a5e0e782049d2b150c1dc4e9387ee3a4626484ae9d1f087c64c4e8d83560c3c0ba4e8b8bee18fa744c0eb1d0f06940654e8581d6069c0654e8385060934117c1d1045d3a0602480728eeb1dd43aa4e7f8a1e14aa73ec3fd07f62e1a73dcd8f19ad388671083b49cf311143254e7788d20df4325854b078d39d6393876c9ce7022414680ca9ce303c40798b769aa701746a94e5980ae00c272bc5190c1a179a150c2a10642167c04a82669c6310e429e83b697af032405b8205003201d2447c43d111d2f565eb846917a935a60c78d690249222e23d84830751219e19782b10625214e1938cd719b634c2412c09904cd1e9628685268e57132c31b411b81ee05d208ac11b002e0452152ce5910a60a94445872b090a219a395ce5700fe01f472482a511161cac0dc8e308e571a7c39586990e221a1c72b82a51116140c24684890f4a2094083845f07b2051272cc2a508fe222a72bc2a51116130425e88530922219a718c48d0f49223e1bd83c6910b1a7c0c348778b2a170a1d8c5950c6d0e9e1d3801b076120ee028841506ee0ea23e5c61f0dfb1c4c3b642a5854a1d5c71842a5854a21dc39f8885081b162471c43038e1e1cbc29285d308b10a962068867098a16542f586370f9638c43ab86d3081a219c37e883b1cae0c0c447861f054a39643944e57898a130473788528dfb130c71887590606223c30f8e570ca9103671887570f961bf420688530d2e12e403f807d1c911036041807d1ce2131c2338381073a0e84412883b08961032738c4b7097620ec737c3a108cd39b62c687670e7a160a735c12f1cd3183c23c4e3b8c1e0ba271bc7510e861612358c73d0d611f2e71b87cb0982214a3e5c303111e17c430b8e37098620ec2f684b70c4e020c03e80810eae1acc369873f1c7618dc15287cb049207844428e390b0a21dc2858e67874214da732c6d51cc7348c6c24e618bda18da72fc60f025e0ba272ec69d0ed9395e2c588849cab18cc2dd4e438e22116a71bc10300fe01f471887570d2e061a718c3031b06223a403c75908b6172430b47ef8a2e145401842a580fe020418f8e42853b0a74152469b863e18da184c5b301950c0e71b8867098a139472a8853098201fc03e8509036e0c24718818506061a6432787590c1217f43f78cd711150c2603f807d0bd621dc0c288850d3616243a18e3886070c8c71b8867098a139472a8853098212bc03f807d010218dc0c283090d2a201c36883029cab38dc23d88669c6301fc03e85971c6220ec3a384c30d3e06140db85089c63161c7184e498216061a722c7430ea138de71b8e49110a162c7224e379c9238dc72a88769c6f38dc2f58e571a0e1f2a72dc6d10d29395e72b8e489cb31f2c72bc58d110939562c488849c9312f444286210c0e020c04086290ece1b6c39e85830b4239243264e538c52171430b4e518ece0ab436883049c9f181c726c3331c9713b43274e4980fe020419183030666201a723c2a30b7d3916264883a9c87201c720c2ad060938de2c38e371c621cf444286210ecd38fe1478e3d83a208c271dc59b110a21dc71cc083010238ba71bc587010601f404084bb1076167c2cd87cb110a21dc28785850e8e1aec71ac1e5049138ce6c786169c63020c040859510ee2214717c50f0b0935fe146830f1afd38b604280e3019538ae00b81ea9c5313242594e2780a20262196c2fd06591da602e87691a02049a712c5eb03e1388e01d83cf076e38866da806e9c3f011404c4e1d89d612b270dc1a901f605d270cc6070c99385e26284dd095938560d081749c2716e431b45518a9615442f34e1181d634e4026825b0132046c26785ed1c150cae164832a9c1f0df42f34e0d899a1072705c35b0c6d38262d8864a9c0f0f940394e05885e1b8a701c6c3058138061ab86369bff181c272864e8297014c0a54b9d82fe2e726fec0e902b3011c0ac4dd782a6375a6fdc4310ce119de032867699ef06cc67b4df986d60ed26fbc057075137d61bc83ac99ef0a5467b4df3855a0bfa12fc3e700ed097612f825d0c6d37c636887669bdf0dd41d441f383e600bc1d54ded8c66170a350c6a11af137ae15c811082b305646ac4de9899e18da6e8c44506ea0f1a6dfc5411b7b0dac1db4dbb8c0e192a6dcc0f5026d09960ca80f31af10986132863304c136ae01581f29b470dd41d6437986f2179a6bbc04f04be106c04d4d6f83321b8a6b2c60709ca192a6aec2bd1a830b3436586be9a17011c6ac46a98d521a04093414b81ea052c0884cdd827e35723bbc60f05cd0bb66b5812685cb0b942f182ec8ee703cc093467580ce19d20a4c07d02911dc606c8dbe8edf10bc6d1476b84fa36f23b4c4351add1d9630f8d408ec7014c6854121831e04823adc42d1b711d4e03e8dba8e9f188c6bb474d8c4635923a5c61f19b9190630f864080df016c03745838c42160a2c2c6210b09160631085808aff18842bf409180fa0242115c081045505be03f816e876f01841db43ef81060fba1dac06107690eee03083ba877301841dc41ff80be07fa093c05d024d048e02e8122824b0174092411f80ba047a1f6c08307d90fc604183f08c7b187c31e42ff8c460bfa182c62306090c0e31183028603188c180463f8c3e18fa038c06500e11d260a78dd08d0f1d6c34347318eb6) (ReplayFast.packedGroup 6 0x3c4e78187a09e2308545864f0f820a3612786c31d06c53b660828ed89d8b087c5674c0780ce018c7624ad3980e2b4c10b8bfe9e171c546c24f0980ce01941a18c7b85620bba623c06700c62c0c623821718a5317600980211b312c56033806318f63c2462e821716293c260338063042208745934c7b80ce018c5b78ca3041e31ea783c5fd0c393c16109820f18d53c0e03480671e03144c2af4eff80ce019419c82e49c4b18bc7124efd8cce1bbc1e983b5000a01ba77dc23704620ac477cc31f06293bde02280e100e5097e025825e9deb11141e3425183ae094468e4dc38522370a779c0b7016a19242db4ef18c121932777cd3f04051dce0ca87729ddb038c04b4eeb86fe179a774c19b024d387626483f31c393b9e07080749dcb07142844ee388820dfc1fb4ee18ea21d0c2bf4edf8e7a1afa433c31d10cd3b761f5857e9db7041408588e29db3042c3cb4ed78eae1cbc2924ed5863a18da769c5ab1d9f18143254ecb8be6184a761c60f0bcd3b0602380769d77143c2924eb78b92172c7604eb38c120ce43274eab895a223c23c4df1834a39ca6eac5130a613206380873488271d4437f841287230e441cf8030977f005c6ea4bb3963a323c1e78c90972b320c649857d19352bee28988958782157a404cc3b048920162ff861c8fb719543dbcd2305790916122889510221f6c3db8afb1766091444a88110fb602ec013820302b21edc75280b9010a20fc3fd808f172a2f045da856d0ae60b244048805177e16541a58bbb8b5616ea3f5c6010c3909163f584850fd609140ac87d5107e210c0478eb7010a02245dd47eb8f361e2c3f54c498992108a367c6050d9d2e8e1938ba28fd709143f587d511262fac421887110be320411386231892023c1244c81848a078c3ea4c4989723382602c1e50a592e860138202912b2e643f5c159017602e40578ea71d42123431a834b038e0d823d9ce750a01091604582450f66385c3f5483f899a3b0a3d9c79b0f651fce3118e328f671ecc12281590fe620fc44a88491742130c761882e97430abc5d183271742218244ac2270b1a0abc0428025002a02242608df1112a2eec0bc817b189230140e18112912b0abc2608ba3064e3a8443a483f848a21ac42c87b30fe6022c04384c11d8620fc2c98ba1096222547598eaa8fe71ecc12284c50992056441a808f010a02243f98bba88b31c4c22c4beb8b262faa122c24519021e6c3f24c81848a32043d94eab89a21d92640c4bd0c4632042c88e7a990317d425e86231c66022c04285870b2616345f5887d10b2133c1d08424848b1ecc0ac84bd19021c4c22b8623010a009400a810b0232116c2e48617170609143ab4c818c461d7c3b68cd71d5530fe2628ba08f17022c0438e288d431a840dd41598f163aec0ac8c3f18761ece64087b29d87165c7614eb98eae185a640c2af0bea32043cd87c09903042c6c34c698b161f42631cd23057d09a604280150112009c0f8826898ab149c621c7330d8930fe0ac87b718770c84042808905463ae261bc2ab020a0afa61ac2ab057d05663c58ebb02b21f6c57d8b991767200425e8cd70eae1ca4406c62110192bee2c6880c82bf348c6c041599d9e009c11c801503d6056405d80270406022462a815f18c60854634415f810e022461a835d187d056605d8027040602140448c3702b2057c58c8bb3043232041ae81791885057e0428089041e3b2c560835d02f22bea0acc0af002a057c0ac8b96986f02240438c37042230ea768c3270e95221644286289d9f3a9c3c58ebb0fe7089c25b86230fe617d4264883f0b2638ca766c4c5038d3b2e107820d165d3b263618d809d8f1d5c69a8d809d87022c042842297cb143c2934ba18116021c27084b0972f02245cb8ba102f205ec5f24ba1972e02140448b7f02ee2e8261fc08501122eac0bc8c3e900f12e43b686550e26201a5f5c58d107d1e2e23f878a8f37022c043878f898e12ca3c5c02505ee0054088879b0f1e1f6c3c582ad057e1b1c3448beb0176009c101808b1c2e3b0c3f54beb817202bc0458e17038d1e6e082810b0f351ebe5f18acd179a0b241098beb06a22f9a3c7c2f70f5e0aac15f86c70d121e3c5ccc08b1c2d1e3e3c788010372051403684890ff11ebe17b8ea7004a005408880b9015e13140e387af1d4202ec05c834b173221d23d7c2af0176009c10180b9057e1b1c3448ec31d420d2c3d78b99864e2e62761c1b9028a3b0c5f14ec597c62b34761c21717e13aee40887f71d4e131c42f82af0116021c08582bf0d7e3364750889b096a0c9c75d4ec188b63afe15f87158d921c5275ec015004e07aa75dc4d10c8137c63118df10609389671282689d7316641334eb7844e224a616c7510e6614925edc46d0c9d2e5e0428089010e2e5c616817f17b53ad63a185809d671fcc19388949d63144c2f34eaf802a009c0f84e459c8a1602756c65d0c253a8604580871d3713b425a4c2f8c461ca25d1c6231d352e66042808717462e62167c5f5059d2e8e7508beb02f62e8a5cccb99185d0b3e16786170cbb19743b04eab8b1a1fca754c2ad19f53a9e04580870965196e32d845a9d4b022c043846d09693a8e19082a306cd390e721865497bb1bf422c4b9997ba05fc5cc4ea182ee05e45c24e9f8516075c1024e9d850a3a5a122cd350e5209141614e9b8b1a))) (q (q (ReplayFast.packedGroup 6 0x2d0c5a2454986e213f45a0854896b701a40318b5b16ae2d8c1eb8b6696b72b5c5ae83cb16dd2b6e03480670c16157a56bc3d116b515260318ad715b513f660783db09fa0dc4034854900d22d0460a4c138c1611e2608c2430121303e034837109fa32ec5a08c0e89fb0dc4034854906e20f3c1ea84fd02ba304227ec371079e0f547928c10858f016406a813f0efe1eac79082c70f590dc627e801f0026304c60e83711832018c56d4c1d86e2018c1e983d115b90dc60348371183a13f2737c06900ca178423c4af98d920b0a27ec06900c613f42328af915a913f60318e6f09fa2d241ea8cc689fb39bc03183d309fa2b52737c06909fa302a69dc613156b34dc15f42c7858e1d2a557cab507b22aba296cc430a59333614b82131835332e26683a898f70c7c0ba4c4d9ae630d2618c023002617b42f583ac984f18247844c1d88ca057478d4c1388ca05740894b4396960f345a14ad98c1e31ea1b9c7571a6a30d21b8c06315b2304c1ee8c148597158c43142c78a8609fc6b886ed0776003c1b983710cae0b2c16386130bb21d525eac6ef0dda1a046b880071af12d6e1e68b5a974b143c2c4852697371eac30b8d3b0c3217bc3d185711e252db6289853296573c545954b4182ba3c922b0cd35058515762b085e10ab92be660583d5181915262a483db079e33022a4ccbb07aa32f227ec01f0026046212cc06900c62be412c8b4507ba3302226c44d186205ec5d2444d82fe05dc5cd42599e4e0f6457c83c90efa01a403282590272113478c8b6d184e04fc62643b18bd60ec2226c25902723c9c57c80bf0162019427e81c7089913f60a0813f17a911360348065183a04f45f642599e4e2be4225844d09fa15241ee806900ce01940098021194230a460a816301e23144090867d0cda083c1098c79196a07ac11c82590ea62f1a2a4c3d907ba2be422583c90efa01a43d587930c321d5c3ae87550e5e1cec66c854916821e8264ec4cf1cdd2d0666683a10945158e3058f028a9315243d185630b4216ac3d687a78be218f22a4c5f30a1a152410785288ac701a4033860b0ac6142c29285890f4d13f679383d907ba2be4224844b089a1df40ae87ab0f262d0430c87570ebe1c3c39384fd097a140227ec77f020601a4033806500b213f422f87970bda133c2328c27193a3ca46658f2d869a18da794c2c904fa35a2793caf900c601a45b28f2908921134793813902ba058c56c8b0100c601a40328ae3031e03c40338b231aa609f41388b4f06a22cf2795c17715e53ca60318069010601fc5b084ab15e53c9e0348af900c602fc0588f27038e2c02793c3c90efa01a457c806309460194571844b16ce0f5c5ab8b6d15b204ec3d587930ae20e843d04af987a60f44224844b07921df40318b4b1e4e128c09c8af89e4f1df403183d107a612041e58b5d079231745b68add1e321ebc09d8af896e7008c00985970b2a0eaa57cc3d107a6018c3be83c907962d745b68add18ba2dcc05f80b115f21ebc0b181c696db057423284a295f3063c07881771af22be433e84ab0dee3c8c5b64c898c0a3222669c0c30046334a792c01f00260442791c36f07d935560ca8d549e430164164827d0f0235a278fc7571e3b34d415e4e2383ce3602669c59707ed321e0348063168a0f445a54c5d80d201940318ae707a22b8a3d7c06900c62c141e88b008efb1ebc3f582f70efa12243c8477d8fd60bdc3d7879d0efa17a4031801f00262d0422585c30f260d5c62e82a30f0618dc0f184cf022e3b6456783dd17f9311e2ca8530980b16446024b55821620625a0c79d0896165c3c94ad780d22b5c1e983d9181d2b5e034806315b20f2c56b47af8fda12243d748398b3a341a3f6c60305e618723d7c77d0f5e1fac0328c8707a6018c1e88ae707962d740338b2b0c36008c00980210fda3c0c0f883ad162e11941068add168204ec1ae8b048fdb018c64383d100ce0f4c5958139003e004c5e9844b0fda07f423f8117188e1f823f6c06500c62b9c0338b2b0fda20e42cb82c90b860d445aa4c8780d2019c031806d16462d9c10882151626317459e4b7380d2018c5b98cd307ba2d925b9c3d307a22dca3d7c7af0fb92f462ce86368f5f1ebc09c806700ca007c009860108fe206408b8109190e2f423d7c13900ce0194031801f0026180423f861d1032045c0848c8718062b4410f813f17fe0d743d74c8780c6004c01081fd10463c0c40f81f103ce2b3c10b8bfc98b7042422f4c2586d6388a60dc06900ce018c5918c5b0432321a5f4cc4305792f4e3f381fd10c92b8609d8ae0967f2cfc09f814117a52cfe5f4813d18351df63be8489167e3092354c6a903fd3c6e00f8013022d2cfe235861d05e62cfa78cc0bf0162071a612c60100d2019423c477d891a1fac61287ad0f3a186c17987870bf23c643be863c9e3301a403385a10ac21e8c2d187a68efb1df439384bd09fd3c561068b40991301a403385ab0ac130ae1ea8c2a98330f5460c4c4782122b72612cf07091a122417985fd1e2a2cfe03380630026008458a81f103d63c0c6128b6f164e08541518b3e984b019c032806d0fba208c0fe8ca3184a087c09f8c8906ba311a78ac5fd00ce004c01087910f0e2c5478a81f11e2e3c0c65181fd0f453c5e034806707aa085c64f4f1580d2019c0318b6316de2c9c2a085750f46) (ReplayFast.packedGroup 6 0xa9403e80830b32165441481ed175d20a62ca859910512cf61fb837708cd0a96152887b00fa02042cc859503da20a45d547bb8032006c35cc23101920fda152c5990d5a1ae43dd83f9167a032414783f706f60a9259ec6ad0f760fe4118802f07ee110421e82a58c42161c04180810aba2d24152487b967a21ec05a85990f760fe42ca80830102027c00c804f046220a46334b3d8f760fe443d80b707ee006c2cc809e90f71eec1fc8599013920a60f381e30f911ae63dd8587010601f40408b3d0b2a21ec0f482490d721c042088389070a215c23e882896bb01fc0408e4096b702d405b8231005e0fda5a7c447051e032a5a4c5111c6d2d0e69282be967b16643e74b278bc60c4a58ac103058520f60e78202906f1d4437f840e8f7716543dd8597106d1eee2cb85990b0e01f404087bb03d220f412486b11c712c0e15882e696030ce47784af38ad207942c887a495cb0a141044ae38056005c0f84adb85a2081a564c00b07692abe2f2855e911713b4257485180a604623d7c3891cfd1eb618c824d1a311e8e08589e68f43038470f4793835a046a3c1c51b00610db61b683fb07d91dfe1a586f5863a0c62356c1d71a391a8600d81108ac7182c2ac4371850a0812163c27301be33a2114c051012d058e37683b480b3163c29240238be6143476b86128043008c010806500c6317457240218042008c03283d31855008e0108059079e0f4c1ea8023199d01665ad802382c60f2402c802106e2018c11482c7027a008c23d8f191605008e0118013075a158c03380630d421ab42a08b268d5b042442846a180c62dba163c6ad058e186c0348065090a1df42b5c4d108f10f7e1a885c2858f016435080590452058c23d879d17361d7c393878084530e0402c837102060f2409d822909f21dfc25187ab173611843ab872f058e32743d08571180a1e0c2cf83211cc10b1e1148371027601643bf8b9b0ebe1c9c3ae86f50f56063c0b18381004201a403380650f2612ec27f84d1086e39bc23c8adb0c1e181c3d187ad0ad6187c1ef82c719451dfe02c847f0d433b641b8422986e204ec02c879d090a0dc409d80590f3a0f240c780f10042008c00987ab08f60eb46bc86830e421a84114843709ad1a862f785f31e061e8a114c05906e204ec3d5877f031e058c1c080f1004201a403386170eba1d5437a8cd904521eb4698863d0b4210e4140855d1aa61e8c06a853d07bd08a603480650c0e139423c41f98c7a336c30b416380b20dc4011801302c604ec0fc879d111601641b8822907423b62114c37102c604ec02c83c903f21e74011801308f60eb20b1c02107a601640b1802107921ab45a186a118622dcc11446a187a61eba0b1cf190f5d016601083710d5a01645578ac902c604e407887af031e03740fc86a0959739d42814ac982c604e4078806700c62dac5938b0308660dbc0c78d790d061bcc1dd854116dd2abe55783c90046004c564848107512b2655780590d5a058c1b88063082a2b24565817f16052b2e1b880590d5a058c0bf87ae95930164010806315920f445654ad98bb611e2558c1eb0a6d2abe5ad805980420f541e983710d5a058c033805915622b646518aaf07a62c52557c21307920f3c1e98aaf07aa02c46678d771c0232da56cc3d307aa2b62558c3d307aa314a02cc0210d5a0f541e9816318a600841ea83d306e20f24558805915b305fc5e54ab1899200841e783d306e202c4009809902fe2f0a557cc3115611e0625e85028d5b018c3568c8716910166011801308320162356c02107aa0f4c6634673831e14160788d7884b306746bc40218a0a01a40108cc107ba32fa010c50500420d74034806704b232841098cb484b30f7478b422986b218da010c505004201a462883dd189d07e627c8258804314141b8806900ce05fc0108c9f178a07e46a8820f18ed07e60348067193e084c65940218a0a01a403283dd185214141ee806900ce32841b8850507ba2b8c0bf806900422f1a02cc46107510086010850506e201646a883dd00d2083c63c4059803e02fc0ba82fb07ba01a40fc8673045201642158cd08ce702c40098099012e167c2648069082a2abc31b42298106084c65841f980d2007c138827d04ee32bc7468ca680b302c400980970472063c078814101aa01a402c86731ace1ab41098ad903f21e041148ca695c705dc0348c3c804318d4010844d89ba1422010cb0115c60dc4034844d0c6a18bc31985050042380456c4ae38a0a01a40338ae315e62edc59e821317792cf631a862f0c663802580c50506e20504081806900ca018c65f816704b21e72579c17f06e12b8e05f80b1003e004c63d809695b333340348c1b041e31b2563c0d503751416031806906e22d142828b0102fe2b64563425989f6096256cc06300d202c4009809704722b8c56c8b3495c7018c034806515c6063c078813b1af219f43568067164602fc00f8277039a08a417d81751e552b660588013012e019c034806316461e041278b13041a2cf23c0c0b10026094c04b450580d2018c0328ae301e2058c033806900c62c8c0328ae3017e02c400f850516ca0d741a9819d167a2d3c5b1827101be0b24217876b0cae2bcc3c08ad902e92d0e01180130996332a010c013004209740f54b418b1a38ca2a4c4a309fb133c233437189fa0dc403480630a92)) (q (ReplayFast.packedGroup 6 0x109c2dd85c3011a168414b857f0d62092a545c3df195e31ec08584c1099226745458f5b1ec207a42c88a5914ee3d144cd4a8b821613042648f5b1ec207a42c88a8b15f229da7b0ca5912b13d6e52c8a6c951707b416186c90c522a6c54582f502293c5e08a8a889a2b348c3888d1505813b9618e8ed51dca177c0df8d21019616fc1988f5a98f732bc1ef84c107d6267463d8621021613042648f170b1a3cfa7afc1e305853d7625781711a422daa7adc28f06253d5625781711a4216fa7a6c22510cd3d1e2fe864a87bf12a41ef4f2b8986188474a86550b42348c32585fd131a3d3c49e4e2f9cda18845088a43130e130c2fd8e3299031044640852a96c7023c7a647038712023c381499d82161ae62608d1c89530c745b143df87be12dc71283df195e13042618a19124e3cc425b84a914b2285a254ca1103d2143c31386110be2343467243df995e38bc6578f4707be24ec50a808f14a629140f485930c3e18a435d899d04950f7e6578e2f1e8e1ae465783de813f013c04f43df87d63cac73686211eaa1d443a18cff18f60c745238a43194617fc254861d07be0c5a795ce6d1e563d527acc5f11eaf15cc3094f558c4239b431486bb143224fc524808f03d23a547a9c24b1ea3168414b85c09e9f07a47a5c2ab05793d1e6578e2f195e1ae47a383eb1e953d360f483891e26104416086ff0ba21d427a5cf4102161f2c7a5808f1e9a187c314876d110a1b243808169186a10441c4899105620c6431a84ae9e9b042c53781e907123c4c1614f4b9e82289c51a81e915f3187c497caf90c511f2e7a0810b125e25344ad83890f953d1e6578e2f1e8d3d263108931146e28bc2c687510e8633fa7a3ccaf1e8d3c5e52c894e8e071044381869f1e2e39227a3c10b0c4239b479fc76d0e2618a43648c189e773c5c4424f3983d20b0a736c5891e7d38be5588d3107ed2ac6017801b156138962f58ed499ff14442d1857e98f732dc74a4c6d811e1042414c2970b7d1ae665783eb044a1ae467f882918da189c2618f31124e284471281e90e8e1aec4ce824698db13044144a598bd23b52414c829195e1ae467f822518da1ab41128efd07d62962636c93b14a628545228f4103d23ce252cc621181e284449b8c6d1cda290c2d0855c933b0a5c2e14829995e1ae467f87bb1052089408c8f0918f63d04085831d07d63cec52c8ca309523d0c7a383891e261f2c4ad8e2f13393d1e4978a35130207a47a2c61f0556380a63dc22507d631ea717c1e91c5d31ee310810b181e3cfc63d47cb8f96117a7a1c31d05620cbc18a4a599e8225345378a270c3e023c314876d171e2a1434f87011daa062420784c509f629627a0cf410b22163c4974f41929a164c5134f3f8b1a162c4954f3d983608c279dc95914ee28cc53681e90b263ce630f808f19c3338412446b9805600b435c4cff8f7633fc0178ab186fe0ddc5584cff87ee35a467f4f378982283e25e84c3141d3cd602780989e67130c50b4f3189862852792c7350e6e1b243898f2505813b2e2b28eca9e5f116c1c085d70582078429c4f2b8be23c9e3108e329e4b175c22e4f218b1616245144f1f85be157278dc5a31d293c660858eb71ce93c5e0b484ae9e2b05cc2574cb183ce1e925b1c3331962193c25485e316c53c4e36386c90e2618a42e7845c86870d0c304864e982b305422e4f0982163472636c58b18d91bf637e845e9a3b3adc68e4e578562395a77ec37b087a0fda773c4410b6d2c9e593864e9dc3188428785891daf33f42934ea985563c7a74ac6210a1e16247704e5b9cb62d72744c5131cff182c2f34e779b0a0afc15589649ceb331c30b4e6f9a6e1862730c1b91595394630385e69c730c84651482b804220aa71bc323059938be15582c09c4b16247174e1f8c463aa26e9c7130e69370e6c28d371b1535de1bf83770a6135a60ef81d10a6534c622085ba9a5f0e6c6ea4d1d8c2e34663ab8d350e1e306268ac5d708b533a62898ccc987b30f422d4cd1891a0452667c6fd08b933362ff85589997348c1614c6d8a2231b2663c5610ead32fe2ae82df08f132ee0998e68996f16842dd4cb589423562659c5731ba532c632785db0c6d32be15185c2994f11042df4ca38bd218da650ce411a5e36023bac7750c2d327e0e8853686e70dcc66b4ab58556042c55a8cd68ef71d0c3bd863e990f0e6c1f44c7b8c5231b436485d5057d31e60d080ca98ef01746b44c6d8c4238da634c61f0e521d5c6c54c678be2339262ec7570c25314e08582c282cf0f9c0b34c518216313e22f8c3d8e2a0b0a40cc021103130c60eb828b046d30ae05a80b3046e00ac0ba4c298bfa193a60ec0f70231306e14185c2981f18842c48c0e9833116c60ac5d7057d30463118e50981f143c71b4885821622125e5c61f178f17c47194bc59b1e18625e1c46f1ced214e2fc8852977b110474940238aca008a5dbc62b1c492ebe06c8efc8ed306743b4432d84f20cb23d7c5890f5d2eae0d08ecc807f00fc6084ad787aa2b5a0ccc19902dd2e6e2f68ec296e710e474a4b6f850e3a225b5c5970b851dbe06e876e95b7076456d436d88560db25b3c5891cfd2d960d78dc28ea7033c3a94b63863a34525a4c59318d12036311880c808b0114773487b8b32165c43d80b7013921ee2cc859707ee006c04f482996b61eec04d42a590f6) (ReplayFast.packedGroup 6 0x183c5814c0f8bae303a63dc5951945318e0f182bc98c3166c6974c0f9b1a119a5cfcccb0d692d0e0f18f4a964f287c0c44a5382d23d0a525cc610b8a17446c3487b9b1615fe67287570baa3c72208c5cb17d106160c2847b0821127e0dc81828823292c0c2849f10f6131c25781710bda3b5459385990b0e05a41f5857f082228cc53b89591442187c5294411898e12bc0b885ed1daa2c9c0b484bd0bda131c76a85950b32161c1f58b431796256c537808f03d22e7c08184670702104464086ff0b9a1d425cfc1870d321a7c69186290ba20b025a1cbcb146929962cc869a943f1a6434f8d230c52174415f457f94ca287c4a2861f0afd2ac62ca85388f4b310c3d24a4b88fe061224fc18508fe127a51bc2850b79289e306851b0bcd288e036814490f71eec0c2483786320c5414682308fb718c42dd47bb8bda165c2678ed489ff112c27f474785622e6a2bfc4c314a5127e24f8185098e12bc0b885ed1daa2c9c2cb859510f616642c38f150c420fac3ed8a230e8e143c2bf8655181e089443389030556079c41b457f830a127c2638f150bda3b542c3859910f616542cb84af02e22c9c3ed87471446334c1f581e90afe143c26386210bda0fac32a8f49106e1eec51348379a461cc41608a4b0a551d1e51184c7095e17b476a85970b2a334c2cc858702d23c5431083eb129e28a4047874719fe29a43dd8993146223b424b8a2907d627fc249883694630aac0828b43030d20de52d844b106d1d1e3a387450d3e1c045584a238bda131c76a859708f628823edc4c707d6257451b8a7103d2130c047850f19020e041c28467141a123c24b8a6711ea04440dc801b14260fdc6828b9e893f288c0c2849f098e18842f68ed50b0e2f1a24fc4c7095e05c42f68ed5164e165c2ca8cd30b32161c0b48f150c420fac63187db0f76143c1f5849f0afe24142fa8cb2893f24cc2b9849e8fb717b476a85970b32161c31086550eb21f6c2bf8ecb12ad15fe31087510a1e023c0f4857e8fb728c43ed893298c728ac52989509447061426384af02e217b476a8b270b2e16542cc847b14452be60818c34944712f42618af914452c9e1998b2695f3286c25e84c3125207a42f88af91d71318671986550b96318a5d8c61703c2331a5b1c5951ba92be6263872f1a6a2d9c52582c294a71db4047869d0e02294a558c08f14a710440c38a4b8702040c2334a21898612f45104a43890223b250dc4bd0986286a509c4c700ae014c2334a0f8b2a2ac242ac5950b751c0e38182309097165c2dd47db8aca127a3e5c5991c8d1c963928d8a86370ac418d47358b221ca222cc4590e691ef62cb8cae8e3f33f475d46f18e3e1bc239ec10908b51c0e28b8c9e8d9b1b24366463d8b4617dc31e46cd8b960af2325c1091a39127e0f48ee0881f07f463043df9b363b9a1a1c5e30bca15620c2c3eb07be161c31586310b3216542cb8703030a3b4c1a18af9081e24ec5228a4b131629440f485fb1af9103e2078a171e56291a207ced31c5e103c2618e950b42192c2f78f26881f249c509897b0bf62d8a0c2c70307be165c2ca887b0b3218c42c383eb093e294c50a8f310c3e24ec0478a4503d21d443b686ff0d3a103c2578169030a06dc2848a3d09f607b45d8457f8d6e1d0c1258f510afd127e3e5862107be16642cb87030b2a161c1f5873d0d9a07a472b81e90a1e165c2cc8587142e212c4bd82ab0f7a283c24d849f13ae236408282bf0d8a1ccc2ba85268f7b18843ed46cd8c42165c77e85950b3218cc2c383eb127e249c49e84c30e52303c74a8f1b0d9a08942d08ccd0aba1ef42f281f711fa0c4c15585f91c6d1cf63108a491422291c26186550ece348c39e8cff148617fc30e884b05ee261c76d8c348f971c0c1ef86210b2e16542c383eb0f9621540f48c7b1caf130c04787511d2a1adc7a94c7b8f9628642f88b6383d2143c672857113ae3c9c507849d0c2e23643ab81050ac121562c385990b2a165c3e58621127e249c26187290eae3d623e5ca49142217c42618f268e070f7c2cb85950b3218c4315858707d61f2c57c8855133a28cc536870312b12c9e2cb8cd30b3218cc0458651164e11042d98b5b01952be62fe8c290c963b8c257830d0bcd289e15589828f970f7c1f588550b2e16542cc86310b0e1f2a381c4c10e051f2e2608a2702161f2c0f48b6315f228d25b1c10b09822d8a3e5c4c10f95289e2608a2714de2534047861f1e752a2e75f845e90ab0f7c2c3810b0982188479f484b8562219c197860305e61ab417347bb8c1a022c43387bb1d32395c01847bd8b2e3bf42cc855d0d5a219a254c1e10702313a1efc4a907be132471287bc908f12f451d47bd95160f7c26483f3195e211c284808b0f7a212c0f48c7b10aa3b9263dc3eb0b1a143c63d872d0e7a32dc2bf484b8a12212c77247bd8a121ef4772484787be132452c88469e3724dc78d8938908f32bc1ef84c915163d841f9808b1e8a12f44238f5c9e8b3d9c7a28a4514a216447b24f4589920fcc04583eb1e8a291c42d8e950b423d527a2c61f1e893d9e49b893b127a16247b2c57318d13d8e62182c29ec3294c49f8a49148207a425e8ee10ae6296452a4d9b9b36170a6cfcd9f0b852a2e1ef84c91c4a2a2a343c68702893ac63078eb09eb707a4754cea919ad3d162f88b4098f7143c2c48b670702)))) (q (q (ReplayFast.packedGroup 6 0x1e1e15683008c970abc16645ef82d21d32011c64b0046180423e882a8047192c3058021004611f441140238c1e192c01085ef08fa1f7415580230f0e1b0427e47878c96183c303802108fa1f74416809b102a12ec3c387b90f3a161c657479d8c96183c303847d0042026c41687dd0976187c73d47878c3e164c73d40238042181c23e882d0c3e183c3ee809b0bb6008c40a84bb1cf620542c38593195e1ee2011c38100420e84267881f004616442c38d070f71192e303860b0c1e180432588890fea026c44b885b017e02c4034806700ca007c009882b09161eac08b8109038e30d40dc86bf179a2fb45f18cd90a860b24745464b8136183c010879d0fba1f8424584b90c961e1a3cec5ef0c2e1d5c69a8021186a3b642458b548e9713b423c465b8982117a2ecc13d02762c122c0c623055a176204dc09b10da0084244881c8597196c30940c19cce0784112826281370b2c43285f31f12317416588650162004c39f809b0b320a8c19087cb16d6168441888690a22162c2c082251049026e0608d350e5e008440e82cb1f122194058806900ce018c00987c315e6218c643883101361e745e9808f1771030e03280691cd103061658f8910ca17cc309875519b221cc43280c3018201a4033806510d216dc2d1863d194a13447348bd285971d2c2b982ca8e9701a4033855d1912168443988691b161d2c3ab83230e7e3bfc3f38ed10ffe0c74305806700d215742d0855f1e0617944318313044a399a77fc06900ce0194613c60d1f9a1794177479d9dfe309c17887ff1e1e1e727b7c595073a375277dc28f1d323bea794c55519b52ebe2168bae865b065c1964673827619ca733c5891edd03462cd8e66807f034401f4b3f898a2cfa4e9c61f13a5359e02f8f2897ab01746b3442180ba2f5220fc4210c62107a7fac3d9007601ba710c13f175e0f4c3408121001e000c7104ff380fe3552699c0491a653f862628fe09fe3011c0394fef8b2a2eea7f6c10b1b093fae6908f810c6616fa7f4c1c506753f9e1568d87820a361a184c5b106113f961f984ac9fc70a24742433b867a0cec0654fe189c214226cfcd9f0b753f7e0258076884b021404584249fbb223c20e4fdb82660baa7ecc3c50b5a158a7ebc5af0b813f5628a83970a613f4e29c85330a2a0ea27e8c5e50bc20ba27e7c5530bcd3aee75d84b9097e27627e6c60d0abd3f2e6188fcb0ab535a66b482369f9716bc11b4fc98a2e3b9a200c4010b0932a61138246967f13742574aff98e22f0411f8ca895c32cfc57f8ae115a93b7e1138f9b1dbe16027e3c3a1084d274e311862113a526ce2c9858d13653f16043808906313f0e7c985c09f67022c7d94fc183660c527dfc4b90a053ef67ca8ec29f77283c1fb4fb9844e0bfa7dbc59516c6350c5b64f558bca074c7aa4fb5835203ec09b4e2b805638aa7d9c37700613ec60fe8a3a9f5f0a8c1354fad9f2616fa7d5c2a304c60d8c7d4c28d046d3e9e0f18c649f4b04bc69e8e3b1f470a441024fa1852a16da7cfc443078d3316662895c9f3b3d1c2594f058c1a3e542f34a078ada281a59dcb3b161e3c1462c4f9b83c63602662ca77044e275265cccb919893e6623581d49f2f26647194f9585663e527c9c0b5016e16da59dcf9316753e5615a803099b70a4c1024cc98be2336a0fcc5f103f132e6664863b19713e4e10c820d16393e465a58cad0426326269ec60f1a7939ae73584a2967732147828b3a9f1f015408b4f8d826a39a27c5c0f90bcd3e1e7c38c85042e2cea7c4c56d10c93b1e7638d8a9f0f085410f8b1c90f707a443d4f8583d225527c1c3891f0513962728ed29f070e1c4f0465f89a2197a7c0cd2106cd104620885268f07182c2f385190f053dfe1c9846683e7015c0f94f738b223dca352c70d0d493df606e86708eeb17c43ba4be987022d9e5f48b669ee707a432a87318e62348c16182bd020617547b9846697cb16245f24f7b8b2e109a7bcc5910b122562671c5910b1224ea5f2c61319c62f927bbc389070e276241bc2b9106d0bd617a861c9eeb042479f4f73870214aa3bdc77b1edd3dc62cb8ca29edf143c2c04b9f973e09227b4c1e71ed11c7e310871e9edb07a460282491ed71aec39b4f699e96310c5f24f6783d23d965f48be49d6b1d442878eb49ec334d43424f5d83fa151a7accd2316853d0607380789cdb39b47a04cfd8c4233f43d74f558a623d4e02b81ea99b7185c66d863e9a87015c6a183a899a70ccc6694f498c3e188453b4f47887e0fda7a2c5131e353cee2d885ba912b182c44a4f318526080a795c2ab19f53c9e0e88d1c9e3b144c29a4f1b8782158a78ac59516d93b9e2ca85329dcb181c6654a15942a164c2c5893a942b28542c689269d7f219c3568c81865e3202758c5eb1d613aee4eb84bb13c9349e69386c9057a17442e58e329d2b15b42bb89e89caf17d42f989889ca717e431f4e47855617d4166479180421e4271bc4b908bd26662f885f50be62662717c43f08823d1a6c6c315062e022415b4d7d810e022418b42b7856e0ae40184cd3862e0c5404485e319a534be191864e9a4f1d847294d1d850608c2669c3331a4e0c5c147864c999b0c4c68f85e699970ccc3274cc78d9212ec3144cb386ee0fda51aca350b1616344994a3592b6164c51a4c9f993e162c2c68930993f25642c98a329903) (q (ReplayFast.packedGroup 6 0x2242ce86928b4f1c640f78029017a02ec05c80850112021c3bf8fa107da178c5b0888d0b4e18741a9821515862bbc0bc8afc8e3307bc01480bb004e080c121c0bb017202240438f010e3218143bf423b8486205c55f823b1585205e11e823f161907be0f7802887db02ec05e85b7004e082c59185410b4d07be0428089162609142ce832104cd00a601481ef07d91a4e18f826687db0fb44408569111a02f405d80b9003a02bc0448087174215742d586930e33178c55746fb96f614845c341ef805207bc1f6c0af002a32d403a41ef8052220405780150112009c0438d5911263d0c61d82f1102207bc3ea81e5044e319218dc17b058100a6014831b07da1fb444643ed805215a43f6888082b33c445844029863605641f685a70a82223401486f5817602f42db45a7817602f42db85a68d271dfc57545a78176009c105808b164a022434943ed8176009c105808b01120fb42d38b250d271bd4596853d110d169e2a0888d005315040458029002a0224244847f104e0eb41e68b3316b22d7c13b843306de15f42d343ed87da150443c888d091215d441343ed8176009c10583ed1d4a2b7a1f6c0bb004e082c31c8719165219240448b19010e2bb458f82fd032a03cc0458b2506de10cc0438aed005200540b7868d0d261bb437d83ec8e33021c576819501162c941b784330052005426d871b0e321bb437b83ed876a0fb41e483cd07f20eac59046f5963215f4596431b8dea0c6c40b879b017a02ec05c801d015e022c04384b3204618d4264860b017602e40448087157a17943bf8fc50fda30ec440885f1086224c40887d50712089c5994abd8176009c2af8fff0bcd205e3cd808b005200540438e29075d126e23283ac8637056424d831a8ff31bb41db449b958a00a40458085002a0224043879b0ff2126c5608b370966132424483af16162ce224dc79b0a76022c0428029002a021c13c82fd157a2bd4574849b075a2bc420f8ad7102d2ba6043808b15ea0dbc2198061017202bc03d848d038e0eec57b8ae90de63c3a3fcc79b005200740458015010e12cc31a84c9091236341d78ad70ff1205e1ff8816958b022c5a88085158a00a400a8087096613243cd8489075e2d4c585cad707fa205a575cb1310110c6e37a889b110200540448027010e2cbc18d881103e2079c5888aeb05fa2c2a597c881002a009c3fb8b13102207c419381e716212c4e044808716251bd637a86ce862f0224043831f062d2c4e18e83168deb1bd47838893011602245988b470b5615f45a646f58b5602ec0138d5f0ab9090e5608b0b04862cba0accb1316ae17fc30e87ed0bfe02ec0448027010e080c2af85e50dea05625abc881011600a400a8087096613243cd8843075e217c1c48b5696d3021c04584b496472da429f8b22962702ec00a8027040a2c8c10881f116252d860448b3501162d845b4857d112633a444350338c6a18cc1cd84270a7235445b55031805e00b415d502f8b3614c2816c599194540ae310858b09861ca27b4c5891ed140a625e84c1136d2f4e5e984aca04f189c7fdc5731ff5409601881731b1936ee2768dba9ed712f4394424b8b22092c7b5852a9163042c45850238c5a12cc04380ca976f177c3178027011200540428fc5176e0912091c0f1024540862fa8d731e95407e20a8e26a03b079c0f18940a037175415e50198216239a6dacdb50fe9363e6c78eca98bb164462e4ceb885a33ac3fa5017833614127fac0d91fe91c7e2c4871e9c1313d470440c18182246280ac0c70c5633e2809c1e911d9404609b802b0415403e08488f08b5f16bc2de500d8c1a0bba805c2ad044e0c12804c1e71d8d3d762fd8f5ca00f15fc57285bca00b06846e24ccd86223332801c2ab0bf607f463185470e721afa800c4c119f53bbe1488eee8f271e4c2564c5d83d21042181c30318b93ffe16c82029ffb0ce43674ffb83ce10427f1c0e7038d3f062238fe289ef181c27b864e8cbb0c9c2fa856d0c9619746c54c8b835a3f0262fc4c90959192e0fe864a9657317c5958b1698bf317c109820f18dd317e62f821919153fe602d80d704de36c243dc5f10b2221ea42dc85b06723bc41b281c106113fde2f68fb7898e18da7d9c327055e0bfa7c4c59b0a7103de07b84ae9e1f064406e8678995b0a3c11b4c6b98d631c4656820d193131ae635821b04223212635cc6b042a3162781c33b0c9d3bfe26087289b4f079c0f188fe9af722040f487d497432e840654ca58412081416b8d3e991300ac0884c87806a01ba5f7c175179b005c5e64bed855e0c025e9c1ad02e92f3601683aa977304ec5c14b55809207c40f5859d0a61075e0eb828b04052c160238116912f087456846f186ee3d1a2d3c53d07761bc42d348898b322fba2bfc293041110462bf85c7082115fe2bf861290e70f0c7ca8d3c90db10ac228486590ca24c42b685730aee24b4495891710d30f04305851316c621a478a486588fe12244324869873e35ec2af4865922e15bc2ba892d1f6e24aa1e1c5190786157a431c4cf084d216e0de833706c920c62618c688183143c39987430182149a412c3211b4d207e02b8fb2903b29b42c78a32902b071c2668e0a8fff067428247f588660dbc1da414f8346053c0e34127833a049a3f3c4c7095d1f860f38b668f87199c03747b9821630d23cec2ab1b0d) (ReplayFast.packedGroup 6 0x1740da832d81b22e320dac1a5170a0a040d38b8f0c7610ec0d08b7700fe062c0628db10cf21b7437085a90a76082474f82c5065a2dfa092c00b16fe0eec29d8e9e81e72aec06a80c501e62e4c23a821d16f620f474e81b5058a14ec5c483d5024a2e3c0d68b7719ba1a0c34086f30cce01bc002875b171911d623a8aba81e72aec0798475843e2e02079cabb01aa03cc5bb81ad171e0314542821d16f62e0c41e81251d3a0b5c1688b890a9e179a0dac0c50aaa3a5a092c0d5086e38845c640f3824a2aec0da8b89087203cc10e81cf16f506d60db811d02d206d45428475024a2aec23b80f381e601fc0c580c50ce9049655d827b050209d45bf8b851702049410e8b7a82cf0b1410141259a920d04741403396ea19ac5bc8b1101d20a1416282050a7600cc6ac807502720f2433f816707ca2e1c5c68b8906d610b41db86ef0d02049233fc0e902cb05946ac40338cd62de45888b91003600cc024804b0df62e0c1788b8717222e341eb866b16f203a403c83e5171210b41b58ac30dd61bbc373871d071a0fe44048f470cfe2e3a58dc21d16f62e0c16a8d488cd72e445c1866b16f6086c1ae8b808d532df444d800d90ea2e02004c19b00ba0b240038d710cae1a9c00681fe800f001c00486a88cb314ec1e483c11712018432c4b1988d22e3a588c18f03222dd416f8b84961f2e4405b80b3016a02bc5858abb15be2c3610d8b80961708745c842c7971a10b421782c717112c266a78da095fb21645c14af785222a1401580ff15ee179c761860b04152bde01582910a9a21e41054af587722bc61ea8b9095df10bc6d74aed9d3208da574cb831ac22dea56fc06301d2032a56bc08104f235c2569cb8305aa2df2568c3791cb12b165c182d516e92b0e1db8e310a7615045c98b7d19b600646ac4ac18af62e0a55fc3cb170e012c1e486bd8d7a01da55ec3b7155f15045c848a386a22e0a44dc35d1705221e06f845491070b545c1487d88720ee243cc2d3170521d610a8b9090db0a6c5c846bd82ca2e0a338c015172111de2188b8c858f11dc5c7429b84ea037c216806107a2087c10a821b15762e0c5be8b7b0cd635845bc8b8503220a6c718836900160dbc1638671171613ec1fc8f47171d0a6e35e821b16f6087c55d8b830cd62de410a8b7d1ac22e140c880df04ea0a6c11c842d00c21bb46b880810d5a2dfa35ec53d07a210b435e86ed077121ae3248fa090c310b45c6485f86a62e1242cc3511709213e1ae8b7890932e441088b7b1bae2e0a422c07902a7054c5c148358a860dac21c83ba905f39943c348278b22163c499446f88de179a23ac4751a7d205e66b899490233e5471d480d820a042c45148099012305c1ff8b8c9013101c1fd8b8a875f00bc0ed8ee7075d1ff66b586728fef006c1e347e580aa04623eac04d02311f1e1fd886c8f8318ec4f147b3827204523d3cd9708a11e2e6a98421001e0ed23bfc77f18e232641078b4a8eff1dfc10b8211161d1dfe62c821d16391a4e7c38f908c3b3d540f641f195a607c456e82131805180e07f817483e307c410a8ad08b4f180430e847f04c3057408a41599656169c13081588b4f2cac10d821d04222c6a2bec58f122d0bd630182f48af703a40b280788953012c03a401d803200bc1d64015804a005400e879b02310c5e0f0892e803b00740db879b0f162e6461d85a70116021c25a84d11d420c5c25483170f3621ac42488350f8e188434944a98f3614042be87230c3e12a434b88450af61f5a254c79b0c3e203425488608d2739742bd457d8f6612ec25c882e8af7023c0858188803b00742be44a986662c4a00ecc3b0b2a1e6c2d3801d172e12a434986210af639ec3b686550e26348c3bf810b1e5e1bf23bfc0890f821f9411388670ff91a4e3cd801d1e1221622bec79b003a15f408587a68afb1a4c2548b970f36169c00e857b0afa1dfc3d3c573109d1dfe310808b010e3bfc3b687790e263a9c7508b3f099212d426887a7108a220c43a83891c6d1c660859000881f166c2074693803a15cc43e45a78982130c25e882f107e2122254c08b010a021c5d384a9173a30ca254c08b010a021c5d38bde89432d8c2548f14884b0414525440f899e0e84212431797d62d24432401d862e00721f6c4c909610c5e2348b6883e3085c10f8bfe80530ce46ff401d80520c5c3f68809003a02e405e80af01761fb45d080150112009c0438b1306661dfc2f1861d06a207c40f58261842e087c10e8c5683e3021400a8089004e098434981f0862f00a410e8217062e20440438f4316260ccc3fb832311360aac2fc8d5c862f224c014821d043e30ec3ea815f8b1a32a40af86b483df0ac47e2402983de1fb4014888d1126009c05d820503de02bc00a8089010e3d0c61d88110faa089c2078d5905e21f5400a8089004e07ac7d340298052090e78a8015004e30ec0f541ef805207bc18b8809004e2c4c6c88242862f07bc014831707d9103e59a854116310fb600a8089004e021c2ca8aeb10120d3c18c81eb0bca14ca18bc1ef081e02240438809062e0ccc684835107da178c30e888c881f30ec057801500ea3564575840f101107be01481ef0e32169c4048693015e005403a8d59081f009c00a81eb0176082c05e833309423e843fb88930faa226c44681e30b46103a2d3c1ef10120ccc2d34693810a))) (q (q (ReplayFast.packedGroup 6 0x1e5c68b19036a00b408f83c70a7602ac5ba80a301de2a140ce842f0cae01fc0038b7716fa03fc16f411f87ca2aec1418b7d023e06660cc8b80823f00ac08f828508ed0a0e1f281da823f02ac5ba805d014603bc08f828705062e145bf819b01020bb421d8d70823f02ac5ba80a301de007c01280db01962b7c06680eb171a2aec5bc813f031e047c5ea86810002199c33a447788ee2e4c2aa82048aaf00ac0b3454f814603bc01586570a9b0b14103432b856a04020a9c6910dbe0caa055c0ab02a62e041428b7d1092076a0a9c153060f2aec0ccc21f1721054e05580b5002e054a0cbc86d171902ae0cb8b8501562df443a88a31701065e07d8b7701fa03bc0158323060e065c347854d088e06645c7454d81562df40128b9105c7036c10a821717022b7c55d419983320bf417142c790c22e220cbc43b01f62ddc0cb80ab16fa017c03f80a3058e36c2183c307087706d45c642e385c62dfa183cb9301f62ddc0cb80ab16fa017c03f80a3060e35c4376812908e22e2441a8b73170e0f247ef8af115750c1e07e80fb087610e45c78d1317110b8e11b8ef9046102ae44180aa85bf153c2ab85e684e300ac10240ab8056080a051c0a304da00ac10180a301562e4c14081648157028c13680ef005602ac222844708822e345c48b8f171609c410582c504fe0b7c5ba81271a021fd216fc02b014609b4138820b150a03ec17182df170a3bec36e427f87a62afc55d4271814600b400b801f004a2a1413882b7014909c605585b50a7611045c58447171e11145c480a304da03bc01580db046e2dfc13c8b8506962d9416281c98ed22dd2055c0a304da007c012802b01b6032c055823716fe09e45c28b0f15d102ae012826d003e028c016801700562a1415b8205014b15347e740a384da007c012802b01b62df4138827717022dfc051829d0461028e5be827716fe09b4015823704fe2e4c2208b8b088a2e241b78447171e007c5c6827716fe09c45c0827d170a02ac05280a301de00b400b802505f60adc187830716ee066434686ed0f5a2dec0e4801100722aec55f8abc8dd30d445c046e183262bba36ec27916fd00160cd813f000a2c24354c1b50ceb19d40374005833601740da8001000a000c01c811f16f61a0c6b58e9d0de614ec3ad8b890aaa2e4c33fc431050235c2338cb890ce214f45c8467197120dac21683c9076f0edc2d4c6ed0e121dba210cb8717120dac216806101160f240da80db087e10845c9889b16f20fa403180e915be37046e3828716fa2dfc5c2854303221fe456b4421887e036c1448adf07d1083622280db051219c456f41d988420ed2079c0db04da09d456f8b8081b708342d48abb03b20f245c680b301b604e4039804b170e0f5c5c840db8b522aec0ec83c90166036c4228b7481b72e3421785a9157619ac5bc81d9079206d406d8b8901e62df433f81ab170a09f416486a90a76223c5c5808318ed19fe2d48abb03b20f240798b7d0cfe09c45608b808cff2ddc5c6842f036a3fca33ac3dd172107665c681d9085e08365c780db08d22e220eccb8d031607645bc85a9157619d45c281af035606cc5ba8e71171e08346bc86830e1a1dba106c0db171203cc5be80b302722ee41f28e810af62dec1068b808ceb2e340da86750cfe07645bc80f316fa017c0c5827d0d522dd40d88aef171d1aa60798b7d171a06d413e80088cff2e340da80f316fa01fc0518b77035206ac5ba80091709076e0ed8aba836b036406e81b48ceb14ec06d8b890b522aec1f2866b16f2036c5c480f316fa031c05983c7111e006c5c58073010604e40968b751ace2e140d581b3096916a607983d596fa076e10b8b9081b703cc5be80db16ea06bc5c2827d031606a45bb807f171a068c5bc80dd03622e3c02f81db15760f4c57741db81b62dd41ea815503b5158e1e58df887ab2e3406d8b7503522ddc03f818b01e62df402f81a316f203740d78b8504fa06c45c783c915dd08061e483e7172236fc5c341db816601e206dcb8d03b22de406e842d01e62df402f818b0166388455d81db170a06ac5bb807f04020f547f98d710dda0ee41e480da87ab08045c681d916f2076c5c281b3171e13ec21680dd01e62df41388b8107aa0f2437483b887ab2e340ec8b79085a03747108ac1157508060798aaf16f9076e5c681d916f210b406e80f316fa09f4557800883b303cc35440db827201e206bc0db01ae06d65bc866b1575059643c8b8481e702cc062816516ea06d407981d9040600640a9c1531ab107660b28ac4836b05945ba80b3018a04e40da8abb1ab200644418202836b05945ba80c5170611d416a883c82cb03140ec82c502ca2aec07981b5027e01b45c98b7908ea06840d381cf1d2e39c45c78f290a762e24093843707a9076605980c5040600640e781d90272356423a8aba83b3031410181d903b62a1423780c50406006405980f300ea0f243358b7903ae2dfc04082090a76062c5c48b8d01ba10b41dc878b0dde09e43408b851af206ac73841658ac602cc100811d172200cc5c0821b17062dec02481648ac702cc0628205041200646ac82f1170503ce5c88abb018a087410f8b7b17062e0441e82d505a62dd4079884e88eb2c2c5bd43d58d061bcc1dc41b597222e0c2d080c5042e2df40da8b7505aa080c10481db08e2158a0dac13f16f2) (ReplayFast.packedGroup 6 0x3a5c588801916f602ac0658d5900ea04e41e4866b16f200cc5c98b8d088e2e3c27d81b50852115438586a3037502ae5c880e91619017e5c88033172608345c0805f04362dea02fc0f3172200cc5c9820d170202ac05a8e9700bd03ce5c88033172608345c0855500bd02ae0198b93088a2e4400a806301b6032c0198b93041a2e045c8829300bf08545be40339722017c29f8b7d0a7602ac05a803281572e4402f853b0a7a2e2429f8b7d07ca01d45eb87f680bf2e3402f8b8917220a6c5c08ac100be2e245c8829b17020f440da866b16f20f9c5c380ab0ce21bb45c7870908421f1c5c5405f9722017c05b843d171a2e2c7a88b8101e60efc67684a9170e107c73e8f1d0df60f5c4ed40f38b42017c5c68f510cd62de42218b8f09f610f40798cb70b3216542cb894314ae287452f81e50a1e202412540f38fb6142202fcb91002a018c003805f1702085410d8b7d16f601240e7803106ea0df45aa405f97220054079866b16f2018c06d80e91b8e2b7c6e08b7f050e2df404081cd10922e1402f8b7503220b245c681ff036a1a9c33f40d788820a2456f40ab885a0f2c6de40a38cd62de42168447171e2afc27d888680672a146528b82801b04fc562400995ca03ac5bc8b8d000b2e0c16282d505a62dd40028b84800f001c5c4800d16ee002421b8433171e12ac5c54009971a00245c9803316fa04945c7801f004a028c5bc866b1f822aec1098b808147035c0a9843b00662df40038b8901562dd402e80a301de005c0c78e211aa635c455d81390dda0802004c125171e035c21d8007171202ac5ba80a301de005c01280db02ca2e045c6800916f2063c7108abb15be03a421f8d59171604e40418d52801305945c080ab16ea00cc5be843b0146001c5c4854300120a0a0b2c033024321d45be40d780662df40038b8901562dd4051843b01ae2e4c2a18009170a0a1c0cb40d780662df40558b75014603bc14a828f170a2dfc0cd82c91b9500ce0908b790cd62aec0b2853b01562dd402e8033050a2e0406b80a305162dfc0408291170a066c6b886ed000e2bd45c44121806605941458b7f0102028c1428b8101ae02ac5ba805d05222e140cd8d711ad603bc00b8d53024204e455d865900ed059601982851702035c0558b7505222e140cd828b16fe02042a74033801a2ddc07f80ab16ea028c077802b150a10ec0198b93014a054c10582c50cae066c57b8b8480672e340038b8901562dd4077802b00662aec1e982710a760ee4377868104060b1477481648067001c5c480ab0056080c5c8803305362e02093c4f9089d0496015827f16fa0494148816704fe2df409280ab16ea06740068b77014603bc21d865701022dfc1878c30824b2e140038b8901de02ac5ba82b7024e1a0c3798d6b04fe2df40ce805d014610ec32b8ad702490ade13f8b7d058a02ac00384d10056304c103427f8876001c5c4827f1726150c43a8b8101562dd4051800915f909fe43a8b8101562dd40ce80a301de0a2421d81530cae09fc1648b7905070d545c24153801a2ddc015808102a62dfa13fc875170210ec0558b75033a028c0778d530cae0d0c5dc4201840201da0a9c173046d00360038b8901562dd402e80a300fe06541418b7d04fe2e0417680d70a7600345c784371aaa19e409c86f307720eec1e4836b170e084c7ef8aba801b001c5c48861001a2e4c1638b850c9200940a9801f01b602ac0b4802d002e0b7c162834b056e040216fc07f01562dd40ca827f1702035c16f42c784fe0b1c5c0427f801a2e4c0558b7500fe001c5c480a3003e009406d8289087609fc0658adf01d62aec5bc8b8d027e10b46aa427f801a2e4c0558b75032a01fc0038b8900ba028c21484410cf22e2c5c686f304fd0bb60068b9301562dd40ca807f000e2e2402e80a31702035c19586790de60bb42208b8b171a09fe1b7827f07690bb60558b7501b600345c98b8102a60bb41418b7d05922e144358b8f004a007c06580d7032a028c03f805d065619e43908f930c72136a195c0ab16ea0a0c5be82ed05922e140a9800d1726001c5c4801f004a036c214843701963bcc5c742ed800e2e244308b8101ae0bb2163c0d705062df40558b750ed6001c1634153801a2e4c1418b7d01562dd40ca80ef052a0a3c5c28b7f05fa054c0b74197832e2e02006c43b05062df400680ab16ea0a0c5be832b17060d0e16488588657001c1a18b88850700ac141832b01ae0dc45c0432b82d20a0c195802b0a9a0bb2195c007171202ac015843917260a4c195820a868710e4176c0ab16ea01fc0ca82df81de028c32b4283800e2e2443080ab000e05a4141829308762dd40ca807f00ba028c6d886810aae1dca141c3430201001e16f8b7d01562dd400382c9170a2e0c374828304262aea16fc2831576001c162802b1b220662141c2830782005c35e4283971a2c640da802d05060f1c0558b75033a10bc16f83e515750b7e0168283078e0f240558b75014603bc16f8d791aa61a0400087c285bf001c16280ab16ea04fc5c18b7905be2df4164885e85bf00ac1034283800e0b140558b75014603bc00b802b019202dc2148443087a082c5c78b8b171a2df40ce8083036a0b245c28b831aa604e4141807306a62aec08fc13f16f1001e0558b75014603bc0038429088610f45c78b8b171a067404181b50cad)) (q (ReplayFast.packedGroup 6 0x21443f2853684ef187c31189d48457057422441cd839a09dc1154ac18982042c4974abf88820fda55ec089169d2aee03f8d6e861b06ac1868602955f17b46f44a85863a0c4a52fc1850e41289e26189da943b130479941af835e068c1b04961835e04da4a1c08104de35c2211c76b1b921fd20ccc1991fd20d9a20ec4cd0b86108c0728229884608a420e48b7916e28a42c9894e916f16442c7893091473de44a7858d14d9226e2c8858f10c922260f38e230f4b15a43d2488588fa0452441c5f30ada184a436c0d310d921d608288bc817702ec7ca887490f3042c4b048758c1e356c408486d87fa10ac0a4486b820a4062430c4bd1389140e25e8a4088273bfc391838308961bf4281817f0825217e5f88acd043e2f9a42ccbf10bb2307a427c5e508711476301851d02e9212615681e70d7921160858105117517be2f78b3e84fb1ee44dc427984fa09e4641483d83c20b1a38ac715058120d6276888b0c0e193c72881ab0c0520563fc8eaa90132cfc26e8e150a111fe62368e1b095d1fde4ce89fe8fc3178c2ef8aec89eb13d473c47c38bca178c74c8fca8f832f4c25945f7821a043c01844d98bee1362106c2b504190dfe1bf8bbc8f5b17b473f47938ae640223bdc0811ff11dde2608e488ee7084c747476b88663c8a2b1c42d0ac500260ad800881af022c06b4769899e3dfa3a4c5971c191cae0678c868e4b0a8c44443c38c160f0a346c5990d191c8626384ac8df7181c70446e980c634ca36fc5991f551b762c4877a8d7b16247b246a98b1e33f2353c4c11e311a8626088848d3716347b346918b223db2347c5911c691a361908fae8d070c74669467f8566289a33ac597194d19c60718e268cd710543d0465b80a20ddc20a83aa8cb30d3c31b429185220822181c4bb07120c0a325c5fb0c95195e1028e9d0a2e14ca329c2a710ed18e615385c2852717fc6748f0116da0a4c41e45cd820e0b2a2bfc59f0d35155e2f58bd08aa737fc0198d648a9f17b4395454d899a14222a3c3a116c5150e27484e71a42192418481c506c9064619081908a53042c32d44ff874e0eb40288cf489b71ddc09b44d98a22168c2a344d38bd218042f342bb81fa0aea24dc055093511de8188e0e88eb11fc48c444988ca045221dc463022910e617482eb0522028a210cc45184604fc58e42018a1a0802169c2d30c9d0f5619782b11cbd0eee2fa8614876f0ccc1698cca86fb0c9c4894353885a11421a1c7510c521ccc3648342869716440f4872f1a6a0d0e80d8526865b123424488b6865717c473a431b89723dd2183c4bb09fd0bb62168e2085c703ac40a42df8892134c39242dd867613dc18442d787363e22169c36106be3f0432642c981c60272163c4c118a10ade26484268537373c7d0831285170c842cc8ff685131e4c259428781c60a0e026809884ff15cc50041b583ce06d41614271809201da125c4c50c6d086e2cb8cde8433162475a421587121f82106cf4310ce0cbc07d8e9f05dd082e2cc8cae84030e2402c41ff874613f20edc5cd19c907262e485c50982390a0dacc430a51068601686a0833318cc1af419783423f8a0c8c2a306bd059e156858903d2402c113831b1c690596260810b1e16117a0a9c593011e130c67041258b3a14da090c6c31685047e1138fb281db0c8c66440db8ae62972055c4c1097a28fa02fc5e50bc20b9a01cc42f033e1b8a019c2951d0d00260238e06800f03747024005839e3a740f68f5316c5000e0018b8d10c22e242178b188007000c02f8b7d10f200cc55d8d4b08e9000e0198abb07aa001c5c08005170a00cc55d8d4916f600e4001800916ea03ac5bc813f171a066c066805b03ae2dfc56b86650d51001e002803315760864109800716f6073c5be4007800602d40198abb0426080c5be4005800e2df40198abb171a06640018033157603ac0024007800600245ba81f7170a033400380db0c1e1dac1778b77056205d2006c4fb09b10026001800d00662aec542805f16fa00243058d3f1b222b4c02fc03303b500365c08121000600cc0038b830e9203b2001c00300660c1a001cb8100062e42002c00516f1000e001853b00bd000e0198abb0006019c10b8b7c800700540198abb000e036c5428003042e087402f8b7d16f62e0c6e08d49039e0b5c6b0842905a20cb45688b8707b602ac5c48c25001a213a055cb87170a2e4c221843d077e2e3c329841f10121f02051cd3f0409000e00a80db0512032c001805f80662aec10b821d16fa3a745bd4003802a2e340198abb08822e2c2228b891b6e1bcc3348447171e0f740da805f16fa154c0018b1b00de2dd45c1835d023d000e0198abb000e2a14001803b00722e1c5bd8d49039e2b4416282dd0391017e0198217157500ce06d8063172200540198b930156049402f8b81051216b4065405f971a0494055853b00be2e240198b931722005403180db085a0f440908293019611040518b8b0e120dbc3fc4125815600cc5c98b91150a02d40748b81024a2df410d8b7b170620f416880a4824b2e4405b80b5002a0b8a055cb91002a02ac5be8125016a02dc171412580be2e245c880ab16fa15040198b93002a19ac5bc806301b604845c0828901ae2e340658b8b085a0f44223836f076e2e3a079c04b1ab102ae0198b93172200543358b7900c6036c149857f19b6) (ReplayFast.packedGroup 6 0x29221a0c0150ab639542e0851b06260a7468e433f867e0d040654749814a153631585c286071e4c18189fc84ff15dc13f44ff89fe1d22171c59716d60b8c2a647938606162c4ed43bf8b5a0efc2ae47679d66111c580474d8672258236ec61f0c4229ba357c621139117be26084c313ad15e64fa84bb13bd0abe5a1891c839b0164011816d141a27fc4bb89ad039a27dc25e82af0516190449185910ecd0abe0b68977135a27b415789ff00461c642c48a08839b26b402c8a0d08f627b43dc86bf0da217ba0b6c6dd0f2607340b642cf8642007a0e6cd830eaa19044d3828b105905b63c986dd0bea360c3ab87550da61b2c4af8327055e214c66482cf059a1d347d9816d13f215e40e684c1097a27920e6c19d0bea008c3f987350b1207343578d6b1af204e425145798da63ecc01189e71dfe15e44fe49f99b061d5c369874d02d2214c26884c5095d257e36e87931b061d5c69a87b913451e4e36e85f500b2008c500895f08f627e425e87930b12282a4afc059140227bc2fa895f0eae3d5a4afcd350f711e4e2b986148dbb01644bc89710f26257a341c2270db919061938cd90da219042688bed02d21f9a212c10b1a7508d674c823480b3016423f80590bda10944ff8abd06661b3c5868683141220ac4bb8a051ed120ae199831d0c1220ac5804abd884a2af257ac2a70b7d20ae666886689e72d0c4b84425884a13cc05f842509e60164190801f060520860118e7a89e73fec212c42509e61e4648e858d13f913ce02c84250b0e0c8457a44259042008c41589f1097a10942798e7b12e113ce3048eb305e23824279831b0f2110964f884bd084a233a586c28b00b12af64ff805910562c342c385910b1e248c55e89e0961b26b401189f7097a18a43648e2295eb2abc4ed858b13f92b3625e8614957b0c845574a798ada27ea4f9c6071c9527a61138e6692c3182417882d283ff12f44b74101820207fc018488b898612f44ec430189da0c02439c2ad0d35216e19c8245067520b64af8f5b120d20ae23d80599c9e0162411c2a705bb1bec16e481f81ca0272009c01315791c5600987149037004c57a43b780260eda2fbc0130bed066600981988177004c05d45538026154a2a1c0130a850b4e00982d28f07004c3c14819802621ca16ec01305b92046009881e8067004c01947f7802620423f7c0131e091f7600990248f57004c3f74797802640523c8c01310b50cee009833a8efb004c7f5430980260c223bac0131f811c8e0098fbc8b93004c7ca457d80263e021c8c013072115960098df08a4f004c6e344e180263a12269c0131ce512e60098b6e853b004c14e437f802638b2192c01319ed0c6e0098d2085b7004c67c40cb8026032a018c013006108662cc8bba80d3164403441ab8992222a034c1e91581016602c85fd1c1217a403484c909da36ec6148ed3035612d41bf8efd07ee134c23c802d091a0b6c4b041ab8356147202cc05901831324034c4ed0635016600980690046016440d89e713ae27b42c784c30ea227ac30384ed0df636ec7818ed30b420a9c4f48301043215943188635044e030202cc4c1064a1fdc2768ed300460c0c32a875900b2026c5048a050e3d016676589dd00b227ca22cc5910af90c9627084c506373b4c18043038b1e16244ef43018c0e2052165c59f1a0d0a362768eb280d301a44d3828d1342165c5dd89a90ad2269c034828d1342165c5dd89a90a1a13247b889a3090a269425c82cb0b220c8448342cb80461d4439981e70a4d0a364d180230b1e12144d2831b0659044e2cf8e3880d3268c4d38023135a044c03489a509722ad44af833913561b3c2c48d8f135101a626484e11da63acc2a681c300d1044e4d389ad1346268408984e1098a3b4c759848700d1044e4d280598ae612fc1c483030b8e172422c8058818708dc656828d0c9902fe2c88589124102c619183008047187c01186211415026e4f68f8313fd008e2768ee5004501a630384af00cb3ed475540238c4618844d54013802601a403284850045018e1b5838a804317142e782ca803f165c5574013802620ac00f80210026018c3ee80678bea1e72031c013004201a40328e6909a2018c19183390eea20b2031c01f0042004c307806500ce0bbc15480631b0e17cc367882280c7007c0108013105a17c46c3401f80261e44243801f0026026c3be8818803f004c2408790802711f4058848b0186007c009811300ce018c17c8ed915aa300410b8c0c8163120c245801f0026044c76c80b1017e071c268809b00ce018c19287ab037234ac5f18acd0e46083c2b043259db20c943bec4b91e110c9600f801302261e5c0dc8c0683f70abc0fd8325059915ae09f813b14f1008e3be80230ad52c2e2638466961310b41da4afd8b161852050c0a100dd0c0e2c7830295ef1cb439b86d10d761b240b343b7863a0ccc6be83b695eb0cec1694af183820d9a502caf114d215d45024af18ade15a44ff4aef851a1f824d8c9a10ae226c2576cf13057e17442eb8cce95d3145c0e7853286930d2427b42dd85ba0cec70c4ae5933a291256fc33706c10946128886695a718ac2dd478b8f42358c2668dde8e2b021c63c4529875a0ea42cd8b6c83b314a4085871480171e2c00581d895a30c7c1894ac588560ff42278d9701212b0e218845493ab2f040bf8c0c8893))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c277860283b309fc78a81e11fde16542f580050aee082c0ec89ef12da27ac48c84091e9625b2204c58d00461afc36486d10c52047c25b8ed51345076613f8f150a26102413f8f1516c615dc01181e10702001475481d8881316542f58ed51a8a132420446fd898a1f020ecc1d909821bf20ecc1d912cd1bf6391858d0df91c8e0ec88f68dfb1bf40ecc2ad03b11bf643c86fc8d5f3c5433fc1e11d510ba6174826284ff09fc32dc5ab1b7516f6155871884ff082c13f45b386e6265213fc27f000a15dc6c185730eae25c448e85af9a6a2d0a2bec1c10af905760ab815d06c115662f5852f0bcd007e74f8558800b001400f801506930d2437d83470ca6032a1a3c3470b663bc22d6c3a1205d15765d88f888ab7187c3108a748ab3081414282628aab382c28443bd8ada27721cfca030b1a247a1c8c6210e5240ac2c68864800b082c002801f0b2a16ec1c88d9f0882385a1c8cf151a8a3c545b180570a2617ac00a8722800b007c002839f0aaa0ef4307820b1c5635141c84555803e16542aa80c7016e00541de82db19750fa61028cdb146d0e462f5801503aa1ba41c883e88aab165400a85391f920e421cfc01f073e138e2ca8d9e873f007c002820b0b2a37541cf8f150c1a07ac5748afa887f025c6a88fc2881316546238df70a650f7e7a3818485d33cd4133414b8b922e6a002c01f0b2a102400283df0c2217ac2518fd50c1e0ba42aa855b087e052c2ac8b0a887f005421f8c4700ae172427182ee887f16542f2843e8ab70c8c1a88d89199115562ca85eb0a72118470085c285d3183c00f85950bd6082c17481330aaa15662308ed50ff1155600f8595002a15642988a130f550ba61748f550aa91026002801f0b2a082c2044559802a14e429983a50f5515562f585330bca178421c440985e210241e2c5e50789146e1388fdf0a7114662b6857711a1138e2ca8ae919b61f2c0f5443f8a2e0bbc66d8e9d0b790e561ca8c46878b3d5429942e985d60f14174441d802a3f541d08c9d0a62145c2fb44099f4a2ba469e43df8aee281a1e2cae91f450016308801f16c63c5402b85130b2a17ac00a800509463f543f740059e2a0bc4306801516c6015c40c8877041600121dfc84b0b2e0efc20e43c39096165c1ef841c8783223c73543bf8b423b721d1c22502a5070e2618a1081b715cc0e1401f803e036c24180a4837b188c35740db81b6007c23e80a482a315b447540db851a007c1058151002a036c5b5829f054e06f470e80ca837b165c0638d9e81b7036c44d81bd0b260e4e4ce893684a31f9c21f8288838715b453541bd8ada28920a8c01f09160292095c56d14ad036e79b80db179617142e88d870fe5036e79b8bcb01b502962b9857714f1007e00f8487003e0bc40528335066e0e8c1e280a50726007c1788335066e0e8c2d685bb0b2e3cdc2c383231ffa0efc13f876509a2183465f40a5803e0bc400a80a5054e04ac0e183610c6618d428484e305b504ae00f82f107260294153829f002a0efc0a880cb037a04ac12882e50aaa18442778e6a877f122c00f4151803e0bc42d68e5506c218340a88fd108110e8e00a831b019637b457843938902007a173cb0b17de1f9a052cded06bd007e0528115003d029623d801f022a0294433832f0562183410586ad14be035e23682ee814b0e8c00f81150b2e16ec2d685c3054e035c19b820b002a133c0528d4d084d029626785ed0c1a01541c985c91c02029417343a39ffa274c1058e6d074609fc2f883c10c2e1d642bb83be87830f0c063801f03420fdc144c4c705110e8e00f83c31ada0f0423e83e9177e0e8a1e1c01f07860452204c5ad078a15621e1c01f023606841e18f470f1d0f0e00f811b0fcd0efe75d865487473e3c58283e881af005418d85af0195007e06b8597002a366c2e185bb054e16b4065801f099a0b460df84e30a11007e00f86110946035c2cb85c3054e16ec2d68d9b002a032c1e084ef1f19035e06b82d109ba061470b4341837e0d8431a850885c700542e087db063606fc28442d181ae131470b84dd1dfa32ec4044251802a395456f877c83f3386c25a40d7841639b400f8ffd0c22005425183c101ae134423684eb09de0c6c2e082d10b420cbc4e981f901b7146c06d810b100d035e308801f09460f04105860d01ae0ac443381850ab61ab468f855c81af184400f860d09460f0423c8f8d197609441f487f902ea18c425a85c301ae16ea16cc4c109863432128c01f074e082c30683e104a20ac41978f4310ce05c435683bf0682347c7e64251803e0e9c1f08bbf002a094423684eb09de0c6c2e1863105a20b641e183a285b30b643a442d19bda309c1af82d10e91094600f83a707c22efc3068f8d08f21fe40ba8631096a16ec1bb85ad07ed007e585847d1ffa09fc30684c705c6134423481f90b4239542e0855d0ab216ec00f851904a22f341d1cf470f810b8e26385ed0fce297c1d18509037e38541718bcc87471c841bb865b0c1a0e8c2048efd07ee11e42d68f1e87471c841bb85ed0cfe183400a8597074616ec2e485e70062152c65d44098e42082c0f68ffd04fe183452f83f71cda3bf42d684790aba0b542f8861f1b061d5c69a8cb91c6620b425d8409203a2eb2416c9b11f3621923f9c57311dd1e4e2f685e68e931d242e0455b895a18b42f3451b8ae6) (q (ReplayFast.packedGroup 6 0x18643ab8d3514ae162c48080db0c321d5c69a8a570b16019c24088a694af164c2c68b43130129166b98b4284a3078c5a188211a4d06860d08250946f348c61b48a1820a2282516c02311162f12515c1e3204128963dc88f8903f130c636409d813a3e4c40f4a1787d20bba508c79d114d281e68e8351062520662c7859111f51aa635489b31031281632e88fa94071dfc6888c6a94031eac2f349f981b618624fac60917b60bba4f7c5a11c312076790881c90373a64061457d85a60cf4704857d1035277e6208c21027e2c5a40fc81f0b7d275e0638174939b12f453149b1898229424d1c4bd14b525f600c80968dfb130c51742e785ce2f3437e409b92c2026a38fc9590e3e253a42ccce703ea1932413c82710b1171e2e38ed68a0713042814967898e11f418048638b1e18a242cca2b0b2625421ccc5970732218a378c4bd11d1176642c85d915b916de2db85be80e7012c03942e78de20b9c59e492792fa163c2c8892688b311644ed8593123925864b08967148d25f649b85931421259e1c18387145125861c28387142d043e25784b50c6234c474940218042043a4afc6231399254e4cc861292933ddc4f2485990b2050409f8bd8921300b41d645d98bb22b9a2a0c5950a2e14da1e9c3d3163914fe2658d068a7b14f429f8541198514f6648853d19350f4e64883d3192923ae14f835104622a122e9c0b5018a071a126c24d1e4d000e01b8035000514962cd8aae881f1d4439983870a4a174c5ee414b8f56052a0e4c4c3124d043e0e48614821b103c64e80d1021a043c3d548b38b12162c4bf489b821624ea273c4c109cd21a62e9845c90b7061462f44258bea1092429c0451639211e2c68bc4906f14442d18f5c84d3166413448238976185221dc5e3195a10ec32648198b162422403cb43127d1f7626183ba8dbf188436f47c39f3a1f9a3cec58d0b162282212c2ab08491e5e2c58c688f07079c7a5477d8a261eb23b2c3cf16951b7e2c68f6a8d5326cc48844f589ea2f0a168c4c505a1195e2cb8af48ca30ccc42d40a5814a281206fc0df15850ebe2ef87c283b717140ed400d885e00320e7c1cf075d0bb606a82ec89eb181c27a4543816e150a28ac05914010e5628a839488770c2c577415782ae10ea2e6c30f199916e63108e448b630c8436f455d850a195a0edc62503b5001e0c98006801b064c00643af80320eba2adcb130fb915563118ec88a9f12fc3544543817a1e5a28cc2ab0d35142608288b289ef16642a7425185120fdc063811b04a10b9e06382e689d33a9c3c144e7897a28f224ec9d31789111e06d86230b8a173c31089bb0b9a230a204c4c314550f0e3058f311e890ef60818b0a872313044234345898625fa1a0c2ab0ec9036e10580da85d30e74558417182e212ca0b6c3210b320ba206dc16d08fa036a184c3e108f104ae27b83091c31036e06d812b002a0b8e32982dc85b3165416b839b16d6354415b41c38982070a0a8c34509ed04ae095816d01b606640028611093a0be40a841999e76139c2d886310ca2201c2844151802a054431981990b720c6c27482e282a300542e185bb054e0c6c2a1833b068104ae20481511cda04ac25e855d0721054606d8b6b002a208a076c58d1459036e0b68151091e10241e180db10320ef206dc16d0812054406d800510ee16542dd8d9f093a111c2d085eb0c220be42aa86350a0e03b41b040db8812036c0a8816d091e10240a883c30c220b6430f877c82a305b423e8150872339b428c4151881205441c88f37077910fe0b98836877b28d40028f970ada156a1c8c16d0b2e2dac6cf85bb01b611044294151800a10244cc81511e6e2f2c2b6839082a30014204899902da165c5b58d9f0b760a9c220822910a612dc24583bd0f3a15cc0a8404f809e10fa1c8c2af072228b2095c5730255214e16b839b1aa2107a416c933097625223bece6d0ef9208625e84c312f9206626084c31431202626084bd1309201e1aa85c08fe71fcc47f858912011fce2c6859113211e3e0298030883b163453743bd883a0ef45a0878e8fdf174c295479199c624dc2c68a44881305b443484088c2f1304261897a8c17182c57d440982da185c2048573098212f449b848f128110260b685730f2210222d7c5af0ead1f6e25e84c11471102600284c1097a1024247898e8c2f05b430b87db0f1e17d42b98f090f3a24dc24b88a48fb716341de879183c63aa23c7c0050ae623fa3bece330bea146230bc5190bea15cc71986230c421b744e483330d9d15762fa85731c6618845724519800a369c693441d8ae61b72204c0050ae6261a1dec0050ae62642157c5930b16254a0b6c5770efa05b42ae8409083a0ef428c858b09860aba28cc16d0ada280a157c821055d10762cc841d0a32019c157455d8ada15dc0b6855d13ba130c0028973073e20822aec00502da15dc30b89730bea157230bc91f12e63d6c4fd43918c2e0e443ab455d8efa0e8464e81030ab91df60b6899d1d291d96260810b151510260b680a4855f00142b6897282db082c204816c83b3076448b858b124107662c6859313bd05b63be81d9000a15dc308816d0f761d940118573144e1b0c2b982ae8efb00142bb857312e11d9605f87908e93167c557472389020be2204c1d916c60e9478a80150b2a17b47aa8e2b0f0509fe26384ad0966) (ReplayFast.packedGroup 6 0x10ac1fd877086a70f2c1a9483f802e2422416c59b19bd20ae02d80611689209e6058ad5079e3022411c01f10430e847c44819993a007a40acd7305851fde80988a8886f324421b8c96813b183c2e4809d00611f7609985b5017608123e1c4c9022516d630785b48ed316542f58e0a8e9b101c0c447359c5636522fbc5f70a2e16b2390c59305cd17de1ca85f719390436086801e8dc3042c52446a59a4a062231ac10b14a1185e0858a4c8b9b042c49e45cb83ce3b820e4c3210391171e25e84c1126916de08288a88b6b0ad47ed45b1928e06e4454455d89be3f9229cc6230c42230a207c567081d148e1bf826682db3a8c0e0816c89cb0cbc58144b189e23f9224ec4f10b6a3b3a22ec1ed005110ee06d843b089316247fd443b8892186421d8756889331740a88900887734d43c1899d0516262a21cc2d1107e13342cb86570b7e08a41f9831a8827119c0298dab0221102630f895e87ab0e2422e436780b2278a1b0c10b0586148c60a402182160082199c1dd08750c1e26387c282031da408042e7897e104a159c0dd0dc105b6151816c83df07041b2402981b600a20a8c1e7204100a6105801f06c20acc00f802902a207bc7fe8a1b1cda06f430a86290b9617cc3648c63129507be5808609063a07bc4338f430e9a17342f681151db62a320a8c0290566054400f8a1b05ce17d44bf88ff1b4e25942c9855485cf007c7368a1b0c2a0c1c17341518c22035e1998b13063a181c37d82dd02a20edc18d82f903820d8a014c2b300520acc272847b003e1844243848305f2035a173c623121d0ace10582b2840f0bc419781908343132c24781a105ce081a0edc1db0b8e1852159c2b3003e0d867368ffa8567007c159895103c6209c2048d2685670acc00f8361000a362c3ab861f07aa39b423d836687ab362c3ab8d350be2187c0e18615124e078c6294361800a24ac73688308567036c00f83d506c20acc41381e718ba076c41683428567007c1ea83611b161d5c69a82b286c310e46c587571a6a11241b0892a8893362c3ab8d350be2187c2248593104640747a5898e8893250425d88ff0c3e39b41dd4447988630121eac3d5088e007c62e81e703b6209c48287dd1265111e1ea801f08732654515895087ab11ec00f8d8b0eae34d421c83d505670acc8138c688873362c3ab861f0872409c39a44399b161d5c69a81c318d2249c2c987b912fd0f5649b87b911fd0d9e50d872886c32d0c4bf42e58d4a1dba159c78310310a3e54f8aa5041e2a0a106d0311dd50496043808b0961035e08a80a518e2303476d81e510190276099843880bf034c562401f803e0ba4172805f10ee0d4404e832f066a036c2ca8945054635a4147405f803e0ba41598f37013a17ac172805f0a262db42c38125088e228202fc09d00be3acc30485951dce3f242f283e901ad017e17282b31e6e027406d85eb0b2a3b9c4a28fc900be1794346820d11d62082172c48b003d017e2ca8ee71f920fa402f428f822a2bfc14742b38906007a147c80d1819007e78a801e81273e2c224401f803e0a8c049801f013a17ac2ca828f06722ac4773855d00be1184700428f9056007c2ca809301b617ac159820d096e1964705828e841b083424e428f803e0274049859505ca0acc1478361074a0e5c31a879b0ff21fda106ca350be20832172c59506ae3fda106ce6f04190b4e17883d485670c747fb428f86c218cc29c420d841a185a13fc35b0bd61654125401f9e2a007a103c1a1161504961588ec2803f024c04e827f0b3a0c84131826b003e0ce45808eb30ece0d8c14781a706fd007e00f847b024a167419082630322081c2a08fa8824b0bc42ce832104d616dc2d880191f5a026200fc59d0bd614fc2ce832104d6007c2f081251f5a389a13fc093013a1c84415827f06723acc1b2847b0ba611b471d82e50566081213fc5eb013a024c390881510560b4c2ca88210b6e0d9c31a860f0ff2213c13f482b8902024a390c59505a617ac04e82f110422054049882b069a18d42ca87210f8211b4235802b056a285a415c0930b2a17ac7db4821863a0cbc7a18363105616de2e98d050b6d20562ca8ca71f75185e3548fe7142108367cd86a88127184404e82d30126128c7e48fa50bca3b9a049c61105a6027417884a2803f219c116859d041a0c740f7832f056217ac00f8b0305de2804049814f10490b4e2ca85eb013a183c12584c509ba0c7440a425183c63b1a103c32104d619c41b341c986721824169412b8b162f1204ec25101b63c5447d8e57013a185c4bd898b0c422bf204eca2d1e2a094447d8e5701b6027452281c8813b09442ca8f151f92081c47d8a1501b631a404e85950ca63cec095409d813a286449f8821149d28b634689458ca6389c558492992d6162c4ba48fb84a22ad430b8f08914f042c75b8d190c25228606d8bc482571944575812a904307f40f1808f1751094617482510c221a3439282a3008a075c3918b3a860f184c3ab8d351686318c41085d10c29094623d85951142094406d86190eae229c5168307097a30bc6878ff6860f094445384bb01b618643af8727060e134406d88a104a22f14310862314be2442453c0db0c321d5c23d892920562512128c8a108f6036c30c8d3704a1228606d86190eae34d452b8f15114e24b447d85f3189a120445048a781b6))) (q (q (ReplayFast.packedGroup 6 0x325421783af0e121c1437680a71592001a053c0e5190a038458e8c95016e2a8c139827504de323464d8c83014e0fdc5ad8ee3005e0da42f38257195a1d6c322853b0535029e0728c8504de320c13a8c9b01c203da000cc9700020874649837b014e2ed407080e5190a09d41378c9b19062afc07bc0951c7e2cea053cc97192a10bc053866f0e1a0f42053cc9700020874649837b015e029c58e80e901ce3214622827504de326c6418abf07f200fc0bf84c918b2300407b81d10f1d029e10e8c9306da321407580a686db0dec13a8c9b157e0fe414c8752814f029c64a842f06da198438b84d686db01ac1d7836c843b325421783af07da1c2438386650dee19b410e8c8501ca03ac0748bb5163a0db61ed872a843b3254551827304ea09bc6468c9b190608745da83fd007e31640e8836d191e015c3b98b1d01ce139417f8c4489cb02dc057837507c600c41e38d030a963e2a10ecc8301c22c7464c821d18b2094c68b43ed875e3254066844f07fa2ed407288871909000664a8c97085e01745da80e101c60f4458e8c45192a0ebc066800107b711c4210400180b61c243828665000e000403743d1875e3254066845480bb325464b842f019a01f42388c2300ba0674056422f963a00d402d8c8500fa325421783af019a02d41fe805f089e08e411e87051676320c55d8039045e30e41878c8c875f0f2464a80b715460f4464c83dd07ae2c7464780e901c2039c1ba8469190a2ed462283c708e2325c27d8193184601741ed827304ea09bc6468c9b1906154418583ae87b73254217807d019a02b21d7c26f075e320a1e8cc9519220e661e88c988723323c1a7c3db19310cde71f8c82866b11b4210433382f230e2048c091047a3a34641430588da308a17fc17f1801091e6228b1d084205046dc8c0084672ba479841b1951a18da089c63b18f902ae05585a110963cda055c1b1048e1f6c21d80ab0466140c4048f37096e139c08985c705fe40a42cb8a5885ff17e41938682848f3cdc2cd85eb096e091c0558ed52052044c2e382330a0606c440484e70583047c128cf590da9091e25b83b10642171c79b859b0bd63b5481482330a06036c1284233896e08cc3ed83b1063a08cc3ed8fef096e0ec479b9033060108ce79b8597036210ec0558bbb072212dc7b886270466171c18f8889205108ce0d8880905563cdc2cb8bbb0722139c2b4869a83633cdc11987db096e06c47b89027015508ce25b83b1036308cc190831d20520ab42e3839118c61b243b08883036108ce190831d04663ff42814233a052171c3f680ab000a09420d8c7ed015505f608581051195050e2ce85eb1f120c841518637083209aa058c20b12aa05f40d88a2f0f76273c058808d0732050c5348a73014a21ca0a1c1b1145e02c4046859702fa133c7e340b182fa050c53080b1132e07d424088f083eb12f40828c3703721a920d8c1b10c4229ca0d8c9550b26050c53084bd0d8625540588b43132d060e08281b9164d05f64aa8a730b1a18840a18a610162185c4cb84bd1e55050e4aa80b1132e0aac0a18a690b223e14539862108f6293430b84c11c0505b61608f250d8e14ac0a7c71310d1050e4aa8a730286273c11380b1132e0aac59f8169090e0c144788a370da9050e4aa8a730b1a18840588997063a20b437e8120823b164c32a40b1823a273c0a78a2f016225542c986fd0c461b0c0588955023a3e6c4e740b1823a273c156814f01620bc40b68191044a0c8c17f86d51a4636142408616816304744e782ad029e1bf451788f1020a361435f86c70da21a7439380b102d20a2c5268b3f14c206e47df874d02c902c60588142829f04744e78a73029e2554113858d02fa078c7cd8ca10d8a05a43a1858307d638a20a7c183029e167c190811d139e06441518725104a0bc413381e1036e23c40468d81020a1b1c34e81891fee1304526417d94e616840be87cb12a905f608e89cf0b1a089c0f18555194236040be8de283070ce40a78a73023a273c2cb818312aa089c0d885bf06a20d3c55384c91a5106c67c98fa1088213241144183866e223419a8323023a273c15087250f96032c0f0832508821d3c0b483ec829f29cc08e89cf044a053c19181f51be61b5436b87cb1a461d0c2d08d851cce040c30b8c9d14d1053e30785971836165c08e8c31046608dc3f08321104a0644151802f03a20bbc0d1826b01c60dfc0a786750e9220b424184fe818730c41a383330ece3acc061885905de06c40e8882506fe1a3208ec60f0239050e0c18187036e023c4128954823b219c1128a7305623d0c197831d1d3e139417782f1131e0474412836312aa0a5c503858d048e077c35a87471a46293480782c2823b0bc4478811d036e041416186c70d12050a4c7c1e103c6079c4aa8a69104a1a342ab80e31755263676d843b10d525fe085898c80cb13240328e908f0306e43c0497b803232224afc1ed153e252e0f381e3129d107620e89508d9b18a436686148e7b11a4149470f9a6a1c3c39e43618e1e34d477f84c106c125162c68ede8e7b0afc2eb873c9283036c63349279c5605d2001c00300dd0df61be89028577074c15d49098bce075407f8810920b278c4b58327134123fe244807900ee02cc00b813691f7078c49b41db800a076a450cef50b7520b62f5882c909f22a411388c48ee3) (ReplayFast.packedGroup 6 0x974683825b1675014e3d082cb1ac5013600681391bce012c62280010272071c0d18c23034a003458e813d1802064469c4041801a04e46f3800d0096311409c8aa3163a01040298c01050e34e42cf804d082e341a026cd39009a0a1c6ed8dde80a7014c58e4041801a012c6228aa300823004029c13d009311c46114041850e34e420c841b1a0d00360248041184600346478b1d027a300423287b2809300346478139000203ca020cbb5009631140d18139008236e46008fb5006901065da8041180216d40258c451902385401a4041801a323c02a804b028e3112006c139000200341e483d900f22c72006cbb5080e0e040258c450082003402983550091014e0258c4506aa32340358b1d00b6101c06984510e0a1c3402981bf06b6034c03e8aa30636024464d82810072137c64b40918a0e384a029c04b188a04e41ad8aa306aa323458e805b00fa3714802818b187219e40bd82811802326c0ab8e1280933234043808901162c4c61c8c83083e0bf43fd400d801a01065da80910092316464c852100a601041f28c9080a704e40294041880e01041b5838d014e1b92048c139012102b6342814480d710c42178c9b0eea325a025c1390002012c58e806b184604ec6858c00812300046ac406b993204e40258b1d192a11c412f846d1922323c64b83cd0b52158a02fcde71769014e0008078809706dc035842108e201ac0db81411802108407a8139009630e4088804d02f22ed2025c06b036e0cd421b804b192e064c0a08c01084203d406a805b0272000404381a91f6a136c0298bb500fa06e40ba8e8d067e320c05684d704f61c7464d870b088232541e98c9307fa113a029c08702360cfc70e8282809701ac0db842100962ed402982b102f2386c61c405d8dda37e2029c04b176a01ac0db842102723ed4199404b80d606dc0a08c01009a108407a81390221011e0bf8c44806b05ec61c4001806a30e40238bb502f205ec6228c0101ce03ac00080531675000600080351872011c5da817b180203e402587e70231011e0258001006a1f9c61c80e3188a05dc60080f90fa900d664a804b192e10bc00080b301fe0c340ba8c8d06220ac40cf8c83006a2ed407080e501c62c746428c450ef613ec3518ac70272091a01ac001061a323407f80b302ea0c4413c8c830096325c0cf8c95085e033401a8c8501d603a46228b1d09f6016c02e8ad70122324201ac00101fe02cc0ba831119060c3464682790096325c0cf8c95019a0a5c11e8035163a039c62284fb00be05fc0dd8c010272011c6f54035992a012c64b842f000217942f180cd154601ac02d803510da052459d8c93080e2424647405f8096325c64a83af05c9012e64a805f191e037c0258b1d1fea19846ab8563015d037e06f804b815e017c64780e100962ed206fc46d00be323c64a8469192202dc05980b508420dfc5da84070439017e64a805f085a02be2348c9080bf000464a805f08d211b46488c2301be03dc58e8baf0d0202ba07bc0df192200041d780cd016a03a40738c85188a063c005826f19060774185823681bf04e412f813900022c7409e8c0101f2351a057c265061a30e202fcc8d015e02dc05a80df188a1384642827300be2ed40738b1d00b601f400083af019a11a42368c911846066c0058679027a1bcc59d8c010fea074c07c88111925037e0db80df163a03a41b240df807e325202fcc9501c2038c58e8c45007f11a406f8c90800f10ac64940018002017c64880f7176a001c01f804b191d03ee0b1844e8097325420383af009630e425584231925012e0738179188900fe00380e7188a03dc5da8c950002012c1f3803f07f20ff4649837709560ea461c846502ee300201fc00701d2321407b8bb5192a017c648842d075e033407d8c590f4e00fa07dc00700020ebc0578aa307ce012c235846d1f320de417586e90bce14bc6fa83ab0936040423f81730399001e02f8c91000202dc05a80af163a03ec62284e1000d087664a80cd06a6058e38486ed0ac503ee58e80df192903de64a800100be32440708b1d01c6311406fc46d05da308a053cd570ac5017e2348001992a325c00084fb188a039c075800d963a001e3b98c848003325464b83af000232440038bb5014e311407380eb163a321401a800d192608bc14c805e801b039c58e80eb190a003464a842f075e033406f844f0e0e2cec3368753047208f419b40df992a02dc1fc84071966323a053c07d00c232541d782b3001a325421783af014e2c740748c8504e609bc6468c8307a21c2438386ed0cda037c3fa8c9281bf325406f803f18b20744656830f0665037e1fc8407157e0ddc64740a78326325421780910e36135a048c06b036e0ebc64a86ed0cca1cac09c84210282300407a85631a8e323a006cc9b012232140758c4500c20ebc64a80a70ede1c2438280df0e2e169400640df875e1bb443e40a7988a01f464a83af0565024603e8061192a10bc1d780cd01662a8c14b827501be0acc38487070e0a3114332866d0dc600e455d80e7167606746468c39163a08bc61180350e56324c07d80910272101c09b8c8f05c2075440840078002324464b8007192e324c1b780e3188a064c0728c8500c2325421783af019a029c64181631285029e07280e1016a2cec1298e3c800f325421783af019a11540718c4500c2)) (q (ReplayFast.packedGroup 6 0x199c01d400788d2002a000cc9500160124006800f163a32641ee8009180200dc06c806f0cc219ec332801500160dd40038c4500021414132819d1872325c2218f9f00821c52007c00b000e00cc622400b801632440038c450006324c0048c01001a3254007814d163a0f4c01b80d90079003e64a8c910006324c55184f9001e00445da80d307fa0e6467540118f42014c20c878a801f32540018c93192210cc58e83d3000e31140018c9300123004006803701b2012c0378c8f0cd21c3422783f907fa19c45da400b8016000c6498c91001e19f437b876a801f000c6498c911846002c01f87f507920dbc219800f001230040788061000e3114041800d0002048c12c8265202e0b1464b8c39191a373462c804300720fbc37c80110396320c2b284f11afd00e60008087064a000c5518038807f002460080f10006324c1b78433001a000455186eb0dde1bdc34083ef024609641329017058a325c61c8c8d010e0c9401ccb951afe0c3c323881a801f308c648800319260024600800d163a00dc1e987f50dde1bcc340866901421412005cc9507f2000c6498007188a0ff41fd8bb50ce2323a003c00100ba2ed40078c8f000e0fe471340078072308c0058471000e01745da8c91007e0f4c0aa8ef6807f000c649836f0dda2c2464a400b8016325427d80dd0006324c3848cf280730024600800b192a13ec06e8003192610d422987fd0e11003e003805d176a002c64a84fb0006324c006804b10a5001e0058c9509f6000c649800d000e32440078c8f00960f9458e400f800e324402e803f1769001e1e4805d176a002c64a84fb01ba000c649800106de003c6478b090dda001a007c00319260dbc0058c9509f6037421a83fb089e1c243768b08800f1c240038e268017325c234800f001601741e980451769002e64b84691922000c649800900163002007c4691922000c649800918020f24005c46d0fea0134611400380063114005805d1769002e0238c95000631140058c9709f610bc06e83f900723772005c0af000631140238c9507f2003c647800b187201fc0c6805f00b60144045800104da032c0d98c8d04f209cc642824f12fa08c202fc3cb085a01847be400b80b6014464a800f191e0f2c2168003188a0374045800d000206b4065826d08da308c0c7800a80b7011c64a800f191e0f2c2168003188a03741fc8c9709f603ea028c3f3008d01366808672808f32540078c8f001a1e8458e8ff500721982001c003192901060628c95163a036402d8001008232340cd8fd700d6149c56b8c8280830a5425c85c08007003c647800d007219847fa8b1d02c2000a01cc00f191e355c33d856300723242001c05f001e323c0048c01000605840208c91192a034c2038563085a0f2c0bd86ed18721c2409381968083000c019c0010099000e046800f191e003458e80cf000611a464b80350d02199c6d28c9880072c740078c8f001230040068c911766000c3308d570cf637e405484370a0a0c12007c033001e2ed201ecdb500dd00e62348c97006b0024600800d08e20142019c001203d003e045800d000201f401a83c907c20f9c6488b1d1056325464c80d90e5610b43308d57076a0ee4007853d014e1104611846d192e017462280330ced00d60048c01001a00d4020846908e2325c611819d0a0a1a04333872b008e2c7201acc95006a2c74048848104bd00d60048c0100ba311401a8c9100c6034c0068009180200f4037842d0cc2355c1da800f014e308c0d4846d192e018403e808b0002032422080cb006700cc136803919190326648842d001a0024600803d01a601bc3308d57077214f464c40a7801a2ebc340826504b230e42558c96812320ec5da80091802011e678804680c7002460083d30cd633c40238bb4808311a464b80631dfa0f2421e8001082a32545da80d3085e024461184a90081024603e80091802003400080f1033a354c1368715008d018e2348377087a3a4a02ec00905fd01463ff8c22809b0f940b0807880973fd46d68770807f0f8c64c803f1f0d002600484870099001e1fc8415000e113a020c47107a500ee58e800d0081002601d848b001101063958bb50d2600fe6a8877e8013002408a403b80760024668403b8082323c00484a319de056c6228b1d00760024251815b163a01041c8403b80760354006806f0cd21c3464a803f0ede325a020c04100121f92020c0f51846002441f80411922012c2518cef02b6311458e82ed1929012e0008aa3091a18047f88f8b0a5e1dfa020c05500122a8c6d1837507520fe40208c390fca00ac07780f901ea308c744819506ea003444783c71ba2324c064842904ca19f434586f702de0fc417d82371729010600480551839002623e8c95001211fc24080408013120464a8465191e002422b800d000223347f88b1d00763fd433086630cf61b9c031838b071e3244007851f00b211a446b8471192e13546bc8c22801300041e583d91922002458e404188ca323c081800d0806101c2028bb51dee2c741ec8a4b11a9003664a8139001a01046f38b1c808301040258c45027200047668041001a012c6228139034a068c611813d1bb23844600404d88f60452020c04d09f20104648842d001a012c6228aa300a62c741e980d901220b2477683f900a2113c647805d0e110246551800d00a6) (ReplayFast.packedGroup 6 0x24a45e340458116247404887ed12e22d0c04a80231a46195402289a7011600ec22c40918a2a02444ff4095812a13044f34095812a028424889fe8143145402289a701161eec22c8023144e2f1a04ac08b123a01144d387bb08b2276c01189f1097618a436484f30a2a008c3f68bc713fd022e045828b13cd022e0458971008a269c04a89ff0216166452c84b70556008c67d803b0605025628a8091808a269c06d8d8b0eae34d44fe808b12e240ac61a89db0f761e8a045c7ed13fa27fc02289a70a2a17c400286130eae40ac01d89da808b02541568515008a360435f86cb01161fb44b885f9064e0b340fb809105ee09c40f688cf0ec60a8c08281f0812302540228d810d7e14543f689710d960c9c402864b13f5022e04a80451b021afc368808b05e611fc3d18bf705ea0452045c51512e23ecc1128725123a022c4fe4045812214543f68971064e0784151868d0e4a011411281d71be62cec36a82f71a4630dc467409585f614544ff81cd000a370c3d181050902233a048c1e31239022e160851480df02ac453800c80d70bcc0e4406388fe0032019cef71fbe109a007c00f006601ac4e2806f137e018c7b7800c80c700cc03589c500de26fc5b18513001e318403184570786073c44a406f80c6258c2b9815080d71224007403380c6003c4e084890065018e007806309122712031c06b001a0014031806f137e317404a890d0eae08644e3861f06c101be031800500d602ac0078c611fde0242031c005138217cc30987570e5e01ac006800f00de078403182d703ce26fa031c9af003e018a037c0050c261d5c69a806b18a60032035c00f092a2714035806f137e022c04ac00518ba24347658d8b138208644e3406f801e12544e280051ede0ba44e081e10be62052035c00f092e21d2007c00f012a2712007c06b001e02844e0806f1e2902864d2856f091a028445e800f0b2a01ac4d2806d0a3601bc58b40a18152078405380a08153165400740a7801e26945b6856f13810286035800d021602544e2800f134a0284053848d117a146c0368adc814f003c2ce81e3121902860358115012a12344e2409580d602ac784800c80d7003c23f89c500d607840f1801f059e2432035c47f138a26942bb806b138217cc30987571a6a0b0c081800f08fe27144d2857700d627042f986130eae270c64e902b135d01ae23f89c5134a15dc30c87571a6a11fc4e2800f0a2601440f0806b0c1a0af415487928123271c4d78797138501ae23f89c5134a15dc00789630bea184c3ab8d3501222704289806b00a1024623f803281171d5c0f38560801f022c4e289a5137e10ec2b881e70122243400789c70be22f944e1409190f60d2c4e387571ffa184c2f989c0811726fc3f6808a80c30e142c7857503ce14b43c14033938a15b44b1803314562432019c9c512c607f42fa856d1d5a391c191880100660182045c43b138a12244d2857512c63da44e1406f815600340f08489091a269445e82710212313c1c08b63117a01b44e0856f117a0034084811515b901ae0f08f4a80c708044df4061938a10ec4df89c71b161d5c69a8963189a3d2c3dc810303c22064006405f987e06647f081c50aa50146068801e809b0144026405d93122d0c49c405b86362daa029c5111289014613f8876809b1314226404b805610fa01dc4c9002700ec00985971c4a07b2024c5eb1d1100fe0e88f3c807b079c0f189508077165c264803d00760614255803f1da9011e4a58a988017079c0054043929631c201fc62f0bbe0c6201ec03b007e00f2020c4c1114d00fe2558184807b165c009803b1e7a077c0ee8185007a165c2dd86490c860c5431785e6807b004c01d859707ea061479e81df0d5a0fcc2e18d9f112a077c0ee8019099213bc29380e50f5a14a47bd403b8b2e312400984c90b2e36cc11440138b2e132418f885b007605c4151803d04d6098c04a80130b7d00f601d859709920c7c31b83b110b600f41298c48807b0a8c2ef831f04d2165c1338ad1012a0c942df403b90b60c7c2cb84c909560fcc01e8637063e177c1518c8b1df20c642698095007500f642d83f507e612ac045831f0b2e00ac00b82b90ab6322c18c84d3053a025413584c907622b8a01dc31f0b2e099c1358f7b045a204201cc4d11d2100de2f58838806b37545b6829300ae37ba019c82503220be40e082dc801b00341058934801f0a8c2cc832106721d9c7598609068e20940d380c30a450036055800f147216440f2800d147e076c21d400d801e28e42c8800d1482187c05587ed02422612007c00f091200d4007823913ca15bc0198a3a806b003c11c8033001e1fb44c28b430d8a1aac0f185951f62401c24482230002279403682f711c100ce3f685950bd6144c78a82930c3a11ba007c00d148202ac51f800f000a31a42c68a3c801f28fc4c286af147e261451d85af1105003651e800d147e036c0f1800f055a360435e86bf14721b447f78fb914760c8c008c51113de2512007c00d136e003c1468984801f0b1406b400d947a1fb44c282ab16861afc368800d1f720c8c2768c28801b17f472689b68017078c452400993aa312a003c10b15d9000e42282c2800300041e4800f163a002c0018c93001a0f8464a8c8f01b23fd4334870d0f8d00060078b1d0002323c1a78007192e003c00580350d02)))) (q (q (q (ReplayFast.packedGroup 6 0x2a603f807d0d3a1dda03dc04d10fd01ae03e8081081a1ac4347406380d6018c0a8806300f60c7425e82a514b23fdc26480a9091a1e62054c4bd00fe01f408587770d321c4422f8489091a03943ca40638fda01fc03e806308ae02ac05481b9020e060434c8d230e223062054c07f00fa28c43f4406380c61fb423f807d03ea1f8a03dc07f00fa01ec0078b5d0db21a743bb806280f701f403d87ed0fb207d4246878c80f701ec25e807f0102304203dc20b0fda01f403d858d0fe207d424687a880f71fb403e87b103ea12343c2406b90de12f403588990c3e01fc03e80a90fa602ec314876d0d421a7c35d870110ba061c03d83bc81771f4c2c68890815301ac44c861f01520a2c42e40a980fe01f43bb86a10d2a1b445ae880f007621042c5889080d701fc03e80f700d6393c4078b5d0dae1b6435b86ff0d3a12f43bb8187054a21740818b0b00f617b42638d070fa501ee1c0808300fa0204347887f01520e84420406b8bfa01fc041806b097a0a9403d848d017611fc08a81570fda332c52c8099094e12945ef4157851a1f6205dc06b00f6123403f8b5d0db21a7404a87ed0f1101ee25e82a500fa07d403d848d0f1a09445ae407b8bfa01fc041831d076e332c52c8ff705ee129c25281150f32042c5ef406b817601fc03584c7093238e452c87850f6a396c04a406b897a01fc03e807b030e01ac34c407b8bfa01ec082810b0f321efc17b83210af901ae3888d2300f630d415f85d708b61f8c03587be81ef01ec03f807d10de03dc3e2806b0f861fa441984c314620546246879e81ef01f404081e302a2126407b879f0b0e04145cf415180fe01f4055800d02161ddc68a869881ef01fc04084c714b2328400740bb81ee0a92051c3310ba63c3202acd850191009602a8024813b0c8404e84610aad0276585832108c6155a012c111013a0094442409d805a126c00b8133056a00b430785eb045602ec2da80490145009617882b50056009401680170916126c2f580490139053e27681f90e9505361028e970a8105262c685b8828f0d24013cc3b1ffa0ce40138595068e081475e85330bca27d20a2c62919f61b2415682c303c6244a093c61f0241048e80e81b90015046e10888968233111c7a7410183ce078c49540ff99aa2b6c1488a84813304144584097812e378404c40fb8372288a07cc4bf03ce163c1c4816c81eb0c8481640f387ee1f02075c2b111d63afa071cd85001d035e6c0800e81a30aac6a08c348193230c06488bf01e6003c07584bd0b95032606880c901e6035a068c0c90a8e22ec2cd8b6d03c2144c068902e819303ac06688c101ea22e42cb80e3117e1fb445590070192211408a81fd1805038e07c8597019a132465180e3118e187c066848908fe0c8406e88bb113a164420740f981e6033407bc47f015503d6066847f117603cc00780e3118e122406e861f05ce162c46140f3890a0332071c0e300be003a071c0e31172230c2c58539097a03343f688ab0242082c44e40e3819a165c5dd88c11186144425e80eb0b9622fc42a82d90b42038a077ce2f07ed03ae06680ef092a0374075856f118103ae07588bf01de03342a3849101af003c7f78f15118e078406b88c281df033407588bf11760cb42b788c116c63c541c0883c81d703342ba832c819b03ac45f80cd118e23144618003009a003a075c0cd118e231406d8d8b0eae187c1b088bb01d6231406688c70be2187c566847b001d033646280cd117e079c06d841101d7162446140e7800a1862066c8c5051a039c02688ab055617d4066899d1175033636080cc81cf0a3445588c50cfe007a072c38301b9038e3f688ab11820374105856f20062272070c50d0f06079c2b48c5481af035c3ce80e1097a1552070c0030c42231444e88b9065a11fc39088ba81af000c31080d7118a22e42c58ac108fe22ea06bc0030c42035c6c0858b198d035e46f8d810d7e33643f687cb115e168406b400381b6038c2c580e7000600a407288b88007039c071858901c21b7c69a80db01d6000c45f8dc305163b6a001c0e30b12036c0708d350dbe039c07584f901b61844190852501de0784763800281df0c8429282d7094503ae452889d1b02370c0f0810310322032073c03b01c6162c2c480e11a6a036c01488db03c2362c4ce9021057a1d5446c88af0552336475888dd0c7a134452f40e583c23b1a071c0db0c4217c456640e18be23ae206fc10b03ce0b0c0da814f0d8d037646980df008a162406e80230fda22b423f85bd1195037e06e802301be082c44f858d0fda048445640df809a12f446640dd91aa036c01180dd11ae01647f7804d11a223342f9899d159a232c2c6858b113e0b3c46440dd81b6362c2f8875701ba233402680450b12143c0f3894081bb40ac46480db0046267456686df1196162444f804501b30c8429240d7864e394a068c381058d033e0f08103103103361d0847d0a9103263f58821193a082c7158da8818b00ec1ef40c382aa23fa057c4bf07a902a62c9881e814f17b429f40a1899212c204ac105097a127a048c04d008901466c0858103c2142c028408b808a022c04888ad009a25bc01184bd020a06e416186c70d921a743938629093e06240b487810a02102c2688e9112d502460f1820b11f1022e0228979009a1f7c246897703fe26744b685f70046) (ReplayFast.packedGroup 6 0x133c1cf8c0f0c7a01442688a5f120d058e0228921133a27ac0a4c1e3162a3272067c069008a036c04585f50c261d5c69a8b43144a3d2c61a80cf12310496505858d124902fe03480230876039c3ac81250caa082c05f4125a04e01a206fc4bd1235022e010808a80d3082c491802300d201344fb80df12ee0aac092803b13c2164c04781f500fe1c6424089ec824b037c4bb8069009a27dc25e820b1246008c09289e10b261b0c1558c63124504964d680df12ee0aac034804d13ee12f41058923024a28345d18a08824b13240348fef0601037e034804d13ee12f4105892303c6037c4d685550b1a282206fc20b1246008c01d886707462782034c20b124601140f48591004601a44f684c71ee61cc406f84bd09861d044d689f713c210e42d089e91411037e06f820b124601140f485910076219c4f08a09044a023c2a7824913da1cc435a40df8416248c02281e9004625dc0e6803b13c2130c7a586c910c50036006851f024a01640558575070e037a092c48b0042122431a8a63001a02ac03f851f014e03cc1618a330d8e1a7424f8169035500360108a51024a364c244800d024a239428f8059004229443f6898b0f063d8407d412580421234528410f84fa21e206bc625029102860558bc4808707b40214083a03a035a024cc3712c900de3268657067500862768e4f00920284759843b006e017c04181690fce02ac06d802903c240844c8898711660082041c6071c9e01240508eb3087600dc02f864f0646036c0148a1b0106078481088b31321028626482cb024a176c05084af0c9e0cec61582a0810706f431486db01b60eec3c38964809300dc024845c80cb036c3f984250f2101262cb8eb31c9e058a01bc0370bd60a34727848b1b7627cc19e8065009213241808513106901963038e9b029e180c27a8e508093181c2f5820d157d00de02480370bd6017c30884a3051a393c2768083106a18c4032408385b2082c4f9833d1b76393c77189271d35019630385eb0a62179c15d83088093007c01b805f0c2201241cd84a280933e2400f4037898e00dc0134035898e3514715808313ae0c1a00dc7ed00361654105873d004e13ac271401b891a12243f587ed041616541e2801b0c3600d4024829300c901262ca8049114100d62ca820b00361fb408788a108fe00d2087c5950fda186c23c8fb5021d006e00d8d451faa0e547e9416f9a6a3fb2087c10f1aee12d20b6c0e712a5036605580d8829300140a440d983d203620b3cdcd095214d20b1c2450c720b720b0c03b0051056e020893a82af166c7e341519426052a0a4c6cd0b8a17446ba40938bd6024a094c1290287041406e400f801e37ea083c00f1aa503e60f3800501f21d5c07340f98e5e34d45d28d81069615844d5892102120c7c27b89ea81ef32f43b28cc081e70e240f3858f01f217542eb852b1ba602ba072c31d0c3a0c4a06cc59106850326105802781920b8c01382448193165479d86530ca22c4c16e40c582121c3a05dc86b000a2632053c1e714d9020e6a28e2b01e5020615381ee80ff082c03f88e90102237c25d88f30c4222a408e8d23010608944278867168622d2041c08111be23cc31081e302a50206041807f11e6020447a87bb014e23b42a386f1016214442d180d91152213c0a440a791e6162404187bb019201fc31086f10ea218a435b86c90db6059c14588a88103020c26785ed059622a447985970f76032405388ed0fee2bdc5d28bbb016211f404040a78f763fbc4b3408391e6020c454858d10d601fc05586210c521b247af4083810621ac03f80ab11e61884190859f014e078416186c90c52162447685eb1a59029e435807f015623cc31080a711da162431486c903ce0b0a053c143010723cc46f858b10d601fc0558621062e23cc46f858b10d601fc05588e715da237c473838107122ac447640818ace037203fc04d11da079c02688ed00fe237c479854f11ce068426e8a5e80ff1334040807f014e033418e882d11da02ec2bf8749022a020a05dc8f3014e033418e882d11da143c2c4807f0fee0b0c3628743077d029e03f80a7115211ec47384c111e6163470f40a780fe133404083210b3e0b3c08a824b006e23b4041c1e71511020605480c50102167c43580a70bda020c06640a7855a0204062810311e6013447681e110d62fa427e408183c202ec39b86c9010202ec39b86c9018a02a40f0886b014e09544338f4b116903160f080c51ec602ea062c0a9064223cc02688ed0b120784310874911ce130449740bb809a23b447981e111be1ebc23d88e6815301340f640839daa132c43540819b02032203fc47b10d501f62b48cb080c7040c497400f801e27e4031400f8eae003c36986b300fa020403f828b0152020c3e487bb1cda078c12440a98e7e1acc03e8081081a1a3c3e7407f8e7e1a5c054840d00fe01f43bb8856815301fc03e87771099020e5ae8802801f003c10580630b2a01ec0548083007e007a041c5eb0b2a3b54031807b0152036c041807d1792165420c8c1b0e0502a603180db01060204655407b941e0312035c32f10ce0c741268e3d06be0bc4051400f8eae082c3698b5d0f6a013400786df1015018e031848500c601ec05d889100c610343a2806b0fa602a4053885c8177224431982a50982130c42e88410e9214943e9806b10fd)) (q (ReplayFast.packedGroup 6 0x42f3402983ce23ea00cc015041600a42ca80351e2a2d8c00c8e2b00ae187400084c909d100d600a820b0052013406d80211332184c037899d0eae34d402e803513161b7c47e40358eba1cec3ab8d3501b600840fe880706e62d0c26c889a805300541058595078a1df400a85951faa18441058027001e208c06d88a1005200d46e6852f0e4603da01ac0150b2a082c411803f0b5a14c42e1804501ca00d2022c00108c21962014c2a71f59005600a80290876008402487571a6a3b6c35c8044805310ec01080490eae34d40148d850b660dcc4b2832b03c20582014c01500a200a4010843b00921d5c01d80468093360c40b4047887600540108d35009e011c3aa8d82808f184402385090c82013a023c049019900a6263802903e6104a00ac481002a014402380db00ca008421d803b081217d430987571a6a39dc08786e11da2168421c80a0802b10ec4c380150d7101463de802903c2008421d80511d522652028c02903c210ec6c187571a6a1a9c7a5828b130d013e4ca806711dd011e21d80210dba036c01481e1204226441a288b30d99011661a8986807b0e5c1d285c88067082c03d8d1a805f0e243f780ae8047165416b8c610736013c15b401996c63c541058d42800300042a640158216261a000c0190bb6005400085dd08e2157a00ac019002a00042ed85df05d60d448064019802a07dc14b85eb0bd217b400c835d05e20b540118a97152600bc03f80e70eba1aac11081e7133a238a017c62d0c5e18ac09f813b150637f40d84023802a006416a82f106ba17ac2f4800500fe0a8c0f6894b152a2a4409f813b14fe37f45444019802a2aac00282a30bd617a40f68046802b17ac15181ed0bd200545558a9901b6252a00ac2a3054e2edc14f85dd00023f64065802f03160b742f581ed0c5a18bc2f485ed0c560d441ae82f90272121c24580ab001e005406d8a9f15262a5c5568da7007a40740ae857b06520b7c0d88a8301e2035408340158bd60a8c0f685e91296005454e800f07ba15ec53f40158bd617a44af40018bd60a8c0008089010a00547578023153e2aa45438021047e1bd43e887d70f9a168c55c40018066000418d854300322b62000c5ed000203a403882a30c5a17ac2f481ed02aa097c6f38f7b08ba252c54f80bb151100ce00080e905ba031c3158d9e805f18bc2f4812d026a0be40d74019888a2b4a000c5e9005e17ac15181ed0bda000403f894b14fe2a641ae8a9502823c5a000c2a3003200bc00085eb03da001454f82a3003200bc00080051506001400c820f154900062f485eb03da0be45408a99041e0002017c019054617ac2f481ed091602941474023854617ac2f480151d5e35ec54f40198546008c74e82850bd617b41048205003200ac01780330916045c0228a7f1502002c16a835d14f615ac53e404589160a8c02880050089014615185eb0bd2252c03f8a991512050409e835d05aa2a3a022c5eb15562a7c16a835d0bb2002a019c5eb0bd217b4315800f014a0eb45598a8311420f3c55b402386e203a400c807509163442007c051090a0244028848d00a201140348051001e296423f817d0156147c0118079099225ac1818f2a801f014423f81e70a3e037403485e902fa045416186bf0d8e3364365869d0e4e01e400784c90ff21f0c651803303da2b3c5fb8bcf1c020d6409f885e801f01644f1896b13b224144d085f903ea0254409863f0f0207ec069816b001d01e60f382c30d9202ac011886280b3014400d8058808b006c02240698c660144318902d0b2e01a449080690122161c028802312ea12142bc812080d3024431986310b0e0144034801b1ee203d402281e7008a143c01182ad16ce1edc35a86d50e8201e447c896b044e1a3c200811c80f301142878079044e047c347858507fe0d9a03cc2ad00a2245c10a847480d301e4319863100a202fc0458597205a247c04889731686348c4ee891f004601a408e408b8c6618c40288569011502fe0288079100a18c400d80f5008a07b40f380bf0186121402840c380a2006c02286310c663dc440282f701ba11fc1d3817d022a2fe45f081b9129102fe1ae8051003618c407a81ed05ee3d040ac804503ce024405f897b022a080c24885d2817f0d7405f8ec517e902fe02882f7028501e604880510c62006c07a8045017e07b40f380790bfe201417b80dd01863d0458b80cf17fa04f461081291bc9033e2d3805081870bdc31880f5003607b431985e91882033c1b180df1d82030c5fe813b1841037e7778158819f18cc31880de80f3014400d80450c6203d40f381ed18e20bdc02880910c6618c407a801b03da01140f38c71174a1cb439c80bf00b217a406e80cf00f2037e1a8857b1c2631cc4ef8c7f08da044a03cc63306c60a440ac8fc300f1033e7a0835d162e31bc0ac821301fe13644d440bf80a2006c022805912f2146449240918fda0142045cc7b008901a602885ef0922222a028c06900a2022c04880230876039c3ab87290b1203e406e8361092627aa045c0690116409c022408b809a014610580bf008a014405580690116039c3ab8d351116052406f408b817e0114028806901b6022c2fa86130eae34d4055888b15f23272028c069041602fc0228023019e039c0a387570eaa34d43948cd903b204942f881630b1a267448c85470742) (ReplayFast.packedGroup 6 0x17ec04584ed1a5e0342004c65b012600242cb81e30b1a004400f805302be168441440118cb6024c07080270005002632d8093014e00b402a820b00962d0c36286bf0e661b2c579864b00060c8c0088008814f032405380b184160242053c0030b1e196c04987a500061e0c05340af9ed2029e6c0801e8143112c0074007809a000e00180068087000c021409f800616da04ec00312fd01fe001807e8137000c0a2409580060df2049c00301610246001894a811f000c2d8408b80061732042c00310c1020e001871e8103000c04d407d8006228a03dc00304ed01e60018a1c80e3000c435406b80063312032c0031e9101860018c9e80bf000c510405b8006210a02cc00310e1015600189828097000c4984041800624f201fc003128d00e6001895c806f000c53340338006267a017c00314a900b600189b48043000c489401f800625a200cc0031379004e0018902801b082c0018959001a27440048007114607a4009847b000600344e889590012228c00381e9002613146c086c70e261b14399889314a218d40178a3305a2157402d4013800627342aa40098006004c64f801914a200344e882ad00123d2438c40138006006431a800d13a2002453b8013133601c42fc84c900f5004e001800d0032294431a80090b3626c400989d114ee0bc4307812f1d6e008c264800f00f60594191838101023f445b1816701263f7441340198902004e001800d13a2000c03f8013055a041415f86c70d3a013453189cd0372387c0c48c9f011a131c0ab401380060ab408282bf0d8e1c9c34e89b1009a298c04a8e1f1a5605a401c8c9e801b000c0068a63009a000c0038959001a298c18e805d1466023c009800f091e000c528863501e5004e0018061070a15d44cd8f4d0d2100360018959001a219c112800300123d240f18153007628ca006c003001a29444cd82ab00123d2401d8c9f0e310036001899b000613e44e6800912b23d2409087bb193d002606480030012017c53140098006029c003889309f200340048e4f13a2360436286bf0e661b4403e80b11ffa181476986cf0b56266c1918bed02d2131c24e84b3006e00047a340098006228c167881c800b0ac401a400380260024001800510ce0064019801e8033284c1058d9c800b0024001809d0012004c073875f0d121d5c69a80050006006400f82d710320434007810300aa03ec071401980121e6c00980031c5635140a84013801211f400c40098006002428980130b2a006478d82330c15002600480210026000c10580588013008400489d30026001405580db041600b401f88470156274c4cc80db008226cc5e2404181b6185451a85930cba260201fc9d301b600fc4ad89010cba244201fc16d0eba1cec055803f02562814499403f922a20dc47b402d81b600b44968957055e20c2016c9d30156036c5e282af01d90026105831d0026000c01080db0b2a016400f809f007e012c072885110ee0d441aa8008802b00ac00b802d0fb9004e00180e70eae34d400280ab004201047cd81e301ae082c07387570156005401d80128083000c10580e70eae34d400280ab0042036c00a802302b6188401d80131b02078478a8fed01ce1d5466c875d0e76184449f89390be2144431e85a30a8a13441d98e6a8027004c39440158416039c3ab8d35003e07840358d8113a61aa4394401381b60104485858d1375001602680038006022c009820b004211f404280148007082c06d808b18d2004c7368d8b0eae34d42f88005010600ec03280791fce1204001408b8026008400284bd0116020c23d8a1a8107036c6c587571a6a004c105847b0105022e23d8a5c810b039c3ac80050dba107432a40838076020a009c0db00420214105804101b600145248d8b002631a2042c20b000a0e4c2c68ae4802700140e184b70eae34d449b8f9b002626e203cc0051f362532032c9c90b1a243a02cc02300310016105843b01ce1d5c002834b089210ec07387571a6a147c22e81e71b02158448887bb113501461c1800e800f0164523810b09820144003807880b311ec02c405180b2121c0284059800e272c1568a5b00b201fc03289a30372041470f82bf01161b1c1458a290d3a1c4c3938a470312316c203878080cb016403f80071396268c0828e1f011622da02cc48b001e016400389cb055a29c430f8481148e1c640b289610992228c1908044800f016401d800680b3220416e80b30df6181c2768e4f051a3b4c0328e9b00023a4a003c0071346296c538861f00b201fc40e81051e56287c4c98a53093d016600389a314e2187c0488a47021602141698058810b001c04288b6812304e452140599e56264a003c47b00b200ec2418a470982026c00340458b2e0112028c47b11da04142c38a47098a01644e58d850d7e1b1c368869d167e05a4720877700a209044a74059898a016401d88b681170ab408282bf0d8e1c9c34e862714b606e404a81691d221344280408594e2187c5148a5b0976207431486c900b2081c4c987b9098e291a03dc82f1b0a05a435f865f095d01e670f89ca80eb167c266805080e3266c4e8832714ed0006000820c80df000423b406980023cb2033c00104690196000851c80bb000410d40598002299202bc0011c0101460008d06809f000476a404980023a62023c00103a901160008636806b))) (q (q (ReplayFast.packedGroup 5 0x4600080330c3e004c08e8d230021003e307886700da0124007401180220b0a00ac10b005d001623f847d002a00140298002800b120423f800505f2005423f820b008500562ca847d000a3f5400a848115622d8c623802d0bc2145c05e80b7018e22842e182db08f204dc00b8d98802b11f423f801508f60014240801f004a01fc43b8fdf05f237145704025890211cc00f8005026e03f42ac8f1508c20e942ca8d9b0b86404402b8a02803f118424083a50b2a3f5400a847d08fe001405c801f08e604c43d580311dce074c01a401f816601cc03f887705f21da45704015802a12041058734802b1194558401183c6004a002c00500361204002820b00fe007c012839d07423f7c23d80150002021c044824300b2016c37a8f430126028402f8010802b00142ca83970c1e00f40a58eb1005604cc00a846107d201a41774025800a165426380050416183c00f80250a6e144c04985170bca11ec006807f08fa119c03b81110002013c1d88133002a019c1ab8359069a017c177814d19b602d404b823b011e00e42d18b06804b011c0f5401f800a284c1d28ab0802300345b88b390b4601aa007c2d310ce03ac0518230800b131c23f800f000a000403d80070416000c7b980070206008403e8e1e800b11ec23e80010416001c002850b0006003c00f803f0072120430f807f004a00440258e61185a019405088648097161c02740118416000c00887bb009501960c1808d1ef5007e0008007000616440f4873100c9003e23f848108ce000c03f8381001e164400f80050a1607a429587370d92041479c401f800e000403d801e801f11fc10580010072187c23d8467070211f4240807f000e027c047807100fa020c32a800f0d0d01c610580010072187c003847b007e1204047807d15950066085801880df3cfc2e78c3c80db0034262804f0c42001c2c38061009a0244497406580ca1952030c48708f6121403840058c1e0012007c3dd001d017e036800e80a715d4007403787ae003a011c001004500b60008d9e804f082c030401f9ee6000a003c00708f6007a003c01f000e003403c801f0a1e130401d801900ea10e401385a11289009e03a8040803f009c02f80ab001a3274081801f0c4e00ec2a380850512024c1f58cff1cc61d02013c05f0076000c055808508fa003c2ba88490019007e00084bd006d00461c2800e800313b47278eb300010026567821717e5000600484890012007c00085fd0cb636ec008814e800317f400080ee803f03042448008802301bc77a40098416196c049800d0a22002423e8027014a000c048807d18aa02ba004c6070cb6024c004801303fa) (ReplayFast.packedGroup 4 0xbdc002811515422ff40308edb01b22032004c001001a07b417b8005022a0bcc009801704be00740048bfd01323b6c08c880c8013000400a800d05ee001408a82f3000e002410f8d9117e9005e000800d05ee001408a8bf9000e31d200ac001001a0bdc0028115159e001c58b4013800200341798da70682003a008c0130019003e0028028801b1fac000400982360022003c00100a6006c76d4003821203140564001800a082c00380110002082c0068007001e02ac001809a8023082c045800f03c60052007c483001e0044009c597099a017402b8dec80230134105800f03da02440308081074e09845fc400f802600440f080010006003c10580068027004410580a90155004600880ab04160004001801303c600e430f808b000e026a009c0110416001c0098bf7002b02ac00185550031004e54d80ab0006018a008c04d016201845fb84870229003e03d86290d92003a006c00700f5000e0138011000616240064011841601343138023000e0044264800d0b1a0104010808b02de1de400984a10125004e2d1853b000e18f474584d1012a0f0425640118002004c01c400f9b02006416140078076009c00280070002003c18e8011002e16f430f8039002a078c03740178082049c01740138b1a0032008c007013a004402a84c90089)) (q (ReplayFast.packedGroup 1 0x400d8001001a0bdc00480050016003c02f8051098204040088123000500160008009001a07b417b8005022a004c003803717f5004e000800d03da) (ReplayFast.packedGroup 0 0x84890416))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26047 : (runProg 6 (evenMask 217) (s26047,get4 s26047 0) p26047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h64 h78 h84 h90 h96 h104 h107 h108 h109 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s26047 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4396,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,Z5697,Z958,Z958⟩,⟨Z1933,(R Z7097 u28 28),Z1933,Z1933⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4688,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5990 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7567,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3427⟩,⟨⟨(R Z436 u105 105),(R Z5218 u117 117),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1470 u30 30),Z6786,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2477 u44 44) u64 64),Z3677⟩,⟨⟨(R u14 Z674 14),(R Z5460 u117 117),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1712,Z6890,Z1712,Z1712⟩,Z2741,Z3915⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4492,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5736,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1973 u104 104),(R Z7213 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z304 7),Z4773,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1222 96),(R Z6395 u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 Z2288 108),(R Z7616 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3471⟩,⟨⟨(R Z515 u43 43),(R Z5254 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6810,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,Z2576,Z3757⟩,⟨⟨(R u71 Z733 71),Z5521,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,Z6934,Z1755,Z1755⟩,Z2825,Z4026⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1086,Z5773,Z1086,Z1086⟩,⟨(R u71 Z2019 71),(R Z7409 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4821,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6719,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z7752 u28 28) u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3564⟩,⟨⟨Z557,Z5292,Z557,Z557⟩,⟨Z1591,(R Z6837 u116 116),Z1591,Z1591⟩,Z2623,Z3805⟩,⟨⟨(R u96 Z801 96),Z5567,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u107 Z1799 107),(R (R Z6999 u28 28) u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4588,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z5845,Z1123,Z1123⟩,⟨(R u108 Z2173 108),Z7500,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3351⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R Z6754 u28 28),Z1386,Z1386⟩,(R u109 Z2430 109),Z3613⟩,⟨⟨(R u108 Z590 108),Z5421,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6863,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R Z2664 u116 116),Z3864⟩,⟨⟨Z864,Z5661,Z864,Z864⟩,⟨(R u108 Z1846 108),Z7068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2955 121),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4404,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5703 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1939,(R Z7129 u28 28),Z1939,Z1939⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4702,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z6114,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7583 u104 104),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3437⟩,⟨⟨(R u26 Z456 26),Z5224,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1476,Z6793,Z1476,Z1476⟩,(R (R Z2504 u104 104) u128 128),Z3691⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z5468,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1729,Z6894,Z1729,Z1729⟩,(R u62 Z2777 62),Z3991⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4499 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z5741,Z1044,Z1044⟩,⟨Z1977,(R Z7276 u116 116),Z1977,Z1977⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4782,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,(R Z6486 u116 116),Z1235,Z1235⟩,⟨(R u109 Z2330 109),(R (R Z7650 u28 28) u116 116),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3503⟩,⟨⟨(R u107 Z523 107),Z5261,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1571,Z6815,Z1571,Z1571⟩,(R Z2584 u58 58),Z3763⟩,⟨⟨(R u71 Z742 71),Z5527,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,Z6946,Z1760,Z1760⟩,(R Z2850 u56 56),(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1101 u30 30),Z5778,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,(R Z7424 u28 28),Z2035,Z2035⟩,Z3257⟩,⟨⟨(R u71 Z332 71),Z4838,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R Z6726 u104 104),Z1358,Z1358⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7762 u28 28) u104 104),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3570⟩,⟨⟨Z574,Z5297,Z574,Z574⟩,⟨Z1598,(R (R Z6843 u28 28) u104 104),Z1598,Z1598⟩,Z2637,Z3823⟩,⟨⟨(R u1 Z814 1),(R Z5573 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z7025 u116 116),Z1818,Z1818⟩,(R u57 Z2940 57),Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,Z5855,Z1127,Z1127⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7510 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3359⟩,⟨⟨(R u71 Z366 71),Z4887,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,Z6764,Z1390,Z1390⟩,Z2437,Z3642⟩,⟨⟨Z599,Z5429,Z599,Z599⟩,⟨Z1659,Z6868,Z1659,Z1659⟩,(R u20 Z2670 20),Z3874⟩,⟨⟨(R u26 Z882 26),Z5667,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7072 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u126 (R u121 Z2992 121) 126),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4416,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z974 20),Z5711,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1949,(R Z7150 u116 116),Z1949,Z1949⟩,Z3071⟩,⟨⟨Z270,(R Z4715 u117 117),Z270,Z270⟩,⟨(R u71 Z1172 71),Z6178,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2280 108),(R Z7590 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3447⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5231 u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1490,Z6797,Z1490,Z1490⟩,(R u57 Z2518 57),Z3710⟩,⟨⟨(R u7 Z713 7),(R Z5495 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,(R Z6899 u116 116),Z1741,Z1741⟩,(R u62 Z2790 62),Z4002⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4526,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5746,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),Z7300,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z319 71),Z4803,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R Z6610 u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u109 Z2345 109) u125 125),Z7712,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3527⟩,⟨⟨(R u107 Z532 107),Z5266,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u96 Z1581 96),(R Z6819 u28 28),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2607 u116 116),Z3778⟩,⟨⟨(R u71 Z749 71),Z5536,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1764,Z6956,Z1764,Z1764⟩,(R u120 Z2859 120),Z4195⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4570,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1106,(R Z5784 u117 117),Z1106,Z1106⟩,⟨(R Z2053 u56 56),(R Z7472 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z337 7),Z4844,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,Z6735,Z1369,Z1369⟩,⟨Z2401,(R Z7821 u116 116),Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u108 Z579 108),Z5302,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u96 Z1637 96),Z6850,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2656,Z3833⟩,⟨⟨(R u65 Z843 65),(R Z5582 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z7040,Z1824,Z1824⟩,(R u57 Z2944 57),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4668,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1135 7),Z5862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z7529 u28 28) u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3382⟩,⟨⟨(R u1 Z389 1),Z4896,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1426 96),Z6771,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u109 Z2441 109),Z3649⟩,⟨⟨(R u109 Z641 109),Z5448,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1674 1),(R Z6877 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2680,Z3878⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5687,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1895 u45 45),(R Z7080 u116 116),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u57 Z3019 57),(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),Z5716,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1968,(R (R Z7165 u104 104) u116 116),Z1968,Z1968⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z295 u78 78),Z4731,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u20 Z1183 20),(R Z6362 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u108 Z2284 108),(R (R Z7595 u28 28) u116 116),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3454⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5248,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1498 u125 125),Z6806,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 Z2547 121),Z3752⟩,⟨⟨(R u7 Z720 7),Z5502,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z6923,Z1749,Z1749⟩,(R u126 (R u120 Z2813 120) 126),Z4011⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4534,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5768,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z7322 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3211⟩,⟨⟨(R u71 Z324 71),Z4815,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z6710 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2360 62),(R (R Z7736 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3533⟩,⟨⟨Z546,Z5272,Z546,Z546⟩,⟨(R u96 Z1586 96),(R Z6824 u104 104),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R Z2612 u116 116),Z3784⟩,⟨⟨(R u14 Z771 14),Z5545,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R Z1790 u43 43),(R Z6969 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 Z2908 120),Z4206⟩⟩,⟨⟨⟨Z88,(R Z4576 u117 117),Z88,Z88⟩,⟨Z1114,(R Z5839 u117 117),Z1114,Z1114⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z7491 u28 28),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,Z3328⟩,⟨⟨(R u7 Z341 7),Z4849,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1378,Z6741,Z1378,Z1378⟩,(R Z2426 u43 43),Z3595⟩,⟨⟨Z586,(R Z5308 u117 117),Z586,Z586⟩,⟨(R u96 Z1644 96),Z6857,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2660 u116 116),Z3860⟩,⟨⟨(R u65 Z851 65),Z5656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z7051 u116 116),Z1831,Z1831⟩,(R (R u57 Z2948 57) u58 58),Z4315⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4676,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),Z5958,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7550 u116 116),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),Z5210,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6777 u116 116),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z2454,Z3665⟩,⟨⟨(R u14 Z654 14),Z5453,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u65 Z1695 65),Z6886,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2723,Z3882⟩,⟨⟨(R u20 Z919 20),Z5692,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,(R u57 Z3031 57),Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5698 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1935,(R Z7105 u116 116),Z1935,Z1935⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4692,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6022 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z7568 u28 28),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3430⟩,⟨⟨Z440,Z5220,Z440,Z440⟩,⟨(R Z1471 u30 30),(R Z6788 u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2480 u44 44) u64 64),Z3679⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z5462,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1723,(R Z6891 u28 28),Z1723,Z1723⟩,Z2743,Z3982⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4494,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5737,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1974 u104 104),(R Z7217 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z309 7),Z4774,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z6410 u28 28),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u108 Z2294 108),(R (R Z7625 u104 104) u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3472⟩,⟨⟨(R Z517 u43 43),Z5256,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1553,Z6811,Z1553,Z1553⟩,Z2579,Z3759⟩,⟨⟨(R u71 Z736 71),Z5522,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,Z2836,Z4030⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4548,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z5774,Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z7411,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3254⟩,⟨⟨(R u71 Z329 71),(R Z4822 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6720,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z7753 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3566⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5293,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1592,(R Z6840 u28 28),Z1592,Z1592⟩,Z2632,Z3806⟩,⟨⟨(R u96 Z803 96),(R Z5568 u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u107 Z1805 107),(R Z7011 u104 104),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z4226⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4650,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5848 u117 117),Z1124,Z1124⟩,⟨(R u108 Z2175 108),Z7501,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3352⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1387,Z6757,Z1387,Z1387⟩,(R u109 Z2431 109),Z3620⟩,⟨⟨(R u108 Z591 108),Z5424,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6864 u104 104),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2665,Z3866⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5662,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1848,Z7069,Z1848,Z1848⟩,(R u121 Z2957 121),Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4407 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z5704 u117 117),Z969,Z969⟩,⟨Z1940,(R Z7130 u28 28),Z1940,Z1940⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4703,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z6115,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z7586 u116 116),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3443⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z5225,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1484,Z6794,Z1484,Z1484⟩,Z2507,Z3692⟩,⟨⟨Z705,(R Z5469 u117 117),Z705,Z705⟩,⟨Z1734,Z6895,Z1734,Z1734⟩,(R u62 Z2780 62),Z3992⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z5742,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R (R Z7285 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z316 7),Z4799,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z6562 u28 28) u116 116),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u109 Z2336 109),(R Z7676 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3512⟩,⟨⟨Z525,Z5262,Z525,Z525⟩,⟨(R Z1574 u32 32),(R Z6816 u116 116),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2585 u58 58),Z3764⟩,⟨⟨(R u71 Z745 71),(R Z5528 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1761,Z6947,Z1761,Z1761⟩,(R u120 Z2856 120),Z4042⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1102 u30 30),(R Z5779 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R (R Z7451 u28 28) u116 116),Z2041,Z2041⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z333 71),Z4839,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1361,(R Z6729 u116 116),Z1361,Z1361⟩,⟨(R u126 Z2386 126),Z7769,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3572⟩,⟨⟨Z575,Z5298,Z575,Z575⟩,⟨Z1605,(R (R Z6846 u28 28) u116 116),Z1605,Z1605⟩,Z2651,Z3824⟩,⟨⟨(R u1 Z817 1),Z5575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,(R (R Z7029 u104 104) u116 116),Z1819,Z1819⟩,(R u57 Z2941 57),Z4235⟩⟩,⟨⟨⟨Z141,(R Z4660 u117 117),Z141,Z141⟩,⟨Z1128,Z5856,Z1128,Z1128⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7512 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3372⟩,⟨⟨(R u71 Z368 71),Z4889,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1391,Z6765,Z1391,Z1391⟩,(R u109 (R u107 Z2438 107) 109),Z3644⟩,⟨⟨(R u14 Z602 14),Z5443,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1663 1),(R Z6869 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2674,Z3875⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5668 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z7073,Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z976 20),Z5712,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1950,(R Z7153 u104 104),Z1950,Z1950⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z285,(R Z4716 u117 117),Z285,Z285⟩,⟨(R u71 Z1174 71),(R Z6226 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2281 108),(R Z7591 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3449⟩,⟨⟨(R Z488 u78 78),Z5233,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1495 u125 125),Z6799,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 Z2535 121),Z3713⟩,⟨⟨(R u7 Z714 7),Z5497,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,Z6900,Z1743,Z1743⟩,(R u62 Z2792 62),Z4006⟩⟩,⟨⟨⟨Z35,Z4527,Z35,Z35⟩,⟨(R Z1073 u117 117),(R Z5748 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1990 7),Z7301,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z320 71),Z4807,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z6622 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7713 u104 104),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3528⟩,⟨⟨(R u107 Z535 107),Z5267,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1583 96),Z6821,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R Z2608 u116 116),Z3780⟩,⟨⟨(R u71 Z751 71),(R Z5538 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z6959,Z1765,Z1765⟩,(R u120 Z2860 120),Z4196⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4571,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R Z5785 u117 117),Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R (R Z7481 u104 104) u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z338 7),(R Z4845 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,Z6737,Z1372,Z1372⟩,⟨Z2409,(R Z7830 u116 116),Z2409,Z2409⟩,Z3591⟩,⟨⟨Z580,(R Z5303 u117 117),Z580,Z580⟩,⟨(R u96 Z1638 96),(R Z6851 u104 104),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2657,Z3854⟩,⟨⟨(R u65 Z845 65),(R Z5583 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,(R Z7043 u28 28),Z1825,Z1825⟩,(R u57 Z2945 57),Z4247⟩⟩,⟨⟨⟨Z189,Z4670,Z189,Z189⟩,⟨(R u7 Z1137 7),(R Z5864 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7537 u116 116),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3384⟩,⟨⟨(R u1 Z398 1),(R Z4899 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1427 96),Z6772,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u109 Z2443 109),Z3651⟩,⟨⟨(R u109 Z644 109),Z5449,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),(R Z6881 u116 116),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u20 Z2681 20),Z3879⟩,⟨⟨(R Z915 u90 90),Z5688,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u109 Z1899 109),Z7082,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z3020 57),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4476,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),Z5732,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1969,(R Z7192 u28 28),Z1969,Z1969⟩,(R u108 Z3107 108)⟩,⟨⟨Z296,Z4732,Z296,Z296⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z6363 u28 28),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u108 Z2285 108),(R Z7596 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3455⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5251,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1499 u125 125),Z6807,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2548 121),Z3753⟩,⟨⟨(R u7 Z722 7),(R Z5504 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z6925,Z1750,Z1750⟩,(R u126 Z2815 126),Z4012⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4535,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z5769,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z7341 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231⟩,⟨⟨(R u71 Z325 71),Z4816,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1282 u90 90),Z6713,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2362 62),(R Z7741 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3534⟩,⟨⟨Z547,(R Z5273 u117 117),Z547,Z547⟩,⟨(R u96 Z1588 96),(R Z6829 u28 28),(R u96 Z1588 96),(R u96 Z1588 96)⟩,Z2613,Z3789⟩,⟨⟨(R Z783 u32 32),(R Z5547 u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1791 u43 43),(R Z6972 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4582,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,Z5841,Z1118,Z1118⟩,⟨(R (R Z2159 u44 44) u58 58),Z7494,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,Z3337⟩,⟨⟨(R u7 Z342 7),Z4853,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R Z6743 u104 104),Z1379,Z1379⟩,(R (R Z2427 u43 43) u45 45),Z3596⟩,⟨⟨(R u108 Z587 108),(R Z5309 u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u96 Z1646 96),(R Z6858 u104 104),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2661 u116 116),Z3861⟩,⟨⟨(R u65 Z853 65),Z5657,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,Z7056,Z1834,Z1834⟩,(R u121 Z2949 121),Z4316⟩⟩,⟨⟨⟨Z194,(R Z4679 u117 117),Z194,Z194⟩,⟨(R u7 Z1145 7),Z5962,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7559 u104 104) u116 116),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3422⟩,⟨⟨(R u65 Z424 65),Z5211,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6781,Z1447,Z1447⟩,Z2463,Z3670⟩,⟨⟨(R u14 Z657 14),Z5454,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1698 65),Z6887,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2729,Z3884⟩,⟨⟨(R u20 Z922 20),Z5693,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1925,(R Z7090 u104 104),Z1925,Z1925⟩,(R u57 Z3033 57),Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4400,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),Z5700,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1936,(R Z7108 u28 28),Z1936,Z1936⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z6030,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7578 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3433⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z5221,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1472 u30 30),(R Z6791 u116 116),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u108 Z2487 108),Z3689⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z5466,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1724,Z6892,Z1724,Z1724⟩,Z2744,Z3983⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5738,Z1023,Z1023⟩,⟨Z1975,(R Z7222 u104 104),Z1975,Z1975⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z312 7),Z4778,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1224 120),(R Z6442 u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u109 Z2323 109),(R Z7632 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3475⟩,⟨⟨(R Z518 u43 43),Z5257,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1564,Z6812,Z1564,Z1564⟩,(R Z2581 u58 58),Z3760⟩,⟨⟨(R u71 Z739 71),Z5525,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z6939,Z1758,Z1758⟩,Z2843,Z4031⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4552,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z5775 u117 117),Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z7413 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3255⟩,⟨⟨(R u71 Z330 71),Z4824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1341,Z6722,Z1341,Z1341⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7760 u28 28) u104 104),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3568⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5294 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1595,(R Z6841 u28 28),Z1595,Z1595⟩,Z2634,Z3808⟩,⟨⟨(R u96 Z804 96),Z5570,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u107 Z1808 107),(R Z7017 u104 104),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2938 57),Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4654,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R Z5849 u117 117),Z1125,Z1125⟩,⟨(R u108 Z2177 108),(R Z7502 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3353⟩,⟨⟨(R u71 Z363 71),(R Z4864 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R Z6759 u104 104),Z1388,Z1388⟩,(R u107 Z2433 107),Z3632⟩,⟨⟨(R u108 Z592 108),Z5425,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6866,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2668,Z3868⟩,⟨⟨(R u20 Z877 20),Z5665,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 Z1853 108),Z7070,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2962 121),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4408 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),Z5707,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1946,(R (R Z7135 u28 28) u116 116),Z1946,Z1946⟩,(R u121 Z3059 121)⟩,⟨⟨Z247,Z4704,Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z6162 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7588 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3445⟩,⟨⟨Z470,Z5228,Z470,Z470⟩,⟨Z1485,Z6795,Z1485,Z1485⟩,(R u57 Z2509 57),Z3696⟩,⟨⟨(R u7 Z707 7),Z5471,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1735,(R Z6896 u104 104),Z1735,Z1735⟩,(R u62 Z2781 62),Z3995⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5743 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z7295,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z317 7),Z4801,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6594 u116 116),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R Z7695 u28 28) u116 116),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,Z3519⟩,⟨⟨(R u107 Z526 107),Z5263,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1579,Z6817,Z1579,Z1579⟩,(R Z2586 u58 58),Z3775⟩,⟨⟨(R u71 Z746 71),Z5530,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1762,(R Z6949 u28 28),Z1762,Z1762⟩,(R u120 Z2857 120),Z4046⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4567,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1103,Z5781,Z1103,Z1103⟩,⟨Z2048,Z7461,Z2048,Z2048⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z334,Z4842,Z334,Z334⟩,⟨(R Z1363 u28 28),Z6733,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),(R Z7801 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3574⟩,⟨⟨Z577,(R Z5299 u117 117),Z577,Z577⟩,⟨(R u96 Z1633 96),(R Z6847 u28 28),(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2652,Z3825⟩,⟨⟨(R u1 Z823 1),Z5576,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1821,Z7038,Z1821,Z1821⟩,(R u57 Z2942 57),Z4236⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4666,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1129,(R Z5858 u117 117),Z1129,Z1129⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7515,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3373⟩,⟨⟨(R Z386 u104 104),Z4892,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1392,Z6766,Z1392,Z1392⟩,(R u109 (R u107 Z2439 107) 109),Z3645⟩,⟨⟨(R u14 Z605 14),Z5444,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u1 Z1666 1),(R Z6872 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u20 Z2675 20),Z3876⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5670,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1893 u45 45),Z7075,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 (R u121 Z2997 121) 126),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z977 20),(R Z5713 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1957,(R Z7156 u116 116),Z1957,Z1957⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z289,(R Z4720 u117 117),Z289,Z289⟩,⟨(R u71 Z1175 71),Z6294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2282 108),(R (R Z7592 u28 28) u104 104),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3451⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5234,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1496 u125 125),(R Z6801 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 Z2541 121),Z3715⟩,⟨⟨(R u7 Z716 7),Z5498,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z6907 u28 28),Z1744,Z1744⟩,(R u126 (R u120 Z2809 120) 126),Z4007⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R Z5749 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1992 7),Z7308,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z321 71),Z4811,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z6634 u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7716 u116 116),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3530⟩,⟨⟨(R u107 Z538 107),Z5270,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 Z1584 96),Z6822,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R Z2610 u116 116),Z3782⟩,⟨⟨Z754,Z5540,Z754,Z754⟩,⟨(R Z1787 u43 43),(R Z6961 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2868,Z4199⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4574 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1109,Z5788,Z1109,Z1109⟩,⟨(R Z2055 u56 56),Z7489,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3321⟩,⟨⟨(R u7 Z339 7),Z4847,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,(R Z6738 u28 28),Z1375,Z1375⟩,Z2411,Z3593⟩,⟨⟨(R u108 Z581 108),Z5305,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u96 Z1640 96),(R Z6854 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2658,Z3858⟩,⟨⟨(R u65 Z847 65),Z5586,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,Z7046,Z1828,Z1828⟩,(R u57 Z2946 57),Z4248⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4672,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5865 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2232 107),(R Z7544 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),Z4903,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1430,Z6773,Z1430,Z1430⟩,(R u107 Z2444 107),Z3656⟩,⟨⟨(R Z646 u78 78),(R Z5450 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1689 65),Z6884,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u20 Z2682 20),Z3880⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5689 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u109 Z1902 109),Z7084,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z3022 57),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4486,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z986 20),Z5733,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1971 u104 104),Z7195,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R Z297 u78 78),Z4770,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1212 120),(R Z6382 u104 104),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2286 108),Z7605,(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3456⟩,⟨⟨Z493,Z5252,Z493,Z493⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z6808 u28 28),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R Z2556 u117 117),Z3754⟩,⟨⟨(R u7 Z723 7),(R Z5505 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,Z6926,Z1752,Z1752⟩,(R u126 Z2816 126),Z4022⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4539 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z5770 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z7381 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z326 71),Z4819,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6715,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z7746 u28 28) u116 116),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3547⟩,⟨⟨Z548,Z5275,Z548,Z548⟩,⟨(R u96 Z1589 96),Z6832,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2619,Z3801⟩,⟨⟨(R u96 Z790 96),Z5549,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u107 Z1796 107),Z6985,(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4583,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,Z5842,Z1119,Z1119⟩,⟨(R Z2161 u58 58),(R Z7496 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3339⟩,⟨⟨(R u7 Z343 7),Z4854,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z6746 u116 116),Z1381,Z1381⟩,(R u109 (R u107 Z2428 107) 109),Z3610⟩,⟨⟨(R u108 Z588 108),Z5312,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u96 Z1649 96),(R Z6861 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2662 u116 116),Z3862⟩,⟨⟨(R u65 Z854 65),Z5658,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z7059,Z1837,Z1837⟩,(R u121 Z2951 121),Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4680 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5970,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7564 u116 116),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3424⟩,⟨⟨(R u65 Z427 65),Z5212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,Z6782,Z1461,Z1461⟩,Z2469,Z3672⟩,⟨⟨(R u14 Z661 14),Z5457,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1701 65),Z6888,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2735,Z3885⟩,⟨⟨(R u20 Z926 20),(R Z5694 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1928,(R Z7093 u116 116),Z1928,Z1928⟩,(R u121 Z3045 121),Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4403,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z5701,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R Z7126 u116 116),Z1937,Z1937⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6094 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7581,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3434⟩,⟨⟨(R u14 Z453 14),Z5223,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1475,Z6792,Z1475,Z1475⟩,(R u108 Z2493 108),Z3690⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z5467,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1726,Z6893,Z1726,Z1726⟩,Z2772,Z3990⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5739 u117 117),Z1032,Z1032⟩,⟨(R Z1976 u104 104),Z7265,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z314 7),(R Z4780 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z6454 u28 28),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u109 Z2325 109),Z7636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩,⟨⟨(R Z519 u43 43),Z5258,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,(R Z6813 u104 104),Z1566,Z1566⟩,(R Z2582 u58 58),Z3762⟩,⟨⟨(R u71 Z740 71),Z5526,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1759,Z6940,Z1759,Z1759⟩,(R Z2848 u56 56),(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4562,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1098 u30 30),Z5777,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),(R Z7418 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3256⟩,⟨⟨(R u71 Z331 71),Z4825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,Z6724,Z1355,Z1355⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3569⟩,⟨⟨Z573,Z5296,Z573,Z573⟩,⟨Z1597,(R Z6842 u28 28),Z1597,Z1597⟩,Z2635,Z3809⟩,⟨⟨(R Z806 u78 78),Z5571,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1814,(R Z7020 u116 116),Z1814,Z1814⟩,(R u57 Z2939 57),Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4655,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z5852,Z1126,Z1126⟩,⟨(R Z2187 u105 105),Z7506,(R Z2187 u105 105),(R Z2187 u105 105)⟩,Z3355⟩,⟨⟨(R u71 Z365 71),Z4866,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R Z6762 u116 116),Z1389,Z1389⟩,Z2435,Z3633⟩,⟨⟨Z593,(R Z5427 u117 117),Z593,Z593⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6867 u116 116),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2669,Z3873⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5666,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u108 Z1859 108),Z7071,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R u121 (R Z2964 u105 105) 121) u125 125),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z973 20),Z5710,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1948,Z7145,Z1948,Z1948⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u14 Z267 14),Z4707,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1171 71),Z6174,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2279 108),(R Z7589 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3446⟩,⟨⟨Z481,Z5229,Z481,Z481⟩,⟨Z1487,(R Z6796 u28 28),Z1487,Z1487⟩,(R u57 Z2512 57),Z3708⟩,⟨⟨(R u7 Z710 7),Z5488,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1738,Z6898,Z1738,Z1738⟩,(R u62 Z2789 62),Z3996⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4516,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1070,Z5745,Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z7298,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z318 71),Z4802,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z6602,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z7698,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,Z3521⟩,⟨⟨(R u107 Z529 107),(R Z5264 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u96 Z1580 96),Z6818,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2596,Z3776⟩,⟨⟨(R u71 Z748 71),Z5535,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z6953,Z1763,Z1763⟩,(R u120 Z2858 120),Z4048⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5782,Z1105,Z1105⟩,⟨Z2052,(R Z7469 u104 104),Z2052,Z2052⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z4843,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z6734,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z7810 u104 104) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3579⟩,⟨⟨Z578,Z5301,Z578,Z578⟩,⟨(R u96 Z1634 96),Z6849,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2655,Z3830⟩,⟨⟨(R u65 Z840 65),Z5579,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,Z7039,Z1822,Z1822⟩,(R u57 Z2943 57),(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z163,Z4667,Z163,Z163⟩,⟨(R u7 Z1132 7),(R Z5859 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z7520 u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3380⟩,⟨⟨Z387,Z4893,Z387,Z387⟩,⟨Z1393,Z6768,Z1393,Z1393⟩,(R u109 (R u107 Z2440 107) 109),Z3647⟩,⟨⟨(R Z625 u45 45),Z5447,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1672 1),(R (R Z6876 u104 104) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u20 Z2676 20),Z3877⟩,⟨⟨(R Z913 u84 84),Z5671,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z7076,Z1894,Z1894⟩,Z3018,Z4351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),Z5715,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1959,(R Z7158 u104 104),Z1959,Z1959⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z294 u78 78),Z4730,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1182,(R Z6342 u116 116),Z1182,Z1182⟩,⟨(R u108 Z2283 108),(R Z7594 u28 28),(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3452⟩,⟨⟨(R Z490 u90 90),Z5247,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1497 u125 125),(R Z6804 u116 116),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2542 121),Z3750⟩,⟨⟨(R u7 Z719 7),Z5501,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z6920,Z1746,Z1746⟩,(R u126 (R u120 Z2812 120) 126),Z4010⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4531,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),Z5752,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1995 7),Z7320,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4814,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z6646 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2348,(R (R Z7725 u104 104) u116 116),Z2348,Z2348⟩,Z3531⟩,⟨⟨Z540,Z5271,Z540,Z540⟩,⟨(R u96 Z1585 96),Z6823,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2611,Z3783⟩,⟨⟨Z758,Z5544,Z758,Z758⟩,⟨Z1788,Z6964,Z1788,Z1788⟩,(R Z2877 u117 117),Z4200⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4575 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1110,Z5838,Z1110,Z1110⟩,⟨Z2136,Z7490,Z2136,Z2136⟩,Z3322⟩,⟨⟨(R u7 Z340 7),Z4848,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,Z6740,Z1376,Z1376⟩,(R (R Z2423 u43 43) u45 45),Z3594⟩,⟨⟨(R u108 Z585 108),Z5306,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u96 Z1643 96),Z6856,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2659,Z3859⟩,⟨⟨(R u65 Z849 65),Z5653,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,Z7050,Z1830,Z1830⟩,(R u57 Z2947 57),Z4252⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4675,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5871 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2233 107),(R Z7547 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),Z5208,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1439 96),(R Z6774 u104 104),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u107 Z2446 107),Z3663⟩,⟨⟨(R u14 Z653 14),Z5452,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1692 65),Z6885,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u20 Z2686 20),Z3881⟩,⟨⟨Z917,Z5691,Z917,Z917⟩,⟨(R Z1920 u117 117),(R Z7085 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3029 57),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z989 20),(R Z5734 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1972 u104 104),(R Z7200 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z298 u78 78),Z4772,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z6394 u116 116),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u108 Z2287 108),(R Z7613 u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3458⟩,⟨⟨Z514,Z5253,Z514,Z514⟩,⟨(R u126 Z1535 126),Z6809,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2560,Z3756⟩,⟨⟨(R u7 Z725 7),Z5508,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z6932,Z1754,Z1754⟩,(R u126 Z2818 126),Z4023⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,Z5772,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z7399,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z327 71),Z4820,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6717,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2365 62),(R (R Z7749 u28 28) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3563⟩,⟨⟨Z551,Z5276,Z551,Z551⟩,⟨Z1590,(R Z6834 u104 104),Z1590,Z1590⟩,Z2620,Z3803⟩,⟨⟨(R u96 Z794 96),Z5566,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1797,(R Z6992 u28 28),Z1797,Z1797⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),Z4215⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4584,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5843 u117 117),Z1121,Z1121⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z7499 u116 116),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3341⟩,⟨⟨(R u7 Z344 7),Z4857,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z6751,Z1384,Z1384⟩,(R u109 Z2429 109),Z3611⟩,⟨⟨Z589,Z5419,Z589,Z589⟩,⟨(R (R u96 Z1654 96) u128 128),Z6862,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R Z2663 u116 116),Z3863⟩,⟨⟨(R u65 Z856 65),(R Z5659 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u44 44),Z7062,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z2953 121),Z4324⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4687,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5974,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7566 u116 116),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3425⟩,⟨⟨(R u65 Z430 65),Z5216,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R Z6783 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2475 u44 44) u64 64),Z3675⟩,⟨⟨(R u14 Z663 14),Z5458,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2740,Z3895⟩,⟨⟨Z943,Z5696,Z943,Z943⟩,⟨Z1931,Z7096,Z1931,Z1931⟩,(R u121 Z3046 121),Z4394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26047 ok26047)
