import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36655 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035927978913873974) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 125357211287592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 9150666047623862812768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 6124985642184786214924) (lf 1859763) (lf 1859763))) (node (node (lf 1138699) (lf 14228357204) (lf 1138699) (lf 1138699)) (node (lf 132503030849709) (lf 1117009267364134996) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 1130525561656688652) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 936849888703545382) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 14227816532) (lf 11879456905) (lf 11879456905)) (node (lf 106115691405487) (lf 125356808634458) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 138002668584992) (lf 14832803997) (lf 14832803997)) (lf 3391821)) (node (node (lf 120956816359564) (lf 126456320720998) (lf 120956816359564) (lf 120956816359564)) (node (lf 14430101703) (lf 112157300310092) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 1130517867491098672) (lf 16577781927) (lf 16577781927)) (lf 1278091))) (node (node (node (lf 1335429) (lf 125357211574372) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 7114276904) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 137997836353544) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 882806691430170636) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049477) (lf 15033172008) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 1117018063457157220) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 137998775877654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178785) (lf 972891881070067792) (lf 3178785) (lf 3178785))) (node (node (lf 14161240211) (lf 15435874394) (lf 14161240211) (lf 14161240211)) (node (lf 12953567408) (lf 112163071672396) (lf 12953567408) (lf 12953567408)) (node (lf 1008928926440472734) (lf 1103492970386636836) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277145)) (node (node (lf 14966579351) (lf 1008922875233304660) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 8855446078252865290324) (lf 14027366537) (lf 14027366537)) (node (lf 16175177957) (lf 138003608961118) (lf 16175177957) (lf 16175177957)) (lf 15301927012))) (node (node (node (lf 2483101701) (lf 117656804606038) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 1035927981396901942) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 1130512367248523272) (lf 16174948559) (lf 16174948559)) (node (lf 1941725) (lf 999900282413105174) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 1409130) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 918834386655871030) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1103496267982045206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260715)) (node (node (lf 10256632915856606773254) (lf 16643981418) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 117660629942358) (lf 1613893) (lf 1613893)) (node (lf 123709823844560) (lf 1130511269750145062) (lf 123709823844560) (lf 123709823844560)) (lf 3359083)) (node (node (lf 12013854883) (lf 126454307045478) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 8486511197877514797142) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181492303) (lf 1103500669115629636) (lf 7181492303) (lf 7181492303)) (lf 10470121562))) (node (node (node (lf 13221798021) (lf 123154362876000) (lf 13221798021) (lf 13221798021)) (node (lf 385063) (lf 125357211877476) (lf 385063) (lf 385063)) (node (lf 5704933443) (lf 1130494775330652172) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 14362869846) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 125357211992164) (lf 136352328261814) (lf 136352328261814)) (node (lf 136904298930391) (lf 1130525562596212762) (lf 136904298930391) (lf 136904298930391)) (lf 3178821)) (node (node (lf 1270064574955216906) (lf 126455381196902) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 13758931077) (lf 1080990367291932774) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 1103490771766001706) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 125355399856260) (lf 131952938975272) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082885) (lf 1080987063388209242) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 7453115184498247565320) (lf 811059) (lf 811059)) (lf 112161729380359)))) (node (node (node (node (lf 155655) (lf 116560715481099) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 112157300195368) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465223) (lf 1080990361923174502) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269))) (node (node (lf 614411) (lf 15302099044) (lf 614411) (lf 614411)) (node (lf 132503030833297) (lf 123156845822042) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406084) (lf 1103472078591655956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227925) (lf 8191327237512327004198) (lf 3227925) (lf 3227925))) (node (node (lf 1204243) (lf 14227947604) (lf 1204243) (lf 1204243)) (node (lf 105015911309487) (lf 1026943872825852000) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 1130494776941264932) (lf 53332690034775) (lf 53332690034775)) (lf 3211601)) (node (node (lf 4228128799) (lf 112163072213068) (lf 4228128799) (lf 4228128799)) (node (lf 14027382981) (lf 8855464088253328293964) (lf 14027382981) (lf 14027382981)) (node (lf 16711999717) (lf 134702926594110) (lf 16711999717) (lf 16711999717)) (lf 1409159))) (node (node (node (lf 1335431) (lf 12885770251) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1080987063388209192) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7969903243938975268876) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 16107044904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 417813) (lf 131952938975338) (lf 417813) (lf 417813)) (node (lf 122610110881943) (lf 1130494776001740822) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326241) (lf 8191327255104513048646) (lf 3326241) (lf 3326241))) (node (node (lf 5704425477) (lf 125359358771296) (lf 5704425477) (lf 5704425477)) (node (lf 5033730115) (lf 1080976073640771660) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1103500666968145956) (lf 53332690018337) (lf 53332690018337)) (lf 3440987)) (node (node (lf 1297089471455674384) (lf 1008923974744932438) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1777873) (lf 9150611997831264501844) (lf 1777873) (lf 1777873)) (node (lf 15906676909) (lf 1130512370872401982) (lf 15906676909) (lf 15906676909)) (lf 1106026))) (node (node (node (lf 4630618117) (lf 117656804737110) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693907596) (lf 12886425772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432081) (lf 1103500665089097736) (lf 14027432081) (lf 14027432081)) (node (lf 3162371) (lf 972878684917268506) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 131953610063926) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 9150548930943806783542) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 137999044313114) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 84023517546408279781031942) (lf 126454307012648) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412128261) (lf 125357211287642) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806339) (lf 1130514568285077542) (lf 6778806339) (lf 6778806339)) (lf 3506539)) (node (node (lf 8338730055520019054755) (lf 1117024659453182064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 8486529212276024311894) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 843855) (lf 1130517868967493702) (lf 843855) (lf 843855)) (lf 11543052299))) (node (node (node (lf 319495) (lf 1117015861950873696) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 136352328155256) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1130500272888872972) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 891813892295540772) (lf 3293449) (lf 3293449))) (node (node (lf 2214731789) (lf 15436611686) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276699) (lf 136352328269944) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711950553) (lf 138000118136864) (lf 16711950553) (lf 16711950553)) (lf 3342661)) (node (node (lf 102814874558611) (lf 102266796474422) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 1117024661869101168) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 1130525563669954602) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3449251)) (node (node (lf 30239321546787) (lf 1080963973643681832) (lf 30239321546787) (lf 30239321546787)) (node (lf 121509793849541) (lf 126450951569498) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 828753600028393480) (lf 2056437) (lf 2056437)) (lf 117659288002646)))) (node (node (node (node (lf 548875) (lf 126456320548966) (lf 548875) (lf 548875)) (node (lf 1333091880732508196) (lf 1008922871206674472) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989323) (lf 1103458883646619656) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 16644276344) (lf 1663115) (lf 1663115)) (node (lf 1080961229026328720) (lf 131952938975322) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 1103478675661520916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227927) (lf 972878686393663536) (lf 3227927) (lf 3227927))) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (node (lf 864796144299327646) (lf 1117015865373425760) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6376087639) (lf 134702523777060) (lf 6376087639) (lf 6376087639)) (lf 3375445)) (node (node (lf 6375596059) (lf 123158188490848) (lf 6375596059) (lf 6375596059)) (node (lf 14564335815) (lf 1117004865827848268) (lf 14564335815) (lf 14564335815)) (node (lf 2040039) (lf 138001998348358) (lf 2040039) (lf 2040039)) (lf 1523851))) (node (node (node (lf 1597579) (lf 112157300195339) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 131948912394280) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 1130500272620437512) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 25233924184) (lf 828753600833699860) (lf 25233924184) (lf 25233924184))) (node (node (lf 139275) (lf 1573036) (lf 139275) (lf 139275)) (node (lf 34638307680295) (lf 918836590779400246) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 134702523662358) (lf 122609976631495) (lf 122609976631495)) (lf 3227943)) (node (node (lf 85771907383428) (lf 136354475212896) (lf 85771907383428) (lf 85771907383428)) (node (lf 14161584323) (lf 1026937276158738516) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1130496976098770982) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3440993)) (node (node (lf 2617548835) (lf 10469851226) (lf 2617548835) (lf 2617548835)) (node (lf 972891882010476680) (lf 1117009263874359380) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 925803) (lf 1103500668712976446) (lf 925803) (lf 925803)) (lf 16107266160))) (node (node (node (lf 10000343173) (lf 125351037190155) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 123157785968736) (lf 3288719403) (lf 3288719403)) (node (lf 16175079633) (lf 1103464381473275916) (lf 16175079633) (lf 16175079633)) (node (lf 3227907) (lf 936856480001851424) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 1523802) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 1008906379203444790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 1130500273828397082) (lf 66526963769429) (lf 66526963769429)) (lf 3391797)) (node (node (lf 118209782210711) (lf 12483657884) (lf 118209782210711) (lf 118209782210711)) (node (lf 11953868503918561476612) (lf 136352327729242) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024035) (lf 1103503965637296166) (lf 6913024035) (lf 6913024035)) (lf 3342703)) (node (node (lf 6778331173) (lf 112161729380392) (lf 6778331173) (lf 6778331173)) (node (lf 1679437) (lf 1035945569153761366) (lf 1679437) (lf 1679437)) (node (lf 7583965233) (lf 1130517869235929162) (lf 7583965233) (lf 7583965233)) (lf 12885229579))) (node (node (node (lf 1368199) (lf 126450951569415) (lf 1368199) (lf 1368199)) (node (lf 855780697969082534) (lf 1080976072298594380) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14430134419) (lf 1103490769752735756) (lf 14430134419) (lf 14430134419)) (node (lf 3244301) (lf 8191327236412815376420) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 116561923440716) (lf 3288473609) (lf 3288473609)) (node (lf 1126004372998013082) (lf 1008922877246570580) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558297154224275482) (lf 16845832224) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260743)) (node (node (lf 837756402512576650) (lf 100066027978806) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8412670172895966150788) (lf 954875278302806092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 1130507971886301232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3219847)) (node (node (lf 56628540203047) (lf 125356808634408) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1117024657037197402) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 7969786148149640167432) (lf 2056439) (lf 2056439)) (lf 11543863386)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953878499335) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342097980609806346) (lf 1008923970718318632) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 778319) (lf 1103464381204840456) (lf 778319) (lf 778319)) (node (lf 974903) (lf 7453223273088327909388) (lf 974903) (lf 974903))) (node (node (lf 9887797105876965343236) (lf 13690830888) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 450611) (lf 123156845903968) (lf 450611) (lf 450611)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162395) (lf 972886383511928902) (lf 3162395) (lf 3162395))) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 1080990366889279590) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269340878) (lf 1103489671851704356) (lf 123160269340878) (lf 123160269340878)) (lf 3490133)) (node (node (lf 10671579287) (lf 131954281513072) (lf 10671579287) (lf 10671579287)) (node (lf 14564253833) (lf 1117009263874228308) (lf 14564253833) (lf 14564253833)) (node (lf 136355549855972) (lf 138002669437008) (lf 136355549855972) (lf 136355549855972)) (lf 14228185172))) (node (node (node (lf 7158066364012550996100) (lf 116557293109332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125925) (lf 954863188104085558) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448525) (lf 1130507969201946632) (lf 14027448525) (lf 14027448525)) (node (lf 2056429) (lf 8191291198819703324692) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 1409114) (lf 647185) (lf 647185)) (node (lf 11437512780695877238806) (lf 1026926280371372086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 1103489670912180246) (lf 122609976533143) (lf 122609976533143)) (lf 3457321)) (node (node (lf 954848892909928580) (lf 15435907174) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 1117009268706312276) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714764496) (lf 138001058676774) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391845)) (node (node (lf 11476967587) (lf 1080987066341130336) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 117654858448982) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584145455) (lf 1130512371275055172) (lf 7584145455) (lf 7584145455)) (lf 12483526795))) (node (node (node (lf 11074117765) (lf 131948912263179) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 131953878990960) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906966672) (lf 137998104789004) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3293443) (lf 7969741127546529169444) (lf 3293443) (lf 3293443))) (node (node (lf 1433735) (lf 1523818) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651826838) (lf 1080963973644107830) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 1130511268944838682) (lf 123709622509781) (lf 123709622509781)) (lf 3244351)) (node (node (lf 7896026205551422750854) (lf 117659288174678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747289283) (lf 125357211336804) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 134702523826218) (lf 15369789603) (lf 15369789603)) (lf 3359091)) (node (node (lf 125905692565637) (lf 123156845821992) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 9150666042126304673878) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506990543024) (lf 1103500669920936016) (lf 132506990543024) (lf 132506990543024)) (lf 126450682626059))) (node (node (node (lf 1188959098322862084) (lf 1409180) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11216124826914795094032) (lf 1026937274816561236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1103496267310956556) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 855785095410728998) (lf 3162383) (lf 3162383))) (node (node (lf 5436219409) (lf 13691076684) (lf 5436219409) (lf 5436219409)) (node (lf 4228309039) (lf 117660227289174) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 138001863180320) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 86321998758028) (lf 117660227698774) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027736550504384708614) (lf 8412679180088710447180) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1130512369932877872) (lf 6912794663) (lf 6912794663)) (lf 3441023)) (node (node (lf 88859811120685952352403462) (lf 112163071557672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 9150612004428334268512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056419) (lf 5534689831825006821388) (lf 2056419) (lf 2056419)) (lf 11543592967))))) (node (node (node (node (node (lf 155653) (lf 100062672109575) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 12885770280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 8855473108646722584676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 6272559594774731063308) (lf 1728691) (lf 1728691))) (node (node (lf 106507) (lf 14362574934) (lf 106507) (lf 106507)) (node (lf 132504104607919) (lf 117659287634006) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307530389) (lf 1130488178797658132) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326223) (lf 972878685722574886) (lf 3326223) (lf 3326223))) (node (node (lf 14026940553) (lf 123159530176596) (lf 14026940553) (lf 14026940553)) (node (lf 106115691405471) (lf 126456320278618) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 138003205521440) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 1302559) (lf 12483526762) (lf 1302559) (lf 1302559)) (node (lf 15503843527) (lf 1008918473831350348) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1103500667773452336) (lf 15503777959) (lf 15503777959)) (lf 1105960))) (node (node (node (lf 1597573) (lf 125357211287563) (lf 1597573) (lf 1597573)) (node (lf 102815948431523) (lf 131948912263208) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 1103472077786349576) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 909828289194442764) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 15301640232) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 126455380787302) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1103472078725873686) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 8191291225207982391364) (lf 3211553) (lf 3211553))) (node (node (lf 7748434236364146507923) (lf 868442) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953518256) (lf 1008918479602712652) (lf 12953518256) (lf 12953518256)) (node (lf 122609909481630) (lf 1130514568150859812) (lf 122609909481630) (lf 122609909481630)) (lf 3342681)) (node (node (lf 14966841503) (lf 116558702395476) (lf 14966841503) (lf 14966841503)) (node (lf 1777861) (lf 9150593983432754987092) (lf 1777861) (lf 1777861)) (node (lf 16175177933) (lf 1103489673596534846) (lf 16175177933) (lf 16175177933)) (lf 15301959780))) (node (node (node (lf 4630585349) (lf 1008923970718318603) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 100067101720630) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 1130514566271811592) (lf 132506252353743) (lf 132506252353743)) (node (lf 137455329968348) (lf 8191246163922941165590) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 647215) (lf 16107536496) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 8855355989767643299894) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 1130517865746268182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309867)) (node (node (lf 10256777031044682629126) (lf 136355548954736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505150531) (lf 1080981571198910550) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 1103490771497566246) (lf 1859683) (lf 1859683)) (lf 3391851)) (node (node (lf 15235080355) (lf 1080990364876013670) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1008923971389489238) (lf 113813212455107) (lf 113813212455107)) (node (lf 7181492271) (lf 1103503967650562116) (lf 7181492271) (lf 7181492271)) (lf 125354795655268))) (node (node (node (lf 7231862348606289805445) (lf 123152416636939) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 516143) (lf 126456723505254) (lf 516143) (lf 516143)) (node (lf 5704933395) (lf 1103475376589717516) (lf 5704933395) (lf 5704933395)) (node (lf 3211529) (lf 7010555471708161441828) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 1572954) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16644513974) (lf 126456723619942) (lf 16644513974) (lf 16644513974)) (node (lf 16711885015) (lf 134701180551200) (lf 16711885015) (lf 16711885015)) (lf 3195205)) (node (node (lf 10404368998033136959498) (lf 11544002666) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369674949) (lf 1117019164310962278) (lf 15369674949) (lf 15369674949)) (node (lf 195719848542276) (lf 1130512369530224682) (lf 195719848542276) (lf 195719848542276)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 136350985551912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301387) (lf 1117015860944044122) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 8191029983444245594120) (lf 679987) (lf 679987)) (lf 112161729380363)))) (node (node (node (node (lf 548871) (lf 12482985995) (lf 548871) (lf 548871)) (node (lf 22542605918217) (lf 1080976068271767592) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 1117019159479009382) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 7231790286609372577804) (lf 2007253) (lf 2007253))) (node (node (lf 1155211) (lf 15436316774) (lf 1155211) (lf 1155211)) (node (lf 132504104607889) (lf 125355869110362) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406036) (lf 1103473178103300116) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3277077) (lf 7453277332776530870314) (lf 3277077) (lf 3277077))) (node (node (lf 1543675923) (lf 131955623329876) (lf 1543675923) (lf 1543675923)) (node (lf 105015911309471) (lf 1035951072080609376) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338139) (lf 1130496975964553252) (lf 6510338139) (lf 6510338139)) (lf 3244369)) (node (node (lf 6375612447) (lf 116561118724180) (lf 6375612447) (lf 6375612447)) (node (lf 14564253893) (lf 1035940071595622476) (lf 14564253893) (lf 14564253893)) (node (lf 1892581) (lf 138001461477438) (lf 1892581) (lf 1892581)) (lf 1409163))) (node (node (node (lf 1597575) (lf 131954281341040) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 1117015860944044072) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192783) (lf 1103475376321282056) (lf 62128917192783) (lf 62128917192783)) (node (lf 206716307161176) (lf 8191264172823892541452) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7526974222789667537028) (lf 16643981352) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 303125) (lf 136350985551978) (lf 303125) (lf 303125)) (node (lf 135804250415303) (lf 1130496975025029142) (lf 135804250415303) (lf 135804250415303)) (lf 3195173)) (node (node (lf 1243039678052057092) (lf 126458870415456) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5033746499) (lf 1117004870659801164) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1103503965503078436) (lf 53332689952801) (lf 53332689952801)) (lf 3473755)) (node (node (lf 1297089471455674384) (lf 117658214023254) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564335753) (lf 1035944469642133588) (lf 14564335753) (lf 14564335753)) (node (lf 15906480301) (lf 1130514569895690302) (lf 15906480301) (lf 15906480301)) (lf 868363))) (node (node (node (lf 4630683653) (lf 117654858416139) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 112162669690956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1130525561388253192) (lf 132506252353741) (lf 132506252353741)) (node (lf 3187075) (lf 101166210138144) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 1573050) (lf 1302673) (lf 1302673)) (node (lf 100617327796375) (lf 1035927976699183158) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1130493676758532122) (lf 53332287348821) (lf 53332287348821)) (lf 3244337)) (node (node (lf 100615985488019) (lf 10469851176) (lf 100615985488019) (lf 100615985488019)) (node (lf 55530505150469) (lf 126456722931802) (lf 55530505150469) (lf 55530505150469)) (node (lf 6778806307) (lf 1103496269055787046) (lf 6778806307) (lf 6778806307)) (lf 3211631)) (node (node (lf 1351717) (lf 100067101294632) (lf 1351717) (lf 1351717)) (node (lf 113263389532298) (lf 1026938369899003990) (lf 113263389532298) (lf 113263389532298)) (node (lf 843823) (lf 1103500669249847366) (lf 843823) (lf 843823)) (lf 100059182333963))) (node (node (node (lf 581639) (lf 1117015862219309152) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 112161729495116) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 134702523580428) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 972878685588357156) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 1572970) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 1035940076964331596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570708) (lf 134701985955872) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 711654513434574986) (lf 918834390011314230) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289221) (lf 7896161338824648720460) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 134702523875376) (lf 195719848296484) (lf 195719848296484)) (lf 3473785)) (node (node (lf 30239724216359) (lf 112162668904488) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 1080990361923141722) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 7969741112153366380552) (lf 2007267) (lf 2007267)) (lf 11543461895)))) (node (node (node (node (lf 286739) (lf 12483117063) (lf 286739) (lf 286739)) (node (lf 1333088032240467976) (lf 116555346772008) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 647243) (lf 1130480481410842632) (lf 647243) (lf 647243)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 1409064) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880016) (lf 136350985551962) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761367) (lf 134702523645972) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 909834889216999492) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299262110) (lf 125356808683620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087583) (lf 138001058660388) (lf 6376087583) (lf 6376087583)) (lf 3391829)) (node (node (lf 4228112407) (lf 125357211746404) (lf 4228112407) (lf 4228112407)) (node (lf 1712327) (lf 8412679184486756958292) (lf 1712327) (lf 1712327)) (node (lf 1974501) (lf 134703731900490) (lf 1974501) (lf 1974501)) (lf 1572871))) (node (node (node (lf 1335443) (lf 963886877818667092) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 102266796605494) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540220432) (lf 134702523547656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16711884985) (lf 7969885233938512265236) (lf 16711884985) (lf 16711884985))) (node (node (lf 139271) (lf 13691617356) (lf 139271) (lf 139271)) (node (lf 34638307581975) (lf 1035930181091246134) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 138001058545686) (lf 122609976631447) (lf 122609976631447)) (lf 3260711)) (node (node (lf 954848892909928580) (lf 15301689444) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1035944475413495892) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 1103478676869480486) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490145)) (node (node (lf 2885984291) (lf 131951865233498) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 7584178255) (lf 1130522266477199422) (lf 7584178255) (lf 7584178255)) (lf 16644104312))) (node (node (node (lf 11074084997) (lf 7114276871) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 125356809224292) (lf 3288719399) (lf 3288719399)) (node (lf 15101206673) (lf 1130485979237498892) (lf 15101206673) (lf 15101206673)) (node (lf 3252619) (lf 972885277557686304) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 15033909344) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 8855446061760190873654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346977364) (lf 134702523695130) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3359031)) (node (node (lf 819742003734659206) (lf 12886311068) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11953940561512599404548) (lf 1035951072483262560) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181459491) (lf 1130525563401519142) (lf 7181459491) (lf 7181459491)) (lf 3441009)) (node (node (lf 6778298373) (lf 116559775957032) (lf 6778298373) (lf 6778298373)) (node (lf 44535388921925) (lf 8855473100950141190230) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723467824) (lf 1103500669518282826) (lf 202317723467824) (lf 202317723467824)) (lf 112155286634507))) (node (node (node (lf 1630343) (lf 131948912394247) (lf 1630343) (lf 1630343)) (node (lf 1450033) (lf 963886880033259604) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 828755801064947750) (lf 3260685) (lf 3260685))) (node (node (lf 5435957257) (lf 123158993305676) (lf 5435957257) (lf 5435957257)) (node (lf 1126002723126591642) (lf 116560715661396) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224209946) (lf 134702925594656) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293511)) (node (node (lf 86322065875085) (lf 1080963976596946998) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103489672657010736) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 88858040197222780681601030) (lf 126456320278568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 8486529217773582450784) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 972878683709308936) (lf 2023651) (lf 2023651)) (lf 123156845821963)))) (node (node (node (node (lf 1106053) (lf 112163071557639) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1035945568885194792) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448523) (lf 1130485978969063432) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 828753600296828940) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 14227767336) (lf 95118293082253) (lf 95118293082253)) (node (lf 417827) (lf 1117015864433901664) (lf 417827) (lf 417827)) (node (lf 47834326425623) (lf 1103496267847827476) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 999907981276201030) (lf 3195163) (lf 3195163))) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272048) (lf 1117019163908309094) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926440472734) (lf 1130511269615927332) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359063)) (node (node (lf 12819095707) (lf 136352328024184) (lf 12819095707) (lf 12819095707)) (node (lf 1630345) (lf 8412724220483030745172) (lf 1630345) (lf 1630345)) (node (lf 7181459531) (lf 134704671424600) (lf 7181459531) (lf 7181459531)) (lf 14362402902))) (node (node (node (lf 1089541) (lf 116555346771979) (lf 1089541) (lf 1089541)) (node (lf 130303739125901) (lf 963870387358842934) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 1103489669972656136) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 828753600967917590) (lf 2056413) (lf 2056413))) (node (node (lf 385035) (lf 15033794656) (lf 385035) (lf 385035)) (node (lf 101717107957927) (lf 1035933479626129462) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 1103490770423824406) (lf 135804653068439) (lf 135804653068439)) (lf 3162411)) (node (node (lf 116558702747780) (lf 131956831289446) (lf 116558702747780) (lf 116558702747780)) (node (lf 14161633475) (lf 1008923977160851542) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095064) (lf 1103486373450989606) (lf 123709958095064) (lf 123709958095064)) (lf 3424613)) (node (node (lf 12013838499) (lf 1035953269090599012) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1080981565830021206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925775) (lf 1103492972534120516) (lf 925775) (lf 925775)) (lf 12886179847))) (node (node (node (lf 13221601413) (lf 136348502523994) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 112163072344140) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1103472078054785036) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 6494019616045590200356) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 16107651184) (lf 1695879) (lf 1695879)) (node (lf 9076653868811560468630) (lf 117660630597718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 1130512368456482842) (lf 14564384981) (lf 14564384981)) (lf 3277119)) (node (node (lf 1269787) (lf 11544002650) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 1080989267780304996) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 138001058709546) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 94569074278532) (lf 125355869110312) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1026943867054456922) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 1130525566220091472) (lf 974947) (lf 974947)) (lf 9329000488))) (node (node (node (lf 9740061023700435124228) (lf 12215091254) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1369155862660497424) (lf 1035944474071318612) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1531272257522516036) (lf 1130517865075179532) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211535) (lf 882806693175001126) (lf 3211535) (lf 3211535))) (node (node (lf 9731940489) (lf 131955086458956) (lf 9731940489) (lf 9731940489)) (node (lf 4228309023) (lf 1080981570796257366) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 134703462531104) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 120956816408724) (lf 12483526746) (lf 120956816408724) (lf 120956816408724)) (node (lf 12027736550504854511622) (lf 963882477557563468) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007367) (lf 1103492971191943216) (lf 15504007367) (lf 15504007367)) (lf 3506559)) (node (node (lf 100617059360931) (lf 116561118134312) (lf 100617059360931) (lf 100617059360931)) (node (lf 8117504253868195217548) (lf 1035951066711900256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056403) (lf 5682263784414951669772) (lf 2056403) (lf 2056403)) (lf 11543592971))))) (node (node (node (node (node (lf 286725) (lf 100064618692662) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 136352327729192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1080989262411546724) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 6493920523659648335884) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 221195) (lf 1278042) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 1008923975818674262) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 134700106776596) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 999900283486847014) (lf 3178773) (lf 3178773))) (node (node (lf 14027202705) (lf 125358553464916) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372719) (lf 12483117146) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008927826794610844) (lf 138003608223776) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490125)) (node (node (lf 2214846491) (lf 131953878859888) (lf 2214846491) (lf 2214846491)) (node (lf 15503909063) (lf 9150593979034708475980) (lf 15503909063) (lf 15503909063)) (node (lf 1108012517094375590) (lf 1103503966308384816) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 327691))) (node (node (node (lf 1138823) (lf 126456723202150) (lf 1138823) (lf 1138823)) (node (lf 102816082649251) (lf 1035951066443415592) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 1130493675550572552) (lf 14966972615) (lf 14966972615)) (node (lf 16577650871) (lf 936849886958714892) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552835717) (lf 15435874344) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 1080990365949755494) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1130493676490096662) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244321) (lf 8191327254005001420868) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 16107044954) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 1035940077366984780) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1103496268921569316) (lf 1843297) (lf 1843297)) (lf 3359067)) (node (node (lf 999903581552459926) (lf 1080980469271363668) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14564237449) (lf 1026937270387376212) (lf 14564237449) (lf 14564237449)) (node (lf 16175177901) (lf 1130511271360757822) (lf 16175177901) (lf 16175177901)) (lf 15436144742))) (node (node (node (lf 1409392645) (lf 1008923973604081750) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 1080963977670688822) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206733) (lf 1103496267042521096) (lf 15101206733) (lf 15101206733)) (node (lf 778303) (lf 8191327228716233981974) (lf 778303) (lf 778303))) (node (node (lf 81605370723245044590002182) (lf 16644407416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669479) (lf 8486457137089800208438) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 1103500666028621846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326251)) (node (node (lf 10256777044238822162438) (lf 11544002600) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55531042021443) (lf 1117010368217940054) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (lf 3441003)) (node (node (lf 12013887651) (lf 131951865233514) (lf 12013887651) (lf 12013887651)) (node (lf 113263389532354) (lf 8855446079352376918102) (lf 113263389532354) (lf 113263389532354)) (node (lf 876623) (lf 1130514570432561222) (lf 876623) (lf 876623)) (lf 126454307315814))) (node (node (node (lf 73735) (lf 1080987064931844192) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 12886311018) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130496974353940492) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 7969786163542802956324) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 15033958496) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 12886425706) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272277) (lf 137999715434528) (lf 15101272277) (lf 15101272277)) (lf 3227973)) (node (node (lf 87421711769747) (lf 131952939335792) (lf 87421711769747) (lf 87421711769747)) (node (lf 14295801989) (lf 131954281152618) (lf 14295801989) (lf 14295801989)) (node (lf 195719848542244) (lf 1130514568553513002) (lf 195719848542244) (lf 195719848542244)) (lf 3408249)) (node (node (lf 125355869642884) (lf 105565330522152) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323595) (lf 125351439925338) (lf 130306155323595) (lf 130306155323595)) (node (lf 1666396739890462770) (lf 828752500516749320) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 116559775956999)))) (node (node (node (node (lf 155659) (lf 125356808634379) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 963886874261880872) (lf 26940786663433) (lf 26940786663433)) (node (lf 663631) (lf 9150666050922397696102) (lf 663631) (lf 663631)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1278058) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 126455380754522) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 1130494775867523092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162391) (lf 7969903260431649685546) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 136353669906516) (lf 1812111379) (lf 1812111379)) (node (lf 7084410014100092207262) (lf 123157785428064) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338135) (lf 1103478676735262756) (lf 6510338135) (lf 6510338135)) (lf 3260753)) (node (node (lf 2080595991) (lf 117660630351958) (lf 2080595991) (lf 2080595991)) (node (lf 1630405) (lf 8855473095452583051340) (lf 1630405) (lf 1630405)) (node (lf 16712081639) (lf 134703329247300) (lf 16712081639) (lf 16712081639)) (lf 12214919222))) (node (node (node (lf 1204363) (lf 131954281152523) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 126450951569448) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192781) (lf 1130496974085505032) (lf 62128917192781) (lf 62128917192781)) (node (lf 25233924214) (lf 936830091722489876) (lf 25233924214) (lf 25233924214))) (node (node (lf 7527046280383705464964) (lf 12215222326) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328146415636) (lf 1117024660526923888) (lf 169328146415636) (lf 169328146415636)) (node (lf 119311441649815) (lf 1103478675795738646) (lf 119311441649815) (lf 119311441649815)) (lf 3309861)) (node (node (lf 117108525670547) (lf 15033253984) (lf 117108525670547) (lf 117108525670547)) (node (lf 13356277955) (lf 116561118183508) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 1130525563267301412) (lf 53332287299617) (lf 53332287299617)) (lf 3490139)) (node (node (lf 1297089471455674384) (lf 123155772080218) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1712265) (lf 8855473099850629562452) (lf 1712265) (lf 1712265)) (node (lf 1080994217999302828) (lf 1103496270666399806) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1138794))) (node (node (node (lf 4630814725) (lf 1080981567373705302) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693858444) (lf 117660227829846) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 1103463281961631756) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 936839987327189024) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 14228602964) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 1080963973643976758) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1130494776270176282) (lf 66526426882133) (lf 66526426882133)) (lf 3309873)) (node (node (lf 118208171532435) (lf 131951865233448) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042021381) (lf 12885770330) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 1130517866820010022) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 2751766563) (lf 12483657768) (lf 2751766563) (lf 2751766563)) (node (lf 112163810721930) (lf 8855464093750886432854) (lf 112163810721930) (lf 112163810721930)) (node (lf 13503521123394619293742) (lf 1130525565549002822) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 12483387432))) (node (node (node (lf 1122439) (lf 125351439925259) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 1008918478260535372) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130507969470382092) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 999900283352629284) (lf 3178765) (lf 3178765))) (node (node (lf 5435957261) (lf 16107700336) (lf 5435957261) (lf 5435957261)) (node (lf 1126004372998078634) (lf 112162669150284) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909840411) (lf 138000520839200) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 837756402579759242) (lf 100066027847734) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907840311429) (lf 8265096220299510841420) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 138001058758704) (lf 15369789605) (lf 15369789605)) (lf 3506553)) (node (node (lf 56628003282983) (lf 116560715481128) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849485) (lf 131948912394330) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007251) (lf 7453250292487068925960) (lf 2007251) (lf 2007251)) (lf 11543830618)))) (node (node (node (node (lf 548883) (lf 12483117067) (lf 548883) (lf 548883)) (node (lf 1333091880732491784) (lf 1080980466318344232) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6375989319) (lf 1103463281693196296) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 1206973497100812292) (lf 1523752) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1080969475564863632) (lf 1026943871886327904) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775721031) (lf 1130507970007253012) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 936856486981271620) (lf 3293463) (lf 3293463))) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 1080989267377651812) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 1103486373316771876) (lf 123710025162959) (lf 123710025162959)) (lf 3424597)) (node (node (lf 6375596055) (lf 126456723374182) (lf 6375596055) (lf 6375596055)) (node (lf 14027382921) (lf 9150548947436481200212) (lf 14027382921) (lf 14027382921)) (node (lf 2040037) (lf 138002266783818) (lf 2040037) (lf 2040037)) (lf 1572999))) (node (node (node (lf 1597587) (lf 1008922874092453972) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 105565331488822) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461298487312) (lf 138001058430984) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1121531563521802424) (lf 7674755343157132083220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 253969) (lf 14228488276) (lf 253969) (lf 253969)) (node (lf 65425170161703) (lf 102266796064822) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 1103486372377247766) (lf 118211661586583) (lf 118211661586583)) (lf 3309863)) (node (node (lf 116558702747794) (lf 131956697071716) (lf 116558702747794) (lf 116558702747794)) (node (lf 13624729795) (lf 116561118314580) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212113) (lf 1130500274633703462) (lf 123710025212113) (lf 123710025212113)) (lf 3514795)) (node (node (lf 2886000675) (lf 1035951070067343456) (lf 2886000675) (lf 2886000675)) (node (lf 50032947060803) (lf 1026938369496268886) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584178223) (lf 1130525565012131902) (lf 7584178223) (lf 7584178223)) (lf 16643981323))) (node (node (node (lf 13221568645) (lf 9060565082) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 126456320852070) (lf 4228259887) (lf 4228259887)) (node (lf 16174948497) (lf 1130488178260787212) (lf 16174948497) (lf 16174948497)) (node (lf 3260675) (lf 999906875724562464) (lf 3260675) (lf 3260675))) (node (node (lf 1695883) (lf 15302344804) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 1035927976967716918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248486510676) (lf 138001058578458) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3162431)) (node (node (lf 963857191810515078) (lf 112161730035788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14295802051) (lf 123158188081248) (lf 14295802051) (lf 14295802051)) (node (lf 15504023779) (lf 1103478677137915946) (lf 15504023779) (lf 15504023779)) (lf 3457393)) (node (node (lf 10773348921001831055364) (lf 117659287601192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 1080981565830152278) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177905) (lf 1130522267282505802) (lf 16175177905) (lf 16175177905)) (lf 116553870016523))) (node (node (node (lf 1122313) (lf 131948912394251) (lf 1122313) (lf 1122313)) (node (lf 62125695688745) (lf 116559776006228) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972369429) (lf 1103492968776024076) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293453) (lf 828759099599880230) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 125358016593996) (lf 3288604689) (lf 3288604689)) (node (lf 9224227823600260169882) (lf 1080980471284629588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558295504352788506) (lf 138001460477984) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342663)) (node (node (lf 121506572230805) (lf 12886425756) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 9150539935839179931724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913024071) (lf 1130511270421233712) (lf 6913024071) (lf 6913024071)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 12483117096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1026943867457142880) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 8191246156226359771144) (lf 2023635) (lf 2023635)) (lf 125355869397092)))) (node (node (node (node (lf 1138821) (lf 117660630179926) (lf 1138821) (lf 1138821)) (node (lf 1342130966160039946) (lf 1117010363385823272) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14027448519) (lf 1130488177992351752) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 7453250294686092181516) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479126669) (lf 14362001448) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 1035953270164340836) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 1130488178931875862) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 936859785516154954) (lf 3244315) (lf 3244315))) (node (node (lf 12013723795) (lf 15033172058) (lf 12013723795) (lf 12013723795)) (node (lf 106115624272048) (lf 131953878499434) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269340830) (lf 1103490771363348516) (lf 123160269340830) (lf 123160269340830)) (lf 3178841)) (node (node (lf 14966579355) (lf 1035940074951065676) (lf 14966579355) (lf 14966579355)) (node (lf 14564335813) (lf 8486511196778003169364) (lf 14564335813) (lf 14564335813)) (node (lf 7181262891) (lf 138003206307928) (lf 7181262891) (lf 7181262891)) (lf 1106010))) (node (node (node (lf 872488965) (lf 1080980466318344203) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 100067101589558) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595533) (lf 1130511267736879112) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007277) (lf 8191102048734865047574) (lf 2007277) (lf 2007277))) (node (node (lf 647179) (lf 15302230116) (lf 647179) (lf 647179)) (node (lf 101717107957911) (lf 1080969475899916342) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 1130512368188047382) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195179)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1026938375670366294) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095056) (lf 1130507971215212582) (lf 123709958095056) (lf 123709958095056)) (lf 3457381)) (node (node (lf 15235063971) (lf 125354795417700) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 1117010363385856086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925743) (lf 1130514570298343492) (lf 925743) (lf 925743)) (lf 12886179851))) (node (node (node (lf 11074183301) (lf 1026943869403299936) (lf 11074183301) (lf 11074183301)) (node (lf 385067) (lf 12886311002) (lf 385067) (lf 385067)) (node (lf 5839167571) (lf 1130493675819008012) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935))) (node (node (lf 1433759) (lf 16644522104) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 12886425690) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043093) (lf 1130514567479771162) (lf 136903762043093) (lf 136903762043093)) (lf 3309887)) (node (node (lf 1270031589404983306) (lf 123156846313568) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14295867589) (lf 1117018064799334500) (lf 14295867589) (lf 14295867589)) (node (lf 15504007331) (lf 1130507971483648042) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 125355869642914) (lf 126455380754472) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1035951066443415642) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 1103503968992739416) (lf 974931) (lf 974931)) (lf 12483657867))) (node (node (node (lf 1188972292932182022) (lf 1523868) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 11216124826914795094032) (lf 116559776137300) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1531272257522515988) (lf 1103500665357533196) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244303) (lf 891813892429758502) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 136353133035596) (lf 11879456909) (lf 11879456909)) (node (lf 1432179319744348190) (lf 1117010367815286870) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15101304989) (lf 138001997414432) (lf 15101304989) (lf 15101304989)) (lf 3260747)) (node (node (lf 120956816408716) (lf 123157785837664) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768159698950) (lf 9150548943038434689100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 1130514568956166192) (lf 15504007335) (lf 15504007335)) (lf 1105931)) (node (node (lf 127005875298467) (lf 117660629778472) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707800064226900869260) (lf 8855473106447699329120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056371) (lf 666609712812425228) (lf 2056371) (lf 2056371)) (lf 131952938975243))))) (node (node (node (node (node (lf 548869) (lf 100062672109579) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 112156226453544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465227) (lf 9150666049822886068324) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053))) (node (node (lf 352267) (lf 15033663584) (lf 352267) (lf 352267)) (node (lf 132504104607917) (lf 117659287765078) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 137998641659924) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 8191246172719034187814) (lf 3195157) (lf 3195157))) (node (node (lf 936845489248239752) (lf 126458065109076) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691372703) (lf 131953878499418) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 2214846487) (lf 136351925371000) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 1026932872340865100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175128805) (lf 1130525564072607792) (lf 16175128805) (lf 16175128805)) (lf 1138728))) (node (node (node (lf 1204359) (lf 12886007914) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 123152416636968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999913480378728646) (lf 1103473177297993736) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1117028512710705334) (lf 972878683977744396) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 112711552966797) (lf 868392) (lf 112711552966797) (lf 112711552966797)) (node (lf 417829) (lf 1117019162968784998) (lf 417829) (lf 417829)) (node (lf 122610110881991) (lf 1103473178237517846) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277089) (lf 8191291226307494019142) (lf 3277089) (lf 3277089))) (node (node (lf 5704425491) (lf 16643981402) (lf 5704425491) (lf 5704425491)) (node (lf 4765294659) (lf 112163071803468) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1130517866685792292) (lf 53332690018385) (lf 53332690018385)) (lf 3391835)) (node (node (lf 158331889238032) (lf 117658213892182) (lf 158331889238032) (lf 158331889238032)) (node (lf 1613961) (lf 8855464092651374805076) (lf 1613961) (lf 1613961)) (node (lf 15906676941) (lf 1103490773108179006) (lf 15906676941) (lf 15906676941)) (lf 15435874315))) (node (node (node (lf 2483134469) (lf 1035945568885194763) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907620) (lf 1116992774689718326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948557) (lf 1130517864806744072) (lf 16174948557) (lf 16174948557)) (node (lf 210014640521278) (lf 828753601236353050) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1187979) (lf 12886392886) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 8855392018564662329398) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 1130525562327777302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178801)) (node (node (lf 10256777044239291965446) (lf 12886179880) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55531042086981) (lf 123158187999322) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 1103492970520854566) (lf 7181475939) (lf 7181475939)) (lf 3457387)) (node (node (lf 15235113123) (lf 136349911810154) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 9150593984532266614870) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876591) (lf 1103496271203270726) (lf 876591) (lf 876591)) (lf 10469851143))) (node (node (node (lf 188423) (lf 1080987063388209163) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 131954281644144) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1103478675124649996) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 882806693040783396) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 15302393956) (lf 1140957193) (lf 1140957193)) (node (lf 16644571321) (lf 131954281758832) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 137999849668640) (lf 16711885013) (lf 16711885013)) (lf 3260741)) (node (node (lf 102815008792731) (lf 136350985846904) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369543813) (lf 136352327729258) (lf 15369543813) (lf 15369543813)) (node (lf 1603336999258325028) (lf 1130517867088445482) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424633)) (node (node (lf 1368103) (lf 1008906378532012072) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 1080989262411497562) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 7969732104954111623176) (lf 2023669) (lf 2023669)) (lf 116559775957003)))) (node (node (node (node (lf 286731) (lf 126456320278535) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 116554273030184) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302214727) (lf 1117024657037197418) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 7453151215494289850380) (lf 991351) (lf 991351))) (node (node (lf 1400971) (lf 16107405424) (lf 1400971) (lf 1400971)) (node (lf 1080969475564880044) (lf 11543593050) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 1130496974890811412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 8191264189316566958122) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 14362034262) (lf 1812127763) (lf 1812127763)) (node (lf 864796144299327662) (lf 1080987068354396256) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690001951) (lf 1130500274499485732) (lf 53332690001951) (lf 53332690001951)) (lf 3342673)) (node (node (lf 4228112411) (lf 12886179930) (lf 4228112411) (lf 4228112411)) (node (lf 13356277897) (lf 1080976068272013388) (lf 13356277897) (lf 13356277897)) (node (lf 1974503) (lf 134703463465030) (lf 1974503) (lf 1974503)) (lf 1523847))) (node (node (node (lf 1335435) (lf 1026932871938015243) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 1080990361923141672) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 1103478674856214536) (lf 62128917192721) (lf 62128917192721)) (node (lf 206716307161176) (lf 999880487445200916) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046286980775231620) (lf 1523884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499191) (lf 105565600006198) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130500273559961622) (lf 135804250415255) (lf 135804250415255)) (lf 3162407)) (node (node (lf 117108525670533) (lf 131956428636256) (lf 117108525670533) (lf 117108525670533)) (node (lf 13624713411) (lf 1008922877649223764) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 1103475378334548006) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3318163)) (node (node (lf 1335331) (lf 126454307012698) (lf 1335331) (lf 1335331)) (node (lf 1777801) (lf 1080980466318524500) (lf 1777801) (lf 1777801)) (node (lf 7584178279) (lf 1130517868430622782) (lf 7584178279) (lf 7584178279)) (lf 16107233392))) (node (node (node (lf 9463472261) (lf 1117010364661170262) (lf 9463472261) (lf 9463472261)) (node (lf 1433647) (lf 12483657818) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1130484879725854732) (lf 132505178579089) (lf 132505178579089)) (node (lf 3219847) (lf 118759604551712) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 14362820694) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 8486511180285328752694) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (lf 3326257)) (node (node (lf 118209782145171) (lf 100067102130230) (lf 118209782145171) (lf 118209782145171)) (node (lf 11953940565911115702338) (lf 131954281152602) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6913024067) (lf 1103500667102363686) (lf 6913024067) (lf 6913024067)) (lf 3309935)) (node (node (lf 6778298403) (lf 12886310952) (lf 6778298403) (lf 6778298403)) (node (lf 113263322349706) (lf 9150611998930776129622) (lf 113263322349706) (lf 113263322349706)) (node (lf 1974385) (lf 1103496271471706186) (lf 1974385) (lf 1974385)) (lf 12886007848))) (node (node (node (lf 1237127) (lf 1080989262411497483) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 112161729626188) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1103489670241091596) (lf 14430134467) (lf 14430134467)) (node (lf 3195149) (lf 7969930278730879074340) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 16644571256) (lf 2214731785) (lf 2214731785)) (node (lf 1126004372998078618) (lf 1080976073238118476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154224275530) (lf 16443179040) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227975)) (node (node (lf 837755303000948874) (lf 1035927980323160118) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125908377182341) (lf 8412670172889455689804) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 1103486374122078256) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 56628540153895) (lf 123157785346088) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 136347495776346) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007219) (lf 828759097586614280) (lf 2007219) (lf 2007219)) (lf 11543461899)))) (node (node (node (node (lf 548899) (lf 12483387498) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1117009263874179112) (lf 1400875) (lf 1400875)) (node (lf 647239) (lf 1130484879457419272) (lf 647239) (lf 647239)) (node (lf 974935) (lf 6272631652368769122316) (lf 974935) (lf 974935))) (node (node (lf 9887797105876965343236) (lf 1572904) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1035951071141085280) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1103490770289606676) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 972885284000301124) (lf 3326231) (lf 3326231))) (node (node (lf 12013707411) (lf 14362165334) (lf 12013707411) (lf 12013707411)) (node (lf 860289795624386718) (lf 126456320311398) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 1130507971080994852) (lf 123710025162911) (lf 123710025162911)) (lf 3473749)) (node (node (lf 6375858207) (lf 12886179946) (lf 6375858207) (lf 6375858207)) (node (lf 1777863) (lf 1080980466318393428) (lf 1777863) (lf 1777863)) (node (lf 2040049) (lf 134704134553680) (lf 2040049) (lf 2040049)) (lf 13691314252))) (node (node (node (lf 1597603) (lf 1026937269984591883) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 918834391085056054) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716473473078771728) (lf 1103486371437723656) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2056379) (lf 7969903248337021779988) (lf 2056379) (lf 2056379))) (node (node (lf 385041) (lf 14362706006) (lf 385041) (lf 385041)) (node (lf 11437512784544503578662) (lf 1080966177365033014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068487) (lf 1130507970141470742) (lf 135804653068487) (lf 135804653068487)) (lf 3326247)) (node (node (lf 116558232961156) (lf 136354743648356) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161600707) (lf 1080980471687282772) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 134702523793446) (lf 123710025179345) (lf 123710025179345)) (lf 3375461)) (node (node (lf 11208532131) (lf 123155772162144) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1035945568885227606) (lf 58829979623499) (lf 58829979623499)) (node (lf 925799) (lf 1103490773510832196) (lf 925799) (lf 925799)) (lf 12483526791))) (node (node (node (lf 10000375941) (lf 7114276875) (lf 10000375941) (lf 10000375941)) (node (lf 401455) (lf 12483657834) (lf 401455) (lf 401455)) (node (lf 132506252353681) (lf 134699569905676) (lf 132506252353681) (lf 132506252353681)) (node (lf 3285391) (lf 828753601907441700) (lf 3285391) (lf 3285391))) (node (node (lf 1302663) (lf 15436562534) (lf 1302663) (lf 1302663)) (node (lf 9076626847213796245654) (lf 8855473083357955145782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549304248956297302) (lf 1130507970409906202) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3211583)) (node (node (lf 963870386419851398) (lf 116559776546900) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15369543875) (lf 1117015865776078944) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 1130500274902138922) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 125905692565667) (lf 11543461928) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1117010363385987158) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174948529) (lf 1130525565817438282) (lf 16174948529) (lf 16174948529)) (lf 123154362794024))) (node (node (node (lf 9740061023700435124228) (lf 1277992) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1369121227842846736) (lf 1008922876307046484) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 46734814781461) (lf 1130514566540247052) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326221) (lf 7969786164642314584102) (lf 3326221) (lf 3326221))) (node (node (lf 5436088337) (lf 126457528238156) (lf 5436088337) (lf 5436088337)) (node (lf 1564735) (lf 1117009268303659092) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 134703328296992) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162443)) (node (node (lf 121506572181645) (lf 116560716070996) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 8265105227498765598796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798663) (lf 1103490772168654896) (lf 7986798663) (lf 7986798663)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 131953878499368) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 8855464099248444571744) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 8191327221019652587528) (lf 2023603) (lf 2023603)) (lf 125355869110283)))) (node (node (node (node (lf 1204357) (lf 125357211287559) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 125351037190184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966989007) (lf 134699301470216) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 7453277316283856453644) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552868493) (lf 737320) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 1080989266438127716) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 134700240994326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277083) (lf 972888582535184458) (lf 3277083) (lf 3277083))) (node (node (lf 14161207443) (lf 15301640282) (lf 14161207443) (lf 14161207443)) (node (lf 12953567416) (lf 136351925076074) (lf 12953567416) (lf 12953567416)) (node (lf 123160269275294) (lf 1130512369127571492) (lf 123160269275294) (lf 123160269275294)) (lf 3227993)) (node (node (lf 12819095703) (lf 112160655884364) (lf 12819095703) (lf 12819095703)) (node (lf 1712325) (lf 1008922871877861460) (lf 1712325) (lf 1712325)) (node (lf 1630361895557480490) (lf 134705074077790) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 15033491552))) (node (node (node (lf 1409359877) (lf 1117009265149542484) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 1008906383632629814) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206735) (lf 1103490769484300296) (lf 15101206735) (lf 15101206735)) (node (lf 2007261) (lf 972878684648833046) (lf 2007261) (lf 2007261))) (node (node (lf 385055) (lf 15436447846) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 8486421108292781178934) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 1130514567211335702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244331)) (node (node (lf 47830836371475) (lf 16107044970) (lf 47830836371475) (lf 47830836371475)) (node (lf 8338874188302428700867) (lf 1035945574925123670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958062288) (lf 1103489671985922086) (lf 123709958062288) (lf 123709958062288)) (lf 3506533)) (node (node (lf 11476983971) (lf 1080989265364385892) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 8412724221582542372950) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 876647) (lf 1103496271069052996) (lf 876647) (lf 876647)) (lf 112160656121932))) (node (node (node (lf 13221666949) (lf 1035951068658057312) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 123158188621920) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1103473177566429196) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 7453250307880231714852) (lf 3482023) (lf 3482023))) (node (node (lf 1695903) (lf 14228652116) (lf 1695903) (lf 1695903)) (node (lf 12886417590) (lf 123158188736608) (lf 12886417590) (lf 12886417590)) (node (lf 15101272279) (lf 1130517866014703642) (lf 15101272279) (lf 15101272279)) (lf 3350935)) (node (node (lf 10404368998033136959498) (lf 125355869569124) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369609413) (lf 126456722964582) (lf 15369609413) (lf 15369609413)) (node (lf 1035953273856082082) (lf 1103489672254357546) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506547)) (node (node (lf 1026915284114751620) (lf 11543593000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920055308) (lf 123152416637018) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 5460866824533992112136) (lf 811091) (lf 811091)) (lf 12886310923))) (node (node (node (lf 79174032212100) (lf 1573020) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751783085) (lf 1080980470345105492) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 1103503963892465676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 909828290939273254) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 117661971955796) (lf 14026940557) (lf 14026940557)) (node (lf 106115691405495) (lf 123157785346138) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 138002265882656) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 990878240020267148) (lf 125356809093220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503777987) (lf 1035940071327088716) (lf 15503777987) (lf 15503777987)) (node (lf 16577781959) (lf 1103496269726875696) (lf 16577781959) (lf 16577781959)) (lf 1278087)) (node (node (lf 819750800901554310) (lf 123158187999272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854109071898132620) (lf 1080987063388291168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 6051198665889813790732) (lf 1859795) (lf 1859795)) (lf 1026920779659116598))))))
set_option maxRecDepth 524288 in
private def p36655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43644d6d80163e046b64fa380a201fa7c5c0911f07106c0714f819ece079413780710c7618dc15f8f23062e07fc06880df0306068c0cd8021006e06bc0db817d079e3e047c18cd11b0e3e8c6be4f8380ce3e947c480671a463e2c7c14fa58c7605f46678d651ad23e8e276895a9f03067c06881e51f0232aa7d0cf9f01893e6e7cd80c49eff1d843484b6196ca16fc5b04cb384ae32cc6788cd500ce043c07a81411efe3e7e3488f9d8ec219f27cdc67f1edf15fc0a0400b84de002c0db805900e23dba7b6c1b71ed93e6606285d11f2f1a047cac27b0d9b196c3664f93800e0dda7c3c59d197d3df60428087199d3dce07c80f1188d0efe02c81da801709bc31b800b1ee502ce3b7868c8017002c137808b1efa01c406581830346067c0cd83bf010e09747c980b303fe0afc79b8f869f27343c6528ccb19ca34b407a84191e9d02ce137808b1efa002c1df825d010e067c0d18183019602cc6768caf1b0e10647c78c311f23013c7c84f4f80ce3d3a7c8c07100fd3e3e033804101de3d7e03b8f27818a1fae7938660816709bc0458f7d00160efc0d9819b033e068c0c180df0c72091c03887eb1ebe022c05980f501f23e246808f3b19fd3e1624e81489ebf09740438f5f0d8e192c33c8f7f99663684033841901893d7e12e808b04f217446598d9900ce3e2479d8d949e3b09bc03887eb857e07fa1dfc26f00e207fc15f8d5a801718e4137808b1efa091c0108033006e3d243f58f1d0196037c0c181a3015a0f3c1e8800b033e3dfa005c0331e9206bc010863904de3df41238071010e09747c2806700163e2c6688d871afa043c20c84ed0b3a0efc7af815e9f1b1d3434f4f8b841e3e2403f8c429f13097404384130b3a2a3c10d86bd0c9e19ec06280f5199213b4682400b9a1e332c6728d2d1a46043c07a800a9e3b09bc0388637062e0afc78e807f1a263e1e6b6820f18693e1631c826f1efa091c31b8f81062e0afc1668cb29f0300cc7a4803701be068c0cf83cf193a32fc663859d09da2a3a7bfcf7f19551fae31c826f01163df412387eb03fa277278ec63701963c724eec9df0b7e27723f5c0331e9200dc010863904de022c7be82470c6e3c8c18b80ad01be060c0d1819f07a20f3c7c08caf195632846638c9d197e095c04380f5083213b43f58f2a9f0318e412380671efe3e047c1c25d010e35f467f8dd701ea10647954f818b3a277a7bfcce91aae333c6b48d6501ea095c042810f00171064276800a9efb18dc0df822e9ef707445df4f798c6e0c6415f830e9eef0abc76e4f7584a601a47954f73862e0c4c15f83229e833d043574f71831a05027b7c2011edb162c0f04edd84ee3b740f94f6b8ede1aba7b4c7710d353d9e31c863704920934047826d1ec53d961268f63837208ba7b0c76f0dd51bf6204806b0322031433c867d0c96194c38386ef086214241ba46578ee219ea005c15f0d361a7c32786570cf61bf4062800b07753d7e34f874d0df93d7635081a89e9b043c0338f4c9eb703d47ab4f1f8c6e3c7a7acc0e3080a3d5e0d38f55818a3c9c3504f538c6e05b6046816c9ea30c5c13483229e4b17f42f8806f00e20b5c7924f4f821e03147a6c6790cf619f4325864f0ca61a8434d86910352057c28481429e9703ec03f4f4983363c527a3c6930e9a1aca7a2c14100ee3d0e3468f418ede198279fc6a30d0f1dc43434f3d8eee1d620f2c637011e079279dc3e707953b4e0488ed29e73196c35a4f37809e01fa3a1c7730e853cd616081529e671ad4062865b0d013cb631b8f2c83cb09b411541dd83ba00840f24f31811a3cb2797c1b503e53cb608d81709e5709dc794c0c50d8e3c9e3b786789e4b18dc06b80d9062d3c8e31b80cb019a0c5a790c07104de1d560db81fe8cbf197c3aa4f1f819a040478ec32306253c6e31c85f90bd2014c02a85709e33008c01b81da9e2f18ec2fd85e906c6122278ac6371e2702340b843118c1e18b2187c31101ba0c3a788c60b06ba13fc2444f0f8382070c3024f0d8c1e191a368c7730da13c2e30f860705ba18d2784c60f0c5d3c1e0de80389e0b186432346d38eee1b4a781c45f08f93c0614c81ef056d1d763ae85e48e2b1da438a4eff8e221c963bb87249dfb1c943bb87628e371ddc38d4efb8c6e0bbc17882a304513be6145828301c53bde01980350abd3bd613582289de718ac778c52f1ddf1d9c3b487309ddb117423d41bb837606e41794eeb85de0bcc04781b904da08a2774c4b90962048a773c06d020201fa772c11702610f1e19a83c69dc702442108335079d3b8608981309dbf04c401981e09dbb1abc3b786c685e718dc1794edb8972146a36ac76f0da93b66378857f8e9a1a4a2bdc57b0afe181276bc0d501b600e20dec1bb037a181276ac09118963b4e21183ce9da313ec1ff4ecf880e10d2766c06d00fd04ce08981329d9713ec2014ec988623b1e37584c58ede1c1a1e3c09108420f1a25fc4c50bea12fa762c63b0a8114d629a86429d83310c2768c4a8a3b02441978ec08a33147406f85189d87107c28f4ec187c2106c1e34ebf8a06190a75ec62d0aca3aee3b287398ee61ce275cc5fb0bda16ac75bc4fb0c853ad61db84f49d6710fc22980e29d631ddc3ba4eaf824205aa756c6150c5d16d6235846d007116ce2d985b50189081e0df826b040d3aae284846509dd) (ReplayFast.packedGroup 6 0x19da832cccb20c703f411e828c9fd3022c07e823d1fd141860df826b045d196636180190e5e1962828cf2d20a1417e13381fe8d731d5c35c505d818a1fae3f58078a0b7007c0279059830205ba7aacf550355415e3a6867ea0ab032c06b8fa2a0a719146705051833a1914663504f84ce1d52826c2091a2d412e31b88d8a09318dc18c830e8103020469a47278ee61c9a777c5311dde18ba3b3c7690ecd411e34080c4a08b335c7968cb6a0873cb466a47138ee61c4a820c22f1ab940fe31b8ae4a07b0c6466a503b8c2e14343235039882636aa81ac08d0c6e40d281bc19b062d40d6116822b0066037478a4f2d83323cb280dc08d0c6e406a816c08d0c6e00f401f8c6d192a406e08a817302dd403e3bb87751e193fe6667859d19b93c7e0658f1e9d833b0460e4f8584a2094c6984d6d80ce35a46b18d6d032a3e127c4c4150822403a7b7c637033e0b0418b4f67841e342279ac06f033e3cd2791ccff030e32fa78dc63714ad346e7fc8c9d030a32824eec18319d206140c38ccf1e5a32aa02ac27300a91aee7b7865380d219fc35980c50b9207e2325c21b018a195c35e40998ede1aea02ac081201601a412b800b0bf217c480d80f50c9e40b478d8089018a19e4325866d07361614329803b009e014c02a8f6713ba082462e8d1b07ae0262329c00b0be217e480d864f0102402c8168f1b00d203d412b8089018a0e6c2c2867d0ca61ac403686390c6e17ec2f4807f019603340678f2301f6040c18982af1ece176416e81e5075e16641d384c30ae2148c0ed8033035e3d240fc85791f12358a78dc64f073601b4005863b0c7217e42f88585075a176478d903501220f3c1e58023065e3d2c20150359ba23fd42e8893a9e3701b431b80cf01be038403f831706263c6c16e8598a05b17ec2f88405081a104c20c8417205a37346e481a30a46147c29b84c2a05b3b8c8165031882e104c206840520023e4c816c3951ba1193e80d8081205a193c20984171fed193e040901b205a03d48188c2d00d2095c04380c50cf6193c35e81b5043640ce2d88f96a06318dc047826d045608bc7b38237006640747a48f75010a3072816c20d0f0a40b42e288a6a05f35947718d62a05b083407a806904ae031433c867d0c96194c33086b100ee229c00285bf03e940a60348257018a19f432986b10cf2192c3639028a03702040348257001617e42f8901b1ffe3084106902d19fe3b8c2c28cfd082e15e43ec8a2d0b623ca2816c0892057104c7ba50299ff63f12813c3cb20020f44812c03d012d408e0da857903f140863b086b0a03f0504655501d84120834612501b80da01a412b901b00fe03ec0818c591a02020c7cc501b8c76007c02780531e923d9c0be8ce504122512805c63700de067c1608f23062e034c070826d201603d40758fff1e6e3162805cf2d1efa01bc31d900b02a6007c089807f02f630b41068876a0331a9480ac7610cc9402e037863702a6007c01a811300fe0f3c805864b0cc21a8480a8c17193208342ce89f4a02b1f1c0d38c20a01701a412b86790d5e031420984171fee08342e48fc49fef310c7718c408f8f01a41068ff68103095c00586372016020480a806f033e0b0418b80d301c209b469881531e5a33346738185202218ec01a8113079e05ec6a4859d0f8e26c406284ed0cf2354c325851f0d42405e29281aaa02b002c7dbc081201632a480a818719cd020631b8081010a021c6668d3103363eda805c0e501e230a4036900aa02b002c65480672022095c06286790cfa192c32986a10d22339c80180670286124c0d685250a3214346a950138b3a3522808c413082e403e6a48ee31a89403603380c51f3e0522805c0f101d630a479b8c60a00704240879002a013124c24e85231aa5401e07c80c4a00b0cbc2014f7381e203ac7b98f3b1825400e7a48ccca003024477183cb18e60f9c6e44fff81ea03c46104ffd96be16dc5b04ffb8b6e09e27fcc187031a33227fbc03f00ed3fd66a485791b891b2636480989fe71dc43374f299e5209e27f8cccd19ba15e47718cda9fdf1aec10f4fed9b923ec46ed4feb8aca3cf62f28f3d0e6d3fa602c80a89fcf1dc435e4f9d9f3a1ac27f2c0691f893ec62128fb09f0316c47c04fe3830a3f860628fdf812e19e43b7866c9fbb18dc2d88b169fb718dc58c4fd9807a196c03d81f50cc2005c32586eb06ed3cee20d8f3a9f27104c20b8dc48cbb1bd4062865d0d05196e35786b50c96196c33086f31f253f5e3298fd58cfa03127e9c0c50cf219f432586530cc21bbc7c9cf9300f53f461938fcf818a0ddc33e8fcd8ec21bba7e5c06900d635127e4c2570c6e3f242e88b189f9335346e48fc5082e1ad432d86f306ee0dec19584931ba2108c2914fc7835e08ba7e2c1b503e93f0e6bc8fc18af20cac1be4f3b81163cea7dfc6370bfa17c416b8323061d3ef61958fbb893a0df27dcc57906ed3ede78a826d1f6b00cc1174fb384da08ba7d8c4b90a453ebe20984171f5b35f47718d789f57167419584ed07813cb60468f2c9f032a942df8aa8927f16fc49f4cb39dc63732005c00b1ece07947c08cb31ab53ea634881409adb04240878f49199d32ce0058f8104de18dc0438d6d06460c3c18982af059a060c0d1819b19653e9e0878f9a9f4b01dc00181409f3303e42068f989f2f3e5c06246c98cde)) (q (ReplayFast.packedGroup 6 0x141c077806500f201f4020820d1ec642f27ddc69d0d361d843b886910d46050c0d48c8d8926149428c46c1807a0252359c66f0306037c06580dd01a218ec31c86b31a161b04668904b191a332c11682930bae40147fc4c8d81de060c1058c8c9a1703bc10682531e891b060328183210a1a4c3a6868d0ede19b435986c101de3eec1308d0a9f77021406e80d10c6e06bc002822f012a3192685c0850306194a360c06503064214349874d0d82021407781b504b242ec10d46b381de060c06e806520a2021484286930e9a19fc35986c11f76083410590652142418c68581b504b242e410d50658306037468782591f5e03127b1c0dd2142418c6968d0b03463d8c68b505181de19bc0c180dd20a23d14129825919a2428466750518cde0374106820b20ca33427ddc0ef030632361308f44990f019403c466f8306037c06e80d10c6e06747dd90510cde321c6a98ce721ba34c41178037079e352404490d92132069c83786a7212e1d3464686732036438604a8c60990f41440ce8f2d212a43848718419190d438e31d85f10bf6021c041808919d231946b2902f1dc63cec24e84c70a7a359c2958842990f42540cd818300ca321c6ae8ce901de098c062909519d203bc8714c87a1ce19bc828819b030601946438003205a050412d8fa0a1cf039c87350e984b609446b84c87a1c2060c032908921ce321c86ac25d0189321e33790510306019433c867d0ede1d8435086910282051c08590d518b2406c64350e7a09603bc0798d0118b23cec872c59d19fd438684a819d0336060c0328db51a0a35a4077808704b6438406290e38cf21dbc35090caa1c306747c4c4131bae3b8c20b8dcc8cdf19bc0ce82af1f76354c84a8d692096037c06e80d701a207fc01b83cf1eaf16746eb466f9f76066c0c180df01ba034403286371eae426469e8ce71f12436486e8d31045e00dc0dc83cf1a12352404490e10ee219bc04a8c61214234d412a820f1e55438635181a6a1bb3eec86c8f89033634f484c818300ca021c12d905ca1b300f401f8c612036323285fc065008601e27abc419212a41440cd90d90dd61bbc378876f0ec21d34336867d0d263d5c6ae825d217d3d5e86c86ef0ec219f484a818300ca437467480ef1eae022486fc26301894376825859d1ead436e84a87551a15436686c8f57a12a0abc0cd818301be037406b80d100ca07fc01b83cf19fe36ac6b280ef010e096c7ab50d9a12a0abc828904b01ba035c032859d040a15cc2c18fbd1ac51d5606e80d70ea9435e2b98200a0e314ac21b4fc781ba034431b8f2f03e63f1c6554fbba0a201d48388fbb01de3ffc6764fbba0e23eec825818301ba019486b820d041633b468790bb0e9a1a9c86550d79f76060c86b825f1e893e9606e80d10c6e3cbc0f98fc719d13d160328fa50e5e1ad40f98013000a3d12838cfbb033a060c06e80d100ca18dc83890d704be436c86c8fa50e5e1ad479781f31f8e35a27d2c0650cd21a547d250dba0e2435c12f8fbb0306037403280ef01ce316480d90a1190e33a40858f2f1e8e050286cd0710c8a435a7cecf9d03ed435e7dd819b033a060c032902d19ea36d407780770cc219943b787610d1a1a940a390d58a1a06a2860ccff1dc633f2838c20b219e0674860907121aa191469650d5833a08b4869c6451ad14346674822d19c9433e06580dd01de039c0798ce518b2340411e90cd8bae0a42838cfbb209606740c1806521761d3435390712197060c0d350c19f76412c0cd818300ca33d468b80ef045a357485d874d0d4e069a7ddd04b033a066c0c180df01a2019482882b3218233d46da820d041607ac0f780ef1ae2345c1168d5d010e10642ce80c51b5619f477183cf0ec236a419286ef1f7540161e59005079d4146796819b20a232da864ccbf218f167465550c5a142314a861c411082a32fc7718cbca183066c06e8065056640b467a80ef00ee1984331876f0ee219e4346866f217e02ec12982591ae23574850809518d942fe0cd8cf501de06746da818300ca42fc64a810b028612746d48ee31b56022420880c4a17f066c67a80ef033a36d40c180df01a2019480d8c6d01060314208840b082a409c6d550bd9ae20acc65750bb84b206d4043867f0d6642e606285c103f142de31b8269206d3d8e087818d010e0acc0ae90851efe1a7232bc019018a195c32646c38e5e1b0a687c6371a1e355c0478f62a16b0b0482450b399ea0c64173422d837208b2858c3cf1a4542be3778374a15b01bc0d084a902a942ae1e78d7c8dcb1d8437250a983c2429e0dc8248a14b044c79a46f58dbe1bd2851c18519cd42860458637046608aa84fc059046e06e40ed509d8ee2426e33d80c4898b031421b84c50cf142660778ce6a12f04340858ccd1e5a32a284ac08f20c108b631b808f046208b280cd019034d424e18c82daa1230afc190508f836e3c72846c62905c5422e089806f033e054a844c06501ce025403c9087a02a19c2842c10f0281420e232850909e1420631b9080a09f01c48275081833641fe1348312a0fb117c23d507b810e086283cc31104221ae43b55057a0ae031283bcf15022a060283ac08d0c7618dc00f805d00b24162839c265045d418631b9060a0e31914682506f80ca03bc0c381a7028241b67bf86a4a0d71d3436050698dde0dda833c70f0dbe) (q (ReplayFast.packedGroup 6 0x3b8c1e7867d1fe2170466d50ab8cde060c06e8065214208b462a8ccb010600f41058f5ea00719e43b7866100f53f1e20c86af0306019404280c5194a19e43b7866d03d2067c322808501ba357485086c118d935063228d5c994b1064357818300ca0214062867d0ec21bbc33c876f0cda07a40cf80df01a232941e583cf07a20c947e3832f08523cec6a09003204d35060428d4118c2010c04b500380ca3ee27e3c0d101be07a40cf84190306019404280c5194a0f3c1928ee30cfa1d843778fc719ce3ee467e4fc783d2034406f819f0832060c0328085018a32941e583d10cf21dbc38386451b5e14ac2184ca58c6e19147e38daa8ceb18dc33a46af8b6619bc06e863701de03c407380f3199234146768c591a02428479d8ce90ceb3f1c67f41e98b6607a4337818301ba03440328637193a32a466380850cea430c3578cab045e00dc0dc8ca5041609848018f3301e2039c8628caea007037c06b85f10bf615cc2bc8cbd070e0e5c2604f339e6607d2357c1e9195209642d98cc7218619bc64e86370d5e32fc7e3c4ed1f4b167458246af8cde3274042818301be03440328ee3079e32f4192857906ee1bbc3b0867d018a03bc65045b383d217f42f886370346068416d8ca90b661abc0f785bf15691abe0f481a1195216cc1068caf0cde32740d18cb7041632941168cab0cea021412f8ca101de060c03286af0e1b17e42f88637043e2c5c35e85850ee23b8c33d8cbf0db3104c06246af834207a465485b3041a32bc3378c9d034632dc1058ca5045a32ac042825f194203bc0c180df01a201942ce85c5197e031477183cf0cfa32f42e0c3250ec241a22d9c1e9034232a433a866f193a02140d18cb704be3284077818300ca16cc0fa85c1195e15e465e8ee3197e104c06286790cf61dbc3b8866d0d7a1c34655859d043d170633a866f193a02140c18273064240fc2e08fb68ceb03740688637035e06d41178caa8b6701940f481a1034632dc3378c9d1952328407786d9010a097c0c186b50d5e1cbc3b786810d8e19d485e832104fa16cc81f4675834207a465080ef0cde32740428ca9034632dc12f818300ca1ad43978681018a1ac43b086bf0cea1c3465581b50b8a087a386c66f034232740428ca101de037485086c118a51b6612f81830db23f1a319c413197d07a60f4870d0c66060c159825f200601947d286d98d621d8436c82fca12f104c20b90c0a00719bc664820b041a0acc12f8183010a33b486790d1036a0bf436d874d0ca518ce0f4863319e93ff62ce8d5c9f6f098403280f1018a19e433e876f0ec21b1c358827d03ea173c2d785731ff918ce0f48d031a0a1c343378cc90c663edc3378cc9010a060c678831919da03c467684191ee918ce3378cc9021e02140c1820d041633c467690d10c664122681c1a319e918ce15790cf04b2106480684971a0618cc859475b8ee61d6c2f24fb78e1a07a431b830f055e098403281831f4a1ad43978695210936760da82189a27175c149470d83d2339a359c63715b919963228d3c83d31c340f486650d660abc8248d388d671c340f4900320dd199638681e9027a3edc69a41e9834603bc337818301be034403286b31a26367435286a70ec21d3432886650d2219fc84b8077041a07ac0f48cd11b0e021408780c50032104419290aaa12f03bc0c180df00ca0004001803d02863d3410681eb1b0e031424e840b082240046be4f4d81de01f6032807c9b3b03bc8654d138d660abc0d180ef0cde060c032904919aa36840878f4d1a262b5c33086650ede1d8434686a5028606b424e84970a5636446ce83911b313d363378cd5010a03bc0c180df01a201941168d5b034e3d3412c86a7018a1d342058411082a19cc8138d948d6719bc0c18d0b200a334466a83190d652b5e032820b008201da386c66f0e1a2b5c8028cd695af060c38690971a1603bc12f8ad7200a19bc06e80d10c6e08ac7be8183019601948258cd1199e0a440da85d719be10342ce80c51fe219f481081f895af425c0c1870d01de097c7a2820b1a1604f42fe85f105b619bc2fc900520963344665822d199e1acc1438ff90b3a3b8c7f885850b622b5a84bc70d0cde3334802c10f20dd1c3609e866f034a1c343378ccd01de060c7b1c0651d9f043c0428fbb02b91c3609e866f034a03bc0c180650c760acc66b810f200a05ec0be8f63034e015c19086a50d4e1d843a686650d221c340a184930a32149403c80cb01ba034402080431a2e369411e80ad05220f441f883eb0b9e36bc7678daaa00b19bc1598cd7010a4104077813d0306032c0688065200a36bc84b803b007a01040218c6d1a2e36940558fe907d642f46d5820d04a6101c79550999e4e01f284bc66f19ae043c042813d034a03bc0c180df01a2019431d80790cc21dbc324868d0032050c1928493079e14646d5854106520cac6d2838b1b5140163378cd7021e04f40d280ef0306019480280790cc21dbc3468143092614642929096a00b032c068803b007a010c63690051b49425e077818320cb019403c90518cca1d8435281a8a08303740688637035e06d4820500587e202aa7b1c0ef030640140d486a50ec219947b150058cde18dc157830f0566335c087813d034a060c03285250a32124c0a1868d0ede19847b1c63b0cde05f431b82af061e0acc66b813d034a) (ReplayFast.packedGroup 6 0x31de0778cfe8b7713b420c8191010a16ec07880e71afa428463b50ef9a9235f4814c20d205143b613686451b5543ae16690851ec5439e12e81610c6e35243228dab062e0c4c15790e68b77019431b808f20c208bc6a481b904c216ea873c0651e5e08346ca83191af943760c28d04a1b7101c032832b06ed435e0328376a1ab0c646d041a580ca18dc830822f1aa606e412f81a51a59434603284151fae42ca860c0f101ce31a2859c06520d1400e2768191010a01940f48d57205e34c4073803d082a08347af4d23818a19e43b787070865343e1068f328cdf02441e7802b0cdd199631b808f045e00a43324d0384922922337c0910cde0f2a332c6390c6e023c115822f01c606e43324cf986ea124c0aa46fd80ca06bc00b81b506ee435c6a446758056038a337c44f01c5199607f824c8cb3021407986fc8b77348c0d2c0c50416010480141618cde058407380f3034a315466f8f3b21810efe6408f3b1bb50ed66da8daf18da13b468741e99ad231946b384ed1e7635920d2c16101de039c62c80f31a023cec67f81e9212a33a42ce8637034a0ca45828cf9076a0fc457641a582c203bc0738c5901e6340479d8cff03d24254674859d01e233b405b866f1efa19d468281a11942043c0d28ce5036e08f41df41a580ca01040d98659043d058633781a502c2336c77190c082c3340c33781e9212a3df40c180650c6e16ec0d190b302c21a6c3b8867b018a171458245bb83d2425433290b304ba16ec858cf791ab519960f481a50cca340c33790951efa060c03290b10189432e03290c3800e01e2858c67b0ee21a6c7be818302c13d5e3228f569f77434c6ae46838d0603127c3c6451bad3d8e66384ed197d340e0f481831a06068c0d090b31f0e3eec77186331ec6425a7ddc1a1034a19bc0f490951efa060c0328cfd197a42c40878fbaa167097484a82631ab93e1e68181a1034a19bc0f490951efa060c03280c50cf61dc434d86bd21623b8c859815d0026043c7c3821ea16707a484a90b319d142c665e810f02b93eae3b086509e9f104c8174ecf84c642c2681c1a50cde07a484a8f7d03060194581866504ba031433c876f0d42340c0d38d049a0707a484a81a5160619bc681825d0cca3df40c184ed1d9e3b8c67f8f4f197d3b3e0d2866f03d242547be818319fa3d3c65e4d0383d206943329095160619bc7be818300ca067c678825b018a19ec3b8869b0d7a0574009821f0c8a37347718f568ccb10646e684130cc933c66d48db51dc613b46d54b03a05e13b46b441a58cde07a484a8f7d0306019420b81a5199e432c86a41a58c6e069458285bf0b622c0c2c78b06834b3eac861818300ca06940d18d031d9e32da0d2cfab082e19bc0f490951efa060c03281a5018a0974678810f195542c612e8d5c99e307a484a818301be0344032825d195635a424e84ed218a359434983cf0e9a0c943788374834b19e43b786a11f5616ec0f4866f030606947bc81a719e13eae86184170cde07a484a8f7d0306019409e819f1f6e357412e80c50cf61dc437c90b11f5636aa858c66f03d242547be8417030601948618d5d04ba031406f80dd01ae034485850c3882e19bc0f490951efa060c0328263018a430c865c41703d2037c06e80d701a24304858d0b1079d430e0f490952196430c67450cb8cde07a484a8f7d082e060c0328263018a19ec3b886bd0d36432c0ae50cf87a20f2a865c013043143160328142a18742cc8694b6596ca0812860c1e9212a19bc85dcff9209542e62ce83c0a16719bc0f49095199e060c03281a11d9e32aa858c67d0ec21bbc192803700ca435c1bb50ab855e07fa262c52b09893fee6818d049fa73de46d04fa9a02a1c2a2ddc1e90b763ea40058d709f8f167410e4fa98cde16ec668818300ca33b43228d8703423b3c6574f1b8c8a361a3aac0651fa519967718dd68b7707a400583210eaa42542d985bb0cc91b6e3b08fa88b7719bc0f490951efa060c06f80dd01ae034403285bb1e56083c36d81ff21b640fc01b81b70b3a42c236dc66f03d242547be818300ca16ec062867f0e9a1b6c5b2c2af05f9199633781e9212a3df40c1806519ae16ec06286651e551d560f490951e36002c2d983210cde060c0328f7d1f2e17145b24665841e19f468b86650ec21d5465b8691055e421278dc66f03d242547be818301ba035c03286390b9e002c2ec85b31e36091c12481b71e7608042c18f931f2d3c6e2e7866f03d242547be818300ca3c6a7dbcdb5034232da78dcf1b0b8a3e5a7c4c6790189343e79d8daa9967001403d46af8b0e0772332cd171b160b0c3aa45b3a1d209546ae41e983d2067c2d985c184c2098c69e45b38d5e16cc2e08d531f121992652ccb31bad19963328d69036a19bc67080850306037c0688065018a19ec33e87710ec21af4377821f0b3a375c77183cf1b9a0c947dc46658cde3384042818301be037406880650c6e08bc01b81b9079e34b46eb820b0082104c7af45c18d5e07a40cf85c1194a3edc33280dd1ff63f1c106820b1a1d3fee0cf864520813f1e20c818300ca021406286790ede1b1c0cf8f330c8a3fec6b84fb783d2067c337864519ad32960f4819f0b820c8420c866f0306021c6528ccd19a206d41068fb68b831064357866f0306037c06880651f8e412c66690ab1efa333c7fc80c50b3a)))) (q (q (ReplayFast.packedGroup 6 0x107c6b390db06ea124c28c85250b6e10da0fbc263031e02041df866f03ee02040c78263010a0194062867d0ec21a44332816100ca35147d884251952343e291810f0d8f124c0a1466584c60194062867d0ec21a4433c876f0d8e0bdc0b0866501c2148c24990b31f62343c03290bd028e32ba868c26304ed19960b0863b21661094291851f0cca433e2538540a16719e43b786c704c635e4687c20d04ed07de0478263010a063c03280c50cfa1d8435886ef02c218dc1b98d0f1a923fd46be820d03ea07dc0d78017055e0acc117837d197e03648754d0f810a0194062867d0ec21bbc0b0832b18ba34d468780e11f73148c24983749a1f023c33c876f0cc2019431b822f03723424020820f00f53176195808f00ca031433e87610dde058431b857921b60df4249852301c2107c1178d81035e343a337c08f010a0194062808102c218dc132822d0d0208bc01481af0cde317468fc63b084a148c28f80e3094e04142a04c5d8cf21dbc33680851a3e31cc02080948cdf021403280c50cf21dbc336866f00824384360c0650af2082c799466f8cf21dbc33680850d8231721dfc263010a063c03280c50cfa1d8437781611aca34c432c8d631f6210941df8caa8cb30584032832b0af20df486d84931ace16ee20f8522877f148c08782b3092640321dac2b31e8907a612a825f1a69069608782b32019020604083b51dc637340d283bf03d236d486e8fb904ba105c0428065036a19642bc90b31e6507a61df8085031e07a21dfc0e701e60efa0f4c25d1dc6373420b809100ca031433c876f0cda07a46c385bb2182376c79d841b0cde3202860c6390c6e10a42e885d90b7e2c722ddc065018a19f43b086ef0cf61dc435e8377002e08620f4cee31b9a105c12e8065018a19e43b7867d0ec21bbc35881e900e219ec3b886bd0e0e05841338fd71bb616ec86b8573040206bc2df821e8b7709740488325002e0f3410f83d10b6210ca0f4c25d1b9a105c0b080650bf217c431b8d530b0a06d42bc81f910220dec15782b30926055c66341a581020ed47718dcd082e02440428d6920c2354c130857903d216ec6da818f034907a60408d69076a03c40f482651b0d069604890611aa63b8c6e681a50eaa42ce1068d86834b024413281a4876b02041da80ef1a0942866a985f90be218dc6e690258b0a3f4e2bc8b168d03099485043b58102375c20983b51b6a16ec6b4859d0d023ee66a98fd300151a0604086370cb2361c10689f48cb3058431b826921aa0c4a2ddc08502c2019431b808f20c209b46a9822f062e09840d781b9055e34b410581f30d6a1cbc34090dd01890ed60408413010a01940c78263018a19ec3b8869b0d7a0ed484a8d690b3a087c009815c876b02042098085031e019413180c50cf61dc435e8d53076a35a421ac59d036a087a1dac0811aa6104c042818f00ca098c06283b51b0e083421a85d11bb616ec1c98dcc8b7717e42f883730af216147ee443584c63ca21dac6790ede19b4040808504ca42843608c80810305842dd80810c8a10d407780e701e60ed41379003001510d621a85bb0102191412e8091083206440428065018a19e433e876f0ec219b438386ef204a002c67886591b5e3ee41da5025883202140c884350b760204322825d00ca031433e87610dde19e43b7870702c2099c7eb90ed1b5e3de46cc50058892038a7dcc41b0cdf433c81240818b7619bc322808101e2039c07983b504d24302040c5bb086a19bc322809101c20f3c192824f1dc610640c8808500ca031433e87610dde3ee413490ef21a215e40404fb980ca33c47dc8d3c8cdf16ec0b0866f01de03c407990c120073f5c680466f886a191412e85bb1dc610640c8808500ca031433c867d0ede1d8438390050cde43ba040c0811a7119be35886ef0122058428586592006106c33783cb079e00ac19280e3216611342df85b717fd43be6a290291af1401620c8085032210d4322825d00ca031433e87610d621bbc33c876f0e0e16ec77181611fae4014876cee302c218dc32c90e79b520c4c18c8d90a00b400c6e44d6d9a7a35b41894fd781223f5a801c25d02c2019431b8d4d1b5e06d42bc8317055e07e2337c41b0cdd3f6e19780fd08053f5e20d81050ceb19d41e7465980ca0244288850b06ea10c419283d1079910d60b086370c8a10d484a8d5d04de0c5c15782cd1956401467444358c8a10640c880850cb210d4127826d04ca33c469e8d710af203c41068754886b19642dd81610c6e07a421a85c104ae09841898d351adb0c6469c4435812218dc1178037079a0f441e7841b037217c477185f90b0a10640c8808500ca18e406286790ede19b4383902521ce42842ec850b16063f6c21a8d4d0af23722581c5b71fb9196632285bb1dc610640c8808500ca34c46ae82610cb207a47eb8d6c8cb334c413086451aba2c0c2dd809101c209a41e583cf07a20c9432c90029adb1a440b08637062e0abc6b68cab1ede356a860d0c11e7636020f4c09102c218dc07280f101ce03cc0f4822f0052038c20d8d81214231ea873cc6118e631742bc820b0ea916ee2768419032202142dd90e71aca19146d5826f04d231dc87750eb8926055a873c5bb09da43b22ddc4ed08320644042816100ca18dc2dd8d6504ba19146d58317055e31dc062867d0ec21a4435890eb21cd) (ReplayFast.packedGroup 6 0x33d412b81851a1f031433c867d0ede1d8433086ef00f2001c1ba4659878a0dcc2bb8081010a01942fc85f10c6e161420b86590cde1bbc3b0867d018a06146768ce70af208344f943c586e602040b085770a3e148c0fb808500ca17c431b85fb078a343c1338b651f26367412e8fc9018a3b1c6d58d991ba13f260ad8637030a346c67a8f79859a0c5a763c32b0926019433e8761215d367684a851f0a4617c431b85fb1ace35746ccc537062e0b342614b658aee02040b085230a3e10a431d8a2f89be15021e2c57703ee0204042816100ca105c1e28a2f0cb21bbc3b0867d018a06145b28cff19ea3656134900296cb15dc20b808502c20f1451780650102196437787610cfa03140c286eb0ede19b40ad863b0c6e0ecc6ce8b65012600f404b83b702fa260a32cc41706e60584291849300ca1964192832b1ada3fd41bd4d6d81220f3a517c637049e097413085c1062634c46a68319011e0414332cf2501c5196620b8664878b15dc20b808102c2147c2928523092602140328659078a28bc2bc8d6d04ba428c0624a2f80ca15dc04081610a46124c28f852506e617c42fc8585145d35b61b986371fea15e404883cf1a6200dc8394a2f882e3f741bd8ec7086d0f1620b83730cf219f43b787610e0e1bbc218837506f60f4419283c51fe919661b98577082e17c42fc85850102058428f85250a46124c032832b06ea1bac3b78707160610da2bbc1f7010217e42f88639083e10942bb8da91e9e19646bc85d9001617446a28585041a1dd651785bf146119660b080e10c6e07dc040842521ce15de0fb8081084a107c2fc85f10c7215dc6d786591b0217640058d4d0b0a15e41068a2d0b6228ba32cc16101c218dc0fb8081083e15dc6d78313063236622bbc1f70102108c20f86390c6e19642bb85d90eea002c6d58d710b3a174458e47758102107c31c85770bb2196421184250bf217c431b85850eea167458fd0010b6e2c723bac16100ca35f46a48ff5041a3f222bbc1f70102108c6b685771b563de46ca45779ada07dc040865904ba101407080db0a0e02140328637065616748138b170aee16dc58e859704022c7c0d78f0d043e3fbc3ba86bf0ede1ddc3b087070ec61bbc21b862b099e0dd2813c57321b61bb43b886bd0439409667f906f197d35b60fb80810cb2108c07081610c6e35b46d58313063236526b6c0810be210942fc858503ee03840b086370b3a2c5c2bc8d6c8cb307dc32c9025212a002c6ae50258102107c31c86590bb210942fc85f10b0a40042bc90c11a69400631b8fdd163119be12b82611a6919660fb8659212a42c46ae465983ee02042118425083e101407080d5010a058403285f90be216148008fed0cde1a0469882610cb2277432e466f8cde061462c4fed8c7618e404983d507fe3fb2800c6371aca3fd46d5822b1fba0c4c1438b189fdb18dc36bcaed0b7e2baa337c40518ca3184130866e83ef02040b085fd0be218dc17b81f701ca03bc07880e701e633b45b28c5901161b5c7a78db9200233fc67e8ce71f620b6c6508fc785663ee62ce8ab49e9f107c2128dc88daf07dc07780e701e6316404580f119da2d9407281610dae36e46ce8f3b1a0136e6038826701c51b5e04084230dad36761b985f90be218dc2c28cff19ce31ee2ce8fd28dfb37442ce86fc96cb33a43408c588daf07dc07980e701e202e405b818f0102019406d80e1083e37446c08c7b06561a046b3859d0dfa1b243b886ed0dae0ddc2b98b648d931af436446fd86e617e42f88637204a35320fbc08102c21bf4211851f03ee36e47a78d0f0b8a36727a7c0810846058428f809108460f2c771815b0c7617e42f886370b0a10348008dc90126112c0be8b03130936e620b81f69a1f02441e7832f00560f2c31c82671fae038c07e8eca83ef1bf4048808108460f3c0b0851f07960f441928523092607dc12d8085031e019406286790ede1c1c33e87610dde3d3c33685250862409a37ec18f010202140b080650dfa101429184931a1e36e46e28fb1197e043c0a186910ec21a740ae4db988261bf26cec2f70c6e0c845724d0f86e63e4a37ec1f704b6063c040808502c20194062867b0cfa1dc43b086bd0d221bf43648dc51f6210946878cbe9a173fb466141a5831e02140d246fd83ee096c042818f00ca031433e87610dde19ec3b8808102c21bf4291849306ea1a6e34d8085002a057237ec1f704b602140c78065018a19ec3b886bd0d92342c038867d0ec21bbc07086fd0431342e0fb825b010a063c03280c50cf61dc435e86c91b3a3522364c25b010a3f1a0fbc18f0102021431b81f701223b8c21183cb079e0f4401b832f1a163ee4830822f04ca105c6a28d791b721034106804320021b248684fb98122108c0b0851f07960ecc8178409088a359a685c1610846148c2498091079e0c9401b8ee305ee019431b8d0b20c208bc2e08265018a19f43b086ef1e9e42cc6a24f4f80ca0dd2685c42301220f3c19283b300ca40bc33286ef0ec20efe33e90de83ef063c040816103ee105c7c984131e9e01cc7d8808f20c218cc80882b319fe342c6be82651a3d07de131818f010202140b08065018a19e433e876f0ec21c1c377869103ee42546b283bf1ac63ec42128d0f19550efe19583bf0cc9323621b8c8d06e919960b080651f710efe195909500ca)) (q (ReplayFast.packedGroup 6 0x19431b82b5011a3cb40b88fd7021204541328ca50a46124c68f859d1a92371465f8c99094e0acc01f8dd5028a1a343b78685025611e41c68dbc9a3f3cb46b28cab03261a4a652c265010242c434986eb8c8a3292349c637011a05840b881091e5a412c0328089082616746988cab05660504349874d0cfe03140778ce8856b02040b08cdb0db601cc04782651a3e414a158c5c10d8202040b080650c6e3d5c29184931f7e0ecc04883cb079e0f4401b8035064a0cbc78a8cd9199a3fc4021841706fa1bac37686f30ede1dc439786e10c9a1ad41a9835120e60204825854700ca3df466781b51f8a408c00c820b056a0ac42318fea9f7f1b040b08f570a46124c28f83730b8217c42fd8fd91e5a3efa7ecc3731f2602040328ccd19ba1b6c2bc832b045a0df466586f30362082c39786b503e93d5e360808102c23d5c04883cf006a3c548294f578d82412c0b090e11fae09947ab90d29faf18ec31b90d48db7020485d46c18102412c0b080e10db63f6485886c1212a098c7eb8fef0b3a40bc6e2841d1ba13f5e07080db212a3f7c796863701aa05840b8803302123f64202905f055e407c7eb8d011bb6330c6b3849d010e403280fd04b1ff216748124ff9995641bc6744fdf8102412c0b08cdf1fae3fe2360c0810db63f6485880e101aa412c0b086370b821b047ef8f2d02e200cc084822f1fde167480f902f9dc63f5c6e4501f9f3e340420e8dc49fbf337c20e8cda9fb3038406a80812096058431b841f0846337c6e881710b3a00cc1178d668d831b6c07081610d823f5c5b246c1810242c42e080e101aa412c0b086370d823cb40b88033021208bc7cf80ef21ca434a360c40501c20354040904b0c6e333466e8ff9011208b4340822f199631540d780e70d811b6e20280e101b60354040816100ca18dc0798fd9216642c480f909504c63f7c79681710066042410090b907663b8c8178cbd010e031482f867d055e1b6a85cc4290706109a80fc0811fb242cc85885c1203d42ce07080db01aa412c0b08d1f084642e42ce8dc4a03f03cc20280e101aa058403286371fbe3cb40b88033021208bc7cf83b31dc640bc6a28cbd010e0acc7cd4f9f880a412c0328f9f010e031433e87610d2216746a490ef197d3e7e20280e101aa01948598d311956022415980c51f3e407a7efc0f3080a0204825806519b63b8c7fc8cdd045a1a040448ccb18aa031402083d51fbd3f6607080db01aa412c0b086371fb23cb40b88033022a08bc13186bb040215cc8618423202603cc20280e101aa019485790b321933264043803f20b9430e7ec86bb01b618dc06a816102e200cc07082010ae608bc13180f3080a020403290b11f76021c06286790cfa1dbc3b086610dde430c1bb46bb8c6e038406a816102e200cc11781091e5a412c87684230d76404e0c990c88d77098c82586bb21d615e480950ef8566050235dc0f3080a038406a8065215e352485986bb197d43b6796863701c203540b08171006608bc08480f30c8a0204858826300ca35a46a98cc70d77021c0da82b30d7543ae2bc8d309fb302048258fd9212a43aa7ecc08104c603cc202904b199a15e47ec90eb9ff2439e21190529fb30204032822d0d02332c62a820b1fb143860409052a1bf097c69850d5811a3d4c0b88027022a43540714d0181de03cc68050dd893a050a86ac0fd030143461ba90cf9ec219827dac08102c218dc66b8d5d011a3ed285cc08102c218dc66d8fb51ac542ce04081610c6e33746b28fb59f6a05c2858c193032e331c7968ce0a15f0194044865d21b5428e69e85f90be216146d4857917d123467b486ec8103020431b88d09dbb01941068edca0c3124c291502b831e061467a502780ca0834795500b9b0e1274657500397da16fc5f54f858ba210ca76ec0e101aa18dc11781af1db93d3e7c282591a6937367a790030c8a3732801cdaf083a36a27f7cd67083a358a7eec0c50f2219ea7e4c5230a3e3efe26f84c29b9b18dc6e68d691dc63e946eb4f9d865642e25dccbdf0a1a2ee2797cd69084a358a763c18f032236d26adc59d1ab536767ce80c49b3309647974d91865615e47e74b658c8a376a3c8c7710df11996047826501c5193e04883ca8c67019406286790ede198403d80051e6515de14480e2878b34c43408c6083ef31b43408d5c8103058431b808103ee0f1407280ef01e2039c0798cf519da316413483130116340418c841f0cc90f163198577001615dc3199095078a07dc6d48d711dc616cc81c8d988aef18cc5b283c5010205842bb851f0a4618dc32781050f2236e2327c63b219e3722319cb65078a02040b085770a3e149429184930a0e056c7638d9d0cde3f2429b8d911dc63ec468d8fbf0c9e425c319810f218a3d76346876f1eb9193e0428065018a19e43b786a100ea193c0d68cec9b2317c42fd8d4519fa35e42618185201636427e4c08502c235346c08dc91a160834771818d205637426cecec7010205842bb815b0c7618dc6ce8269020a0c4c18c8f2501c6022c0be87809d8f0f140fb8da91d8e3b8c81c4ec78b8236626cec51f0a4618ec2fe85f10c6e09a418983170a820c6425482d69b330f1404081610aee148c24981f7010a01946d48fb1196e043c0c68659818a3e7c0a143c5810205842bb8523092607dc0428065078a196400584171ae2) (q (ReplayFast.packedGroup 6 0x19431b8ccd19a2083436d808f04da08bc18b81af1eed051603c81450b660f2c0058079028a16cc1e581610c6e09bc18b82cd055e4254048869302e20ac408486ba8d2705840a280790b661a4c1e545b380f2058407780f31b2a1b021e5c1450122058431b807b079605c401a83cf01c2101433785b28797051403d8ee3010217e42f88ccd19b633441068585082e15e43ec8f74828b01e482581610c6e051484a826f062e0abc16686b118ee0f2c0468171021216747fc46b180f205140b0863704de0c5c16690950d6218dc36d808d02c205c40848079062e0abc35dc25d1ff11ac603c814502c218dc1378317057e0c4c3588323056318dc046816102e20424019807904de0c5c16682af212a01c40328fd71ff2033c20280871eb203141588ca08d6301e40a281610d2718dc1378317057e020466a414580f217f42f8814507963cb4360868da10242dc18c82d6879703bc0408cc8828b01e40b085fd0be218dc0a2824f06260c5c15783cb011a3cb40b882d70066042418c822f1e9e3fe21e5c63700f20584127831301023334129903d19a105160a285c5209505160a280790b6609b41e58087011235921e5d04b00f601e40a285b304da211c03280c50cf21dbc33083cb0b3a40a46a445b38c6e02340b08171021200cc796807900ca0c5c11782af1ff2021c06286790cfa1dbc3b086a10d22069c0a08ca0828b01ec0408cd119ba3334209820d010233740448f7480f701e404081610bfa17c431b826906260c5c18c904305ad01e6040816100ca18dc0a2807919ae35c4822808d1e5a05c43608033006a042403d8dab1dc60f3c1e68da901c2101420d842307a23ed41178ecf1b6a021c0ca8693018901ee03c904b00f634f484a8ffc8563019433e87610d2242ac0a0407b810201e4822807b030e33d203dc14500f235c4040904519ae18dc046816102e2045464a86c10f8e19843b7868d0cf2094c044810900ca03140a184050822124c2918db480f30514040807900f601c484a82b5056206246478f2d19910ac67718091076602040b086370562336c0b88035079e108c37542b18122058403286370b660ac40b886c1006a04241e783cd080a106c21183d11e361a4c06280871956438c6b4469380ca19e433e876f0ec21c1c3488f85198643746ed42b1810205840328cd1193a3df40788417018a19f43b086ef056235b41928375092612742918ce08b6702040b080651e5a33447be80f1082e031433e87610dde0ac46b68035064a33e2158c08121cd01ee03c8ee3028a02040b08065056202d406090b10846148c6b68c8f09260c941978f2d19b2334466d8ccd00860834868807a856305140f480791dc60ecc04082b11f5a336c6a280f11e5a083468042b1828a01e404881610c6e0ac40b88035079e1aec20d842316c90ac60f483b3010201946688ccd1fe2105c078820d0c66196c00781f480f3412c15890950db63cb480982b1212a1b6c31b808d02c205c408a81450d82412c131806500f232646b2803f010e16cc2e280c48b6701943f540798562425436d8637011a05840b88115028a1b04131806501121b64825909500ca19e43b786610b3a01e2158c2b1028a17042d98f2d191e051415885c10b661b047968693194a3eb2349c5c1028a0ac42d98693082640d40448637011a05840b881090d823cb403280c50cf219f43b787610cda198434886b10d8e436404a8c6100ee08dc7b346c78112409a358c065195e43bc69a45b3810205846688cdd19b6333404484130b66064c8588fb1193916ce10680f10102412c03280c50cf219f43b787610cc21ac42d98c9d056636742d78f288b67083407880810b66044c3e38c828b670584039806502a60abc65981f28563051482585b3212a1b6c79686c120261b6c31b808d02c205c408a826306e63e4c0328c5d056243246b242b18c6e02340b0817102123cb4131904b00ca022486380c50cfa1d8434882b10d8e148a158c26300ca022406286790ede19848258637011a05840b88115083e16741584c5d8db618dc046816102e2042479683731f26412c0328c5d0112031433e87610d22431c2ce806521ba35a262ec0651aca32fc6eb8087093a1962423cd7d0b3a355a2d9c1450b8231747968c8f028a170462e8637011a05840b88109006617c479686c106e617ec6de8fc90b82051462e808d1e5a1b0431b816102e200cc0848dbd06e63e4c0328847018a19f43b086910b6605142e08c5d1e5a211c31b808d02c205c408486c106e63e4c8138dd4908f17ec2f88373098e17e42c28089197e375c7fa849d108d37566be90bd195e402c044900c9b7b18dc070822f1f3d31761b98f9301021b6c66e8ccd18ba06246644c5d8112020466880f118ba414a68fc4510a8134061da8cbc994b352465f820d0769323e0c9818919411b0607780f119d916ce654900902850f2e31b808d02c205c408a8d57191e1f1c69842b5a1d216cc6ab42b19a02019403ccc8f007e01e20a2c081209605840328637028a335c822808d02e240b401a82b1010e09742ce8dab079e101420d84231a0236d40ca905c856305147da82651ab905160b0863b0c721b040a2909504ce3f5c7ef86db085202441e583cf1fb636e20a2c6c10102058431b82b1028a024477183cf19b600d40b8414585621704360904b02c2) (ReplayFast.packedGroup 6 0x42ec11686810826332c62a8047028a3f840748cc8828b01e460e83d707aa33641d08cde827b01e409e8145073630e20fbc0531dcd051609e8079028a0e6c62141458b8204f431d85fd0be207dc16d83c5045a1a040be8145072a021403c8c29183630846128c1300d20acc209804701d225c47f183b712d9051604083c50d0208b409e8085030605121e2c5fd0be207dc16d813d07361a6a0a2c39b028907de04081a1027a0e6c36d41718a562bfa09ec0850102060c7e58f930b8205c46d58d3d1b5241041958579027a32dc08783c50b3a35740fb822d1a2e011c00c864d0ee219ec37680c51f7a03a47fd43c58be234f46d485790bf2161431b8b16827b34f46d485790be217e42c2863b027a3edc27690a30b3a3574340817d135d05c62f880810bf216142fe86370d2605c404085f10bf216147e5808501ba034431d85fd0c6e16cc16d86b1042e08b4340822f02fa06bc36386d91a8a32a467383c51a120cac087804701d2006435d80948db301e415983ad18351b1e03c86c7075a30a2363c3ad00f231042bc896e8d630eb434d41718be202042fc85850bfa18dc0b886939a923fd434982db0db232fa349c1a11f0d05c604085c10be217e42c28f931f9602140c185fd0b660b6c35880930d0205c43638693078905c631b8fb902e11a6e03c869b18591ac62f885f90b0a1ac46a68fed18c11ac631c863b07fe1fac3ec870c8b67020406e80d10c6e068436d85b313ba3eea040c08100f22ac460e4081810201e45588c388103021431b8081011e099411780290d0208b40c786b115662ac403c814518852ace082841d01c52ac6040808f0c6e09944eec6eb045d051603c8413185201a40a247eb8566330c7f68c528e1b1c3456547d98af2372463983d50b7e2b02386cad5076e2afa358c085031e3e4c7e586370102023c132822f00521a04116870d0f8e1bac35847c7820a107c071470d8c6e02040478265045e1b6c375c101079d1b6e03c86c18c8a312a35dcfab0ce11ac603c814518850f3e01483cb804201fa0a2c0791852311c6128c1304be011c1ea80ed1fc102062fc85f10c6e020485d818f031a3b1c6d58d3d1aba32dc7d8859d0b0a3f4c6d440819efa01e431d814521760f2c3588081187236ac2ce83cf0d6a147c29184a70e191ad603c8c3906e633c436040818bfa17c416d80810c6e1aec6a48cbf00d206d408782b3156a19142df8dd703f2109429186b509261cbc34a81488d7717f42f882db0c6e1bac7d2869b0d761b6c28f8523094e18ec386c3950a811bae2fe85f105b61a6c1e7c425079d1b6e2768f630566354a35dc6371f711ac61e585f10bf218dc2c286b10be217e42c285fd028a0b6c31b86bb1a9232fc7fa86d985662aca35dc3cb217617f42f8814505b602047be85b30db2107c35d46d98be217ec7e446c78c6e0acc65e90c71fa51aee31b8fa50d363e4c7e586bb0d8e1a4e6a6869319cd1b1e7e581b5056632f46508cc3218e15e407b870c8d7718ec31c8637156a0edc55883a707f11a6e03c863718523f1c60d43cb8bfa17c40a282db00f230b46ae8d3119560acc0b890d3072a109429184a71d8a147a0b8c5f90be218dc6b1858521d62aca0a2c145217605c434d8fb106e60f2c04086bb1b5633c42ce86c1872a36d467a863b0a7a36bc2958bde8d773ec41b990bb1efa1bac7d88373027a18dc209859d10262c1427686c91a0a1dc433d80c501ee0e54685469b8be217e42c283cb0c6e1a6c358cdab1a7a31ec6d4469b8be217e42c2863b0d3635246e285790c8a40046eb851f0a4612a468f469b8c7616cc28f852309520eb42a045b38b3a19148504171828a0f2c20280811efa0f3c7d8841f1f9605c46a48dc5056215e4062867b0cfa1dc43b0869b20d105c67be814507960f3c7d88fcb083e141c20280810b6634f46d481711b2116ce09e85b30dfa342a2d9c5f10bf216147e584050c6e16743648b170ee219ec06280f719ce15e467e43cf879e0dcc20e85b31f0e36aa2d9c63b0a7a101404085b31b6a354c6828ddb00d21a4e07b909d0d9116ce2768dcd0c8a33d4295859d17bd0f3e1d68426879701e42fc85f10c6e30a4621859d160a3b047d885851fa63102158cdd101ee33fa0b8cdaf01ee33d20b0c079184203dc62341459aca104c698806900f230b4080806f01023df4674814502c203140748f3718c905862098d3100d219f43b086ef1f763ec42918d6309260cac875837c828b33a46b284131a6201a40408145018a03dc6b3841f1f7505162098d3100d219f43b086ef1a823cbc19590eb06ed02fe0278f4a8103020412d82591a79020686f8d5c80f713b46d040798c6e058403c814500f609bc18b82af059a020405f8d1b0796108c7eb40bf80f6002c03c408180f201ec0b0863704de0c5c16690950b6501ee03c81610c6e0ac4048807b02e200d41e780e108460c5c15783ca80f70ac4048807b028a02d405f80790102058431b8ccd19a21a4c667826d062e08bc15780371dba0f3a349c07b01023344666820d05623b8c66d83b3028a030405a80bf00ca3fc432d8fc4856301e40b08637056202340b880331f660ac479685b28d171d3434545b3828a412c4ee859d1e450f2e31b808d02c205c40848f2d028a0f2c83781951a090f2e650818b198d0ac603d8145016a02fc03c808102c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c0d180cb216a346c0d2808900f230a46258c2d082209640da829304361af43b885d70cf6058406242b1828a020431b826906320c4c0d180cb01ae034485a8d1b01120ac40afc22d0d020ee4010807f008f01e460e8c211d823094609810f008e03a404a815f0cda1dbc34c42b18c6e020413483190626032c158828d01ae3cdc172c63903ee092a158c0790b3a30b20a2c0810c6e09a418c8313034642d464e8f63028a431c5a64145810242d431b826906320c4c0d18c9d1ec618ec340817d131d02060408145056207a20a2c08100f21ac404080790d3605141729095056a0c8404082b101123cb403c8c311ffe306c610806703261ad460b810b0cfe06746258411018a19e433e876f0ec21a8434881ad02861424359467f80f23cb460d80670112069c35286a70ec21d34348867f0286031424984050822148c62546b58c7218dc80d8d028d630ac461c469b8562310a172c0811e5a17f42f882db028a0c8416f42b18d360b94036863b00fe3d2c06582b08d37045482a8f148b8b163c14945b38b3a35a21e2c08d033a1f1a1dcc63720e507a603c8c34828b02040a2807903d230e2172c051011a18ec31b905a856306047a94145810207a40a2421983a23af20f4c10100da023431d863700fe3cdc00f805120b10696033806919510516825808d00f218dc621859d185a099411780331e2a067436040818102425485d8145064218dc57285b10b7e0b945734171836e07820a2c08100f2051461c85b3028a36ac04090951aba167403c8c3919ea18ec31c8daf075e0e9c6d9854107f2369429683d3170505160408079034a310c2d98171034a07a403c8c43010242546b2818f1d9e099c7be81451ba20ac42068219018907a6033806b197e0ee46e241a5810242547be81a5078a171405c8101212a3b3c1338071028a173c2ce86c90ee21d2c2e6857303d1171684a8ce901ee0eb46b343c5810242547be81a5078a16ce2eb8144878b020484a8f7d02e206940c78ecf078a05142d9839b0c6e3e4c062859d102516ce133821980e219ec3b886bd043206bc2c78200886b0e1426143c5a12a3b3c6b38413078a0e6c6b143c580d60cac06286790cfa1dbc3b087070dde05142e78c8c834b063c84a8ecf00f218dc61684130b3a204c36487710cf61bb40628161034a31042eb8079212a30b42ce8637163a160c58141a588260cac2eb863710262c742db837682e3020484a8f7d00e201e47638171187236ac6ae8cf51b6a040420884ed1d9e167442986b51b523e7437c87710cf603140748f3718d905c67c380810db604047638267212a3df431c81f702e2069412590cc83d30f2c10041a582023e420b8cb650c8a341407b84070c7614f4131863702e219146b4859d0366204c32541718c6e34b467284ed02e105160fb810104ce4254038863905223cdc1254081828a020419081e919a218e42ec8cdf0ba206921dcc1a11f610b962c78ae283d301e41d68c1c828b05140408dab010a33d40c2903905ca362c03c8c39075a35c467a80f51a7a01a412983210c6e36bc2e883b9011e07a411781b9209a3ca20f4c0dd01c207a21dcc0f500d2094c062867b0ee21af421a8d5c85cb36ac03c8c391b6a13b41d68db519ea35c431d86390bb236bc29e852b0ba22f82138c5190342130a0f4c63b0bfa17c428f85230a82138425482db05c9069631b8ae6828b02042fe85f10c6e0c840a281e91a9219146eb81a105b6069465f41e9828a020419085fd0be21b640d082db03d2339c65082b304e107a635981e9031e02141e280f5207e0ee42d98ca900ce40ca2d9d03f00d240ca1e2c5fd0be20b6c69a90bd04e318dc55741a585662aba0a2c081064207a40c7808500f205146218d491afa33fc03480f5034a19146eb827101260f1428f90170d4e1d3433f903101890f16202869a84e335f467f80f5010a18ec0be83c501c2265c28f85c50a4a3d520d2c079188601b419086390c6e09c42d9808b01f62b9435d80e30b62107c2ec8ae6828b020419081450d621b640d286fd00f204f461046fd83d2063c04280f50dfa4044386851f202e1a9c3a6867f018a019c7e58fb119511c362fc85f10c72107c21285d91a9a16143ec46fd81ea063c04280690826031433c876f0d421a6c80b851e8d3701a4047863701c2107c11582371f323cac1048d26834b07a40c780850c7605f41e280e10a3e148c29284930d36339c84b8c5900d203ac06281a50cfa32843b08fb10dde3f0467e469b831e021407a87bb0d351b6604086d9027a1b6a36cc3210c7605f4363c63712e91ac60f48d3519da3ebc3228d870d6201a40c7808518d203a4062867d0ec21bbc1e280e10a46124c0d28caf1f623f0a1e2c08f0c7218dc7b2822a828b020419081e9031e02142fc85f10c7209c436383c50db201b4386808b01f6038c20f84250bb23f2c2c287eb0dfa051433d87710d911fae6b387d98ba22d82386c081064218ec0be870c8dfb1bf46e4470d8c7209244a946d980f218dc616859d15c91b1e31b884715c91aee31b8add0c76375c288850b15b62b7c26f853a8d6301e409e8c308d3706ac4cb898f0d4e0ee482b46938cfe03121e2c08106420f1409e85b38c7218dc68143c580f218dc7608adc828b101c803413d809e01b47a540818102060c09e8cd719ba3334044806904be) (ReplayFast.packedGroup 6 0x132429c4d138a1613ca685c26d062534263b2862e9a0b0d042b14d038ab2155c01c4d0189a211f409281808aef0a042bb4cff89ca14e267ec287064133e6381872a99eb0a1c2ec4ce78112020c6734cf18112021c66c4ce98c561d9c3a24ce7885a0f6a672d08319c31ca466fc7670c5d115e20f845701c533662a3859e99af117c27a4cd584da0bac81b4ccb80d21bcc7e68f391faa003c0fa4cc98112104c3994cc7803e076a661c05b015532fe3278d6d065e3b2a65ecff30dd932de1bb90cf00ed32ce033849d0eb23b640a44cab84aa0bf2654c60903c1329612a904700f60bf2650c4fd0301327602183771933433c6434c95809e02aa647c5ab080132360cc81529907064c159814095c703b40248ae29903010403b4c7b8abe181263bc4ff18e7182c3214c6d811605fa634c5010c850cde19c83370c0931967a081f498c30acc0a28f4703e5317639d872909dd2b5e0d88ad71e8207ca62cc1051a253156205873298a701bc0cf80e2989700f41ec8c47990e310e8438096988306840a94c3d9e6a30e600f8ecc986b067c134831905820c32618c40d1a4530b612e8fd49853168c3214c258626308618a8c1d853a0bca60dc5a50495305e18180e2982709a40d187c696cb136c2348f10963f14b42184b03864e0dd257fc01706ed2b8e1ec809687e714b40d4417781fe05dc1f980aa95bf181c3214add8a52125c0d4906d02852b6e24e814895ab11e40954acb8376076a55fc02903b52ace157900c9563124c2b980c4955f090c32149dd89fe190a0f1c1bd03c526be80a807692db0c9c1bb4853a032321a199c0ff07e202b2198c333066218121fbc05904860fdc056484780ee3d0c36d481380a23b323f5c1370fb314040be42d982aa189416942d185a217dc16c47c581063f823e0c0691e651eee0348d9c8ca70984329477781d23f8a3b9c0f91f091dc620790ae8cb701ac32d476f830e3e3a3b4c0f308611d8620590708ebf09cc860427d84aa09f23aec06b20451d662088fbc8eaf020c844475180ba3b7a3a7c6371dd51d360398ab28e97061c86247478812435a3a0c0791d8101de032807682bb02140ae41f380d207ca0b1c08502c50de6035837886ef01ac1bb4095810602521dec08907790dd6035837486fb01ac1be437b80d60dea0fcc06903f107d603481f48293019c0a4414380ce050a0a3c067028d05060338140877702241dd40978106025a10fc087043d0f0604483c0843b021c10e473d80de3e8a39dc7690eb91cd63b4873a8e031dcc38046518ec2194238fc7610e3d1a263b086888e671dbc7c446498ede192237bc76f0ded1cbe39a87328e5b1cd439647198e6a1c62382c7350e091c8e3ab87468e071d5c38147218eae1cf232ac7770ca91c3e3bb87408dbf1b7c3a8470d8dbe1c8a37ec6df0e1d1ba636f86e88df31cbc3a746ad8e5e1ab2377c74d0e411a9e3a686a68c9b1dc432646e38ee21b8a355c7710d5517963af85e48cab1d642f240198caa0062328c6510031193632680188c93192400c438781de01941c346dd80d2366236dc10f00ce3dc2187c185061d1b66038905e8d93023c77a46c180ba3b92057c08b015d02b604580ac83ff01c40ff43c981220f221e6c0910799080e0388202840301c4100420580e20812117c08f045d089e04782268453023c114422b811e08aa177c63705dd122e305848a82a701bc0a9415780de055a0acc06f02b102ae04580aa8153022c054415580de05522b8c6090ae112463058490891b182c24644898c161222247c60b091d18d6303863485eb18dc17a42f18c6e0bc2176c63705d91af60468eae82d702340b5416f811a05ba023c3b3008d0ee604783b88d77063c85846b580f23fda103c071040d1ace03c8c4a8d6301e4623469f80f2310a34dc07918811a6603c8c3c8d2301e4618468d80f230b2340c079185119fe03c8c248cfb01e4610467b80f2306a33cc079182516ce03c8c1c879701e461c4387a03201da187c085021a0572116c5ab048d086e12a80f504ed0796027806f1e95057e2d583f8828b063c03482b3210901fe042807e818b01cc1c3407f82c6087c835869e80f71cbc36e4047810217f42f880471e5a1a32023c08104d2022431b807f062e0c3c0c1819f03460314116868103ca0a1c023814505ca020403f82690c6e0c5c18780c503ca0a1c0448183033e068c1168681008e051403d821a808f01e40238c1a80f70204134863700fe0c5c0d1904900f505162fc85f107361612062d04b010201fc8248d5a817f1434541407f810203147928145020201fc04783cb077101ee03d8cd480ff051406280bf00fe057a172c637163d057e31d817d0c6e260a05fc0811e4a02fa03fc0810be217f406282d7033e3c94134863b0bf218e40be807f1f6216142ce8d311ac615e43e289af0f8e0edc1ff899c80ff42ec03f863b02fa16cc27687c080ff01fc2ce8ce880ff02040a285f10bfa031416b819f1e4a01fc0af421b8b62400a0afc63b02fa18dc4bd407f84d204040718405011213b41db8d531ad23204034825901d23f8c01d807e828b07a4062c08104d2022431b8319216a0c4c68d80d101ae032c0d1814502be18dc040826906320c4c06580d7018a3cdc10d42b1888e0fe210dc637010209a418c831301960b9414640c58562020431b82690632)) (q (ReplayFast.packedGroup 6 0x1f240e887f6907b43cc3e98089010616a42d2886f19e21d2438283dd07b60d1c214883d19fe219c87a850b10b143ee01183cc99ff190467f50f98f56141c87a50f78af216143d350f5a1e6021404490f50ffa16843fb8cf10e921cb427987eea1eb021404485a90b4a21bc67887490e5a13cc42c50f390ea16943fd50f1885a14ba877c2eb064143b604280891a26215a3d5c5b10f5543ae2728540a1d31d9c3164831836e07fa3e9c7d30b52169c3f147d38fa620bc2d587f68fa743a42d5883119e2151c3a2873521ca1f4a874c7fb19e2151c3a2873521ca1f22873c29d05a543960e88564a1c7338475550e189b6122286fc767062143761338204a1b300cc00f81e09a1f343c00080111931435e15d8202a1ab06dc1014ec78ba63b1c31850d381e2196a868c60305ad3d0e7a18c86996f0c9c1bc465b996e196a7e9c1b51fa5432e02e8138a1930d1c76f50c7820a14fa862c1010525430e0908f12a18314b421b50bd8362097c0f94c9581f6325285dc051026542e64aa895f068e255a85bc2310ade42d60dc81dea167181419890b18aba00e2364c1bf0d9142be211851ea15725140e8895ea1470a342d28292a08713f482142cf812201bc16782cb1e1e181419e8038a14317cc2f585f90bfe3c3c84ec2670401425e042810f031a195a32ec08500d612540c8865d16053eee30885451f7618b281bd0370c591e7e3cf84d1211340943d94ff98af23fe2842c5030301420627f848ea0e717b42f384c69a9b117c6a650718a6e146a836c1db0ae141ae1f48642a0d3065482fc49d0285417632185d505212afe00d8abea0b703a404b4c2989f630a282cc5ff091d415e27f8469091d414e28380db01ae01cc037806d0056009c2fd85f10cf635b478a84c7093a1d04420504d8c2618ba825c1b50f813f9612c8fe495af082c56b50459e360c42821c5a50c8540f6036903d0d21410606c80c9052540f606d807100da00ac6b68047808e1a7a81cc62b206f19543b150358de23f342bf8fd5001a050a819c5ff0be6130a3bbc0850eed40c612f83b4a05f188480c502d8b56029c2014dc99b92321a65bc017000a32da814c3d106e1409e1438322a04b165c2c887af0f4a16bc3d45023997a025a80fc1e10b52190a64ec327193920860e888209be308241058df0a03301cc03784690985404e37183509bef1e0c809878c9bc701cc037806d1bee378c24c8df4a02f07e47a38148a02707bc3d2501184620a323fac1d10fe93986106820b1cc127762d189dca01f3b3401081fea017199c37890cb06e932ae0c48caaa013094c3e0465b8cb607d2803c22f053a0bba7fec199095a05527fdc1b11ff309840fa4ff7826e04c428084889feb0ddc06181f49fe310c44d7c9af0e151bee011802b006200dc2da848c8777101c1e983bb06a21b9437d4fef8b063cca7bcc26f1ef13fb61f58feb865e0f2237fcf0f03fd1be61de85cd0df21bfa7f1c4ed02c53f860c6810f02913f7e0338195208d3f6e2378fd9867a18127ebc02102613f4e12c81f89f93137c29c8ec51d653f1e226853c9f8b05f465081151e253f0e19e83c89f831c8c3954fbf82aa0b6a7dec071040200bc0714fbb8eca1ce42b14fb98c6e190a7dbc4690c4a18122f0c5e105593ed62a385629f6713f429e45698bbe11dc2b44fb18c4a12f27d6c50b09dd3eae2d580a704913e96739859d1cfd3e8e09282ac98cb319403b46358e361282271c4e30c693e8612c87329f3f00bc0ff4f9d888a15027ccc5e50e331c6423d4f93811600b400e808d026e05fa7c8c5a10c853e3e28183fe9f13022c00e808f005e07841254f598116023c12482450b523d627c3c4e509113d96045808f050e3d927bbc08b011a3dda21ac62108693e162a385649eef13f40be47b982f21ee27bac3b709dd1fae1db859e82f3022c016801d011a1fac0bc4f718a0e13c27b3cca904953d962d282489ec7092c7acc01d005e07827abc50b09e1311e01e8c468c6b187431a4f5384d606fc1004f4f9e8605027a5c2671e653cde02d80ac838b07140e386049e6706dc1004f2f88260cac2bc837c9e5315e41bd4ea5811210443994e5580ae3c92729ce530a4e14b472a4e539d4a14ac7294f2581fa08cc0564f2384ca08a2113c265046206e41134f1ba01e1d8a77ac5471d793bae22f84f09dcb3aec3164ec580de3b1276fc5470ad13b761ea83d31c153b1e32f876a993332641ba4ec580e612fa36fc03d07aa025a362c6df0d893b0602e81369d5f16741de4ddba10e025256ac04b15a9375e047826d01c5375623c84d29ba3042c0878dfa9b9b0fd405685a508b1372632686628cb3019c32c4dc580c215bc0f04dbd80c200e26dac55b1b67188c30240af8ae2169c2d480ae9b5f061c7d08146861b066c175826d061936ae17b8da9842e0bb214ac0fd01590a3e14a80cd051d369617f829d05d935162818d449b4309a418b4d999b320c8a6cec3d30a5d366660985409b2b0bdc18f4d918a8a15926c5c5451fd504ee27c8488826b04ec00f81349afb17c43214d6984da0c526b3c7350e89359607f80ac9ac71c0c1ee4d5d8a1614c26adc7650621355e38987390ac6177c23d44f78a2213da6a9c45d1a9b1c4c23d4d498c12190a6a2c0a70301350631284c69a7b11a42464d3186c61242696c4690915349e1b485709a2f) (q (ReplayFast.packedGroup 6 0xac680483989c2088410b83b312fa20e42c4885510b62cb459880a70a06085c2a3859f0e8a1d2439a872d19d22cbc2258d050fe533a6689815b02f92cb630780a707661c544bc8cd912ef140c4bb84c91252112c29c497788be3ada42dc5890a0618dc56f8b390c6e0ecc38a8cd90a062b7c49b4855844216244be8855165a183c28182170766216c22587f30a720d042648ed490b7085c1d98b47169213442a38ce88b130a1c2c48fb7005635b242ac5030c6e2b7c42d858916a120e6270822110aa25dc41c8589166925de2818977014e0ecc8728979125925fe268897f0c614396281863715be25027f1c1251a89215611088550b122d327e3c2e71a213a8e3b2897f0e863a8a38ac45f014e140c1d987450e921c543968cd702b605fc092847f06821fcc20d8fe29f07140c0488fc702fa3ecc0b38f82a187151c26890e499d333a42cf4fe39ada05fc75cc035004604da75bc62f0eca1c4c393847d19ae04940ad817e9a03036c6b64999867a35b24bfc5030eca1c4c680497d8a0625ee31b8d4892f3117c28190a10e521c546804977889625a63f983a30a711626053850301220a1c67a8fb707c2113c7f1816701c51386771821707662664747898312ee25ec27085430a9a151c4c0897f0b12161430489870be23fc475b897c89c3117c2cf87450e921cb427790a10a2225f44bc8eb909c2261c307873b19be0a642648fb112d140de2a68611206d1386270861d0979300e11780371ad926661d990c31806266488390f31345441e3048637220e271c2d889b11fe23adc4db49c78b62271a883c9c50b7e44162c589c2a20717fc2f984bca203428439587230fde162c60650f98332046c0b545e38bc611f24cccc0321860ecc4cc5007a1f2265a4ccc223044222342d889c9134a085c4cc89bf1366183c2a3845f0b3e1d143a4873b0e5a0a6466b897302b60bfc80350fda1fa26da87fc7650c5943f64d88ff1138d43962cf87450ece3c22857c2f702b60bba601d0c30b2a18dc303864309f6085c1d990fd0b22437c60190f29f83151c8724c038b6242bc5f38c0321423f043f750af8a8e167c3a490af136543f62c889c0a1ef43dc5d749c1938a16dc4e050fb820a0a4a87cc5b1133143de2db8baaa1eb3b341d850f38b62269286fc5b121af16fc5fe50cd8b6216fc5d650c3842e0ecc7e285970b26265c85bc9930a8e167c3a290df13353bf6315845f1df942be39690a188be3eb27f8c45f1f5a183c7f84ed58c1e3b5282dc45f20b6335a84ac9470a8e183c10c505b9dfe11ea5e0c5111781414e17b9044a07b01840f04efd9dfa3eb2816c0f91a45402e28590449fff151c10c4ffd804607827f8cefd0c593f161108091050e3edc6b6802b065e43bc7e28fe307c633d27f1c6370c86100c2f7844f182e0bba7e2c2871f6e18dc048809f07da038c32183030bde0bba7dbc43d0bb13e1e26884809efb0a141264f79888e1fca78dcf1b0c5d14c6286853089d313a429c4f6786be15c279bc36d1e5307642b84daf80ce36ba78ac60f1d793b5668487130e8611ec751c5df0b3d3a3e0df826b045d3a36171831e9ca70e4c728c5850b3123fe26788fe9c730d842014e2f8b7e2c2a716c4c91c5a149c2968e5308f238ba716ce2d1d4614a47284e2d88f238e42948e2c9d1703cc7f846f988261be272fc4fd1f892b760c58adc9c5703cc860465d882a197270fc63d1ecd3876079900a87770ca41dd4e1981de06a2659c1951965318612f8c609c2f10343b9477181e61dc26f6c267201d37860c88fe29b9b182c7db4cff81fe373266ec4171e51336e08290cc999f011404a44f788ca13da625c0ed1895333612d907a8ec303dc3b0427d81ea09f23aec25d0eb91d6603587588eaf00f43ab4c8d89f23e1a559c1c121ad219e03090b690b30674857483d833a05aa3fec04520b51fce281902c8fa7067c7bc47c982363ff23d5c11b19191b3e0808c3c80f301e476a416f810a022466e8ee319b6021c6679095199a17e42f890f682db18dc0b7803502da037c6b6819b01010c5e31b802901b208bc01380d71e2a3df4037806d0cf616cc08780730d3600ac06d8d6d0d3e103c81e80710d02094c82986b30a46124c0c680811ffe2acc18b43db833a430a11dc57d214105de02b8176817b16942d180bd019e216205ec5a30c9d02c63d58089010643e4879823b0fe638ac3e487fd0106021c0448e1d0fa602c400080bd017616a411c823510de386470f8cf103a209e43a486cb0d9e1c1480a86fd07b601dc21b8de10a4e0ebc71447c984761fcc04180890b4a16843e481dd1c311f262d085a50f911fce3d590f9107a1fcc3fe47f7865e123a3f9c5a10f5643e441e823b0fa60f4404180870fe6193c0708229006e0f323f9c1dd0f92385a3f7c54d0b3d196e2bc865a84771eac87c88670fee03fc320853d21e608ec87a87f30a161fba387c0850112021c392870f19e2167c42885df09e91fde879823b0ffa1f4c1e880ad00ae3cdc3208085011216843fb8cf10fde1d2439684f519ae116c24787e684771f4c320863d0c7202c400080bd0176022404180870b5216945578241047621bc7478e5f1d1633c40e8874904f21c1436586cf07b6405437e8077086e37b429383af1d19219e3d590f90fa60f4443380cf0c9d219e3e983d1107a216687d80ac8f93) (ReplayFast.packedGroup 6 0x17641418a051472185431687650e7229e47e089d2940b3b8c6d2911104521b240198037038e35b406f816b0a26179c4bbc58512ed16262d185891f8a3b5a2c4c2870b4616224c7c6d9017a3b8c32783cd01c2106c01b833d12d208a44c789691501263e20d8da512d228e430a841b12d2369407083b3131e1c3c2fb862105e6056c87f872714ea13d42328a72931f25a44bbc5bf14f525a62d28cf48db302f436c85870b7e2cca36cc0bd0db22ce43078547043227ea41ccef11e11207e1a087188fdf0a7417a47199dca3ed236cc0bd166113a626790e289c31c6439f41bb83a2273a05ec1bb09c213a40dd85a30c9e106c32084e10b4a0f3401185a1006a02f41d986d912c614e42648933151e04dc0bf815b20b61dee1a38a6e8db306ec32085a50b461384327841b0a72132436c85471f66163c8908347221a445236cc1bb0b4a168445e44e18b2e06ec2d283b30db20ecc0dd85a50b42168c32783cd006e038411480df0c7a13843f78da5148e183c40f845f0ef6151c5368a3f068e0a6432a85690e2211fa40fca8909a2183c5358a3d068e0a6431785690eca1c4c7c347ef806e08a419e833b1dc61fbc38ac715062a0bb42fb870f83fe1612270ca05154106ee2cb81bb09c21c3c2a98fb312c51c3e0dd84e10aa633d447544e1837613841d986d9951e2a647f88aaa89c306ec36c84e1050e1c3a36cc64f083633d436c470f876606ec87e80a7169a20e487246d987662d345aa8ff116cd144e31b8ebe8377165c4bb81bb0c12144c83683cd09f63ee2289c6090aa63ee427e84fb0c9e0f3407080df221200d419e832f19ea30841188570837725dc2a981bb0a25154e20d912a8a273b5477183b30c9e0f3407080df221200dc01a8325067a08a42898fb312cd144e2a985131b4a1b647d9816b05e617dc2c291168a27144c264853909fa30822a9cfb312b506ee4bb81bb0766193c1e680e101be106c01a832519ea154c5a8845f16ba2cac4cd872109fa345a2a9c9690a26132429c84fd1842085c85b451388be183c7848cdf0eca1d8c39487130e1e13bc66b847d0a2604a409382a902ba1d6c7c685530a8e207c00c4969a21e132429c84fd131d06ee27d844b12d206ea3f7c97907662d245a3860f152e356c2a6845f0e4e1d0c3ad8cd7224e1fba5a4cff10b7e2a324bcc5bf16c525de2c983b312ee25e45a48aa1148f2a4c22f91290a8e1cac396872319b2085c6d28a47053218642f24b498766183c5028b490ef636aa77ac299207136ae2a38b57843227625a4c5bf0b1e2a32534c3471aad28165458ff115291dee22f85470c1e428428587290e561cb439d87230ef60a5c66c8dab1e191c861a387210e2e11ea4bcc9770766297452f8ff114d125de4bb82872212138432745899f5608842c444e1837613847d54977940a25dc5ab83b303761384053824b03962d745a8912d214125de4bc860f076606ec27080a70496072c77a860f12ee2f6a4bcc60f076606ec27080a7049625e40e58ef5169128161d98efd16ae2d745a890a10e521cd45958a0521913bf6472860f09a23bf4887cb490a8e443c590512d8e521cd476f83411ef144ae225864ea24f085c8934fb789f63eda894ca9321422a6a893c15b052e0bca610c16b18420bc2892ce0d093a38526f6c1011bd9448e0a984c69e7b085c66c4569868e151c1558569219211d479e51218b4616944aa511f8c3e0b7416944e98c8213a288ec5450c223af288dc62305ad1c863908fb4a23310a42ec51178b7e25827ecc33b1fb144562df8aa689d311442745113899a13445df506d806e008c8365111853a0bfc177506d867a0cbc8364a0583a22812887c347221b158c885cebb1e11442620d85d88ad318bc3b287390e2615a423d49bb8b1e26ea883c41b079144060e88a12a1e707444a350c397f2132c5e74f83868e3bb238ac637053a36d20ddc59309c23b5c7c183ed0492092c14090d90e2a308406f819b1ada06ec7fe4c2182d6308238ac2ed05e20a8c38a81e09f073e0c7dbc44b0a793e0e2708ed71316138431b8adf1dae0ecc4c8899b1fe2263a76bc637050e091c1248fb707da2abc6b685ef006a0bcc176819b02d53b5627d853c9d6f162c3d34ea38676048476b8d6c87c313fc1f0841b091211ac6b64d058c421612680c4ff0c163ee2674c0910b6a1224245832f025a00e2601c51109dd30066b6841b08051fde048803902621fda5fecb4d1d562d025f8c0351ad92ed62868bb48e2b007c011816b01be35b2270c4e10a06029c38a897f165a3c4c0bf8ec1026e09340108b9784ca08ba596c033006a08bc0708d6c92ff037406f8c0290ab066c189483992f22d523a4cec11e2605fa38ac4e1107225fc42a8221014e00ac10b83b31f061c543a4858b21991d260538503165a16c410b8ba7174233643a4872d19d12cb62d88b968e2b029c0158f8307661c5459685b1014e25e42df858b17f92cb62d880a707662f8430784d11d4618ba38ac0a707662cb438a8cd90b6225e45fb4b2d8b622f9c8618be092ff21544bf86370a062b7c2d88bb292ff21541108637014e140c015821707662b7c7c1897f12fa16c48808c0092ff18dc2818adf076625fc38a859f0a8e16c4603497f8c6e140c56f897d8b622fc242dc2990559215687282211212029c0158f83124624b422f897e8057)))) (q (q (ReplayFast.packedGroup 6 0x151c3078a46939f43243c4829d146a151c30a8219139d272e2458489025e1cee1aa80388e5343243c4829d052e272c54191150a8e183c2d8821914e6291451d8b4908ca28dc39d83b70e523aaa539cef508ca27524e5c7892192151c14e8a730c1e08644e589d521c6274a54cc45f20711e263c48a991536151c5ab4a9b8f122d4454d4ef18c4218142adc55b21610ac62d1835d05612d5e3c4860f16ad34b6288844e92f70d044bd48bf86b2123a3c4d0c9221e134426491151b563bc431b8789116a182c28084691a5a122409783411f7622fc31090b2a22b133c45b510f91724324887850b0c1e18bc22785df0432277a887d0c9221b151c30782191125442e31781118a16044287ec45f089f1d943b187271d62113c2784d2381ee348a088c7631d6204447864ce19e360bdc177815b19c13c6e3078f1aa1d3056c67250e5a21615922b4c62f0eca1c4c1a3856909012a0e547860f0a8e08644eb4a3d94ea28f454190e388ba3bd2539c4cf09a229ca31ac6350ec533962678ce4a1c3136c69650c996a2231285bc5a3080542be83384309dd7151c22f8ef499c333847754ef58c2a3bd275dc62b1d763e12850c4cd122142562d18512a0db1c6c3b1505b842e167a2e3c29d0b8e439a520c3b7148136ae0198daa8ceb024433a50058b2e16b25a8c59716a223027f8c5b114fd3f160e8889292f3230431b850312f216c44614bbb8a1614345dd40bf8a1602fa7d3c50b0a1a243a52dca5b03a53cf6211851a8e4710e48024717876e0d1c83e905b0e2e056c3918f3d05e5138e16f84e29f030cdc0624d638982130c212851e8e57358c3954d9d82f605f46b4c057026d33963098ce488b3037c22c4d4d8846193a66fc46f0c092a2e20d864e8d0f1a1c3764a5f85e635a41774a5b804200cc7c0459b8b2a166a4f1c42307911cc60ad817a8b37166c55585931559166e2cd8a8b151d16860dc8f228b37278c2d088bb14b6297c2cd84d10c1e337c31787310eca36746a64a5fa222056c52f4d9d89a2142c6ce8ff08b43168453e85b10b2629fa537c10d02b91c0e38187168b37117c2688a3714de0a6430a8ff10c5e1d942cd875a82bb05747c6801894bf134452f4db388be3ad252fc60f1f4d297630485551b65296e52f8a6514b629747dfc3b71fe13e9e6708f5788be3d5a7c8cee309790db628185a70046028c1b68c009f0f0a8c17642b78532185415b4f81826e05ea546c0d11519009604680251da93bf601481c9044a038a778c08d005e074a772c2ed06423b5e13280fd05213b5617782f1011e33d26d5c16903a5345e067851a99eb0a8c152803898db02346364ce981c2033c1484c0198021002601c33f00712ff60958f3f03512f1e3048f90955b16c45564bbf88d214048704bb580ce3e9a5a8c5911f012d1e2d88a90967f11a487045a18b422cfc2df85b10b162a9259fcaa91657162c2a94a9d85fe0a747df497b88b612223a9d0e90ea5168628085a112f52a3606e81a31df52a2e2df858b151913d60ad84f49483119460149e38c1218dc2d38ebe931f0cbc1e645538b6e2a8a05ec62f0eda1cbc285852e805702f42a9802a82230bdc746402b96a2193c20d8111017a18dc4c785a512d200ac52089e315bd2906327841b12d22d9a015cb510c9e106c4c78969022200ac5aa49e38a02265a015c1110c9e106c4b48b4d0c9e106c4b483cd0676008c01a803701be00ac7718111017a0ecc30789970a0233a4264862f0eca1d9c393858917fa17dc14e9122931f044446049798b462b7a4bbc637168d1fde2858bb48223165c088471583a227622a9c4f90aa614f2088c11116a2193c20d871512d2163c4bc47158222163c88a470f8c46157430246d983a2278a35fc5110a162f1a2e3c6c905d9161e2ff85f51655074e17982ef04da08a2088c02b017a161c5a4864f079a106c01b803500460cec08884f91f661fda088cb49079a00dc32780e1083625a41148da5065e0cf419d832500461b640158ee30c160ecc38a850119d2123c7dc84c9024a02c44b489770a8e25a430785bf0c5e08643b287630ece1b443a186d319b2171c38782990eb60ab40e781d320f61afc8108fe50572019c08886508e1f290451e8a3f0e1e17dc2c449778c1e18bc3b38a8b152a16242df85f70e1e2a7238acb490c9e106c4b483cd006e0384114833d006a037c771816b22220bcc2fb870f083625a488b458796a2193c20d80bd0b0e13e429e458796a20f3419e833b004600dc32780df01c200ac77180bd0766161c84a850119d213244bb860f0b7e342401b860b0e86336410b87150e4e2d2c75584db167d161e5a883cd017a182c2c38501131e2d762d28fb8931f263c53045879326161c4cac5bf132925de2a3860f12ed2d4605e8b498b4634025a3c29d1b992cae0fe8584952f14445df4a7b9d7618aa523c21913952816310860492ef08644ff49478c1e08644a3477980c2017424745898a161ca43bc8d13089f42bc78640bd817a113c53e80bd089e25dc2c48b34931f16848364977817a113c53e80bd089e193c20d85a519ea2cd2227c5970b26113a36cc5a10c9e0f3420d8cf520d9113e36c80bd131e162454085a30b1202f40158ee30122281420d844f07c635b47dc8037067a17bc2f38a4706020bb43648976948f038c114830305d928162d18589017a) (ReplayFast.packedGroup 6 0x3aac29784a1010a101c5da41118f2a3dc40888ec50fae42243cd85f70f3a3c6c67282f702b60bbc3c74f71822242247b887d69beb01cc03685791be93dc6267879a9d8b04444204e419e360acc31ac635209921a603782b31c81214e077885290831f5c286850b1081187615782e28223036c06b81110a3e3b12088c61d02221eca430c50b21f9044630684c90fae18bc30e862502221e7242fc4db2031217603980711cfa127474247d78fae218442e859710d12176430859310ba3dc442f8f7d8a8a184410c4f718b1e21826a9cf091aa61d92432c5a920b215c2430c8650b62218270ec4091c391fb605387ec856313fc1584f378b563cda693c5a71a4d333e0748cce953318dc54c4f4980ce3e6a652c18919490ff6033903487f70ff432083fa9e1b061c5a34c999c3a15fc3a5801500063262782c7390ad53bf6272853a9dd73f341bb4ee5849a092c13f822e9dab142c7824ed19b4a0bfc730c231064138be04d8f7c8803022c0488400804b023404780d101a630940124def81f602b26f2cf690cc5374e22f847e97c711b47894a35830205f408a8ec08d7f1afc51a8be2884f14642134dab81be193c0404d0f807205a476a4cdf8c4a337a670c6370e59331e1b48402997f023404782f2972302445c84c1783460bba5f7c41f0a410a3606380d305192f5e132822a977b190c83b817c92ff03844bf4b2d833205524bfc0cf05191d264bf8b2d0e912ec60cd8f12973300cc6634b9385fe0b8a5c8c32f00712d5e1e68557065e15c25a8c143001a1cca5a3c10b02852b26143824c955b0b8c8134aab84da08ba54dc59d043d2a6601b80331e263d2406f8a939ada0202546c2d705a6067c0aa4a818bf6190a39dc0cb0e7505960b2817a85b30b641684a79a212193a539c623146e181252dc03f190d25e64bc8de51cc2395a523c2d7023e1812189c0cd01960c4a51bc29f146d0cce02d8332947b0af43024a3b894a18124e7c10b20dd25e64e78978946f0a8401c4a358a1a2ef2517ce2f1619273e10782091bd11ca639488ee939714042da8039025a122a4bec0a71f1d24767d3891d0a2224424bcce751cc237ba456c06b1a1d1fe602f81368fe305446a047ed8a06323a3d4c2e705a51dee08a817c86030c0460b472d89fa190a394c8df099a2382388c21914291be648484cd122d0f0e7688cbf07863b4a2d6c1c7099216b22f2c8b5099a22da1f2c3e50c8511362618c410979071e226815d038e13f468f41c7838e182c0ae84fd0c6e1fc422685ad82ba13be2228788889b071c272815c87eb085c1d9859e868b0334065831485170b9c16b428389fa14ea0e3c2830b9e071c0ae844d0c1e29f454784511f66141c145829708be18ac3b287630e4e355c3ad8eb109de0d1c1a285451e1a098c37c428b8c1e33845474283838e057422684fd0c6e29f4307862b0eca1c4c393828b0bde190c2d68a8f08be11f409282828517183c315876514fa2a3c145877b1aad0a2e22f860f02ba1c44315428389fa05ec0c0815b1ee20fd20e3c54702ba113427e81c7052e0a7414185e50c1e2a6414545e5853a151c51c861514690a0e0e382970a8e11347f88b470c1e2a620e3c54702ba22c422684fd0bca071c307828305163bac523428b8a8e1c5c51e42838c1e151c51a41c79b5605747bb84fd1b4a444417f86c902ce0c84141828b0452077401081c71dfa04dc22181811f6602b421185a30f5117964588547089a17947f88b4708be3bd44564711889e141c30cc4451f6517966d5815d1b4a0bfc190826504523b9423dc021026e3282226c15d08f60a5c2f7829d0e52113484a8a81155613f4549871708be151c2f286191f3117961a388fc889b11ec39485ef02ba13f431b87f102ba13f422684df1f390fd627e864307ea3eca226c29d0bde0a5c0ae84fd0c6e190c5408aab02ba13f42a3861912fa113432a85e50e221cb423e8125210a05ec1fa815b1ee23eca394c9790e5111ee3f6872908f62aaa38bc4df1a3d11ee3f687290e2e11ea3f8c5ad0c8511ee23d87ed0e52057427e863717622dd45cc83b70f16137c228843f0b5a193c6e986428fdb11ec0ae844502ba1e2e27e8a2e8f1313f42a0447b8f121ca43f6871717ae2e445f7845d068e144423d87110e4a13c40ad878a8e2f23f438b8a928fdb1e2454087298e5205723c5c15d09fa296a3c4c15d09fa25e43c4844b0b4614f43c5852308461ea61fc815d089613f41d185408f17059c5464789955a2aaa30cc6170c322b2239dc0cf0a451ca627e8637200a2b7a226c45f08ca2e5221dc44d0876038a2cdc501091505762cd815d117915a62678912869b134453c42a5899e2e4a0aec8bb0f12180c152815d0a020d34264848b091204bc1aa87a90f5a33d21a6c789054a0d3414e8b510c1e29948858a8e869b0a945a88aaa82bb0a94864815d09a229f20aec789053a4324152860f151e1fec3fc8a7d1486117c2858ef50c5e15242a587650ec61c4c3938eb120fa11f47ab8f0d069a049c0c7815c854b1e2414e82a5054617dc3018b5121921ca44e785690a021fb4264901909161224097878b0e751fb6307862f022214043f687f1139515a686485470ad213443078a358432274a2b4d0c90f120a742f78297146a151c30782191dea16c44e9845f14ea2a442b4909514d5272e26d89ca946b)) (q (ReplayFast.packedGroup 6 0x1c921a1c3431a8634fc83483d31aa2108c6a343438d560104032860b041606c40ea8ff91b6e0d1c1a187d50c9914e6143853909260d848a9c60705ce324a29cc2870bae132431f85410a71321607984371f52321a5fcc47506c114e630490d90c0e14e423a8fc68e0b007c144828722a511d630486070e0a11d42668bf903a228aa382c6090c0e182c26584cf0e0914e630483611912326c642852d0a71454e766914ea0cf419c21951519ea63d2c125514f8c0e0b9c619514d87ce0f1a70fc0370046387a8a5c65907fa452600a8374a28f0bcc0cd82ec87d30fa4721514580be3e260898136908b16947c4483581a6031c045808f05260922419c833099a134442248339066133c41a4533885a14ca8a1c45d099a11f289fc5a7227d1f66045808d0fb145062728d1ea27f13fc1b48400a27b0d8c59f4d3189f213946984c1b8116023c60d513b84b63d2289cc603197d3afe2d58ebe983b023c0468c1ca2671bd47f848d18eb223446f04adf8b4a2b7a82cc4ff06d241646934a7b94f63ed2877d0ef049135262d48d489e5316a41b78f28a163092c07e80aa9ef718243eec5a91f71145e30485168f0335cc1c68d768e4b1c9465d8cb901e6327239fc5ef005e023c00e808b197e387c3ee473781e603c46bf47259982175c65647159a4a175c68647059752074450b45678e2a2a5229ccf7b1431145e11e81dc8a2b3d8438e44758c12182c5cd81d11421115e30383df85ce33ba1b0c60708ea246c303860b121a224423c8609126e22ac0e887810992049431f83611262115c4a1856b0e7e1c144628d45030223f4049842d07bd115e303812509921e04305890d08f222441b089310c1224dc45581d10b1e24f42a285670e4a1cda1b0c6070c1224dc45581d10f6618fc89989430a2e18fc2f486070c7a14541b090b105c63be42a0853b06420c1422b43618c12182c6c68d1103ba436403081e1006e0d841b844758c1614e423a91391216182c2d88908a273182c87fc89b03a2163c88e890688eb11e423a90ff0a731324092863f0c12182c4898889120a11d4268892906221d9439385390a0e247c89bc73109e114e631f85e70bda12f41c98538a1ff183c55990fe8e4b1c94303901902b63d5c4935135a19e1e52899c607226316c44a0512f8c7e3f24071512d836244ae12981f4a2533d84370512787d60dc2891c3f11985408e076879507aa408a890c0f3217d145e28b853a8a2b18fc28a84430a713f2628a8fc8a22f13444954781824a18fc3c0510f89a224ba885c5e70bda01bc03984c28f0331b43c04575809615d2884c62305b5438e1c28d04a1a7045441e409b81360932634c60b18d10cee19d8d6c948f182c16982d7033e291c6e681549aaf355c68442c78c0a161478782c6a193088c17942c784de0b1c0ff50b389fe0da42444c17833a305a858cadf05cd423629581aaa113019407882510d253bce30985091de52ff6085818717f941de27e816a9bc714046f14def809e37ba837c0591ac9413602f8488a073185431650358a02123a80cc63f02f5196e20b865aa00b039c03b4ff1831203dc3414fbb89fe12423a9c7530ba53e7e7cf80e29f1f01047c74fa78082321a7cec20504020b147874f9b806604c27ccc10f028531ce27c8c729f2315f43024f8f841e01da7c0c16d0b653dc624c84d29ebb0cac20783769e1300f46434efb830e3d740a04eef8dd219da770c1a11d853b1607b83f29d5706fc13581fe965b046c5964ea980a23b82753c051026d3a6e210833501893a2666583771d0f004400b87c09c8b08ec7a585709c870cbc4f14e418832103429742b980ce01a415c4e3d8b4a091a70cc2730ba537d62038432916b22ec26888b49bcb13fc2014de38b6a1222238c47109850d8622385a30aee3eac3f980a706c209340dc80389aa73b4c7c84b47899a354a56dc25321a52ace39c87130ad60aac23f49e985de17bc178808f0a2616ac77d48698652013400c484d80ca3d7a424cf0f0405210601f810d01de058c6f28c86903b2acc0628f81006e0b141014811832a125c5a34805882a2c0a400c40909322c0a3ffc08f04d6038a3cac40f06560dd23bec5290316386238dc11b1079185e0ca8ada8aeb0c9c250c47906a1126e078807688cf119c08884a121121e5430b84c90fae41343b18eb10c52035c039807100de009c17382e3153a40ec17b82db0c02161440844678aea044425090890f2a185c3eb862901b6035c29082e3099241343b1871b1d62184c039807100de143481d82f704c6172416d8297093615e46fa8e43093e0ea40c984671d4e03cc3be8f488fd3199c64345758222128484487950fd2185a24dc07300e201bc7438e3d0aea126c32a47e9a1120abc846461789921f5c82687631d62036c06b85210c2e13243eb80db01ae148482687631d62184c039807100de143481d8e9b1d0a0bdc2bc82d1100216142aa8543100a1ffc2c785b1043227a230bc0710a1a185c81d4795a1121284264881d0fae3c243b6872f0fd22104297842912d221342d88848894312843cd461790d23a12250c84101b6035c29090890c2e1f5c26780711d1201bc72280731d52126c7208de30f2a03bc0c3879d099e185c78d825f09411e563ca87d685fb097c17e4795899e185c77744a18c5e1db439787630e361d94393846519ca) (q (ReplayFast.packedGroup 6 0x4fc7668dde827f0cac035804121b61dc4376813f0c9946260df918784ba380a8c2c19f02b1460e7558e02a303108c70a517f84ce3d2c10291571bfd45f6026832701ee1024035870b0dfa3f344008b0306ee37e424984950ae638547a981a11c06021c0d9825d0ca21a0c084916f02b145ee1958376a2f30e6470951778ae609ac701806722b23f342c1837b1c1945d607080dd0c8a45ce2918e14a2e3064c03382b3202e3f548069021002607e280bc00d001e405a71ac26f1c6a3802816c24f04ce09a47008e09036a0acc7f0c1f91e8e3f82655c5d1205901ee823807b055e32aa8b7c187031237e41668e08a2db04148b5c40d1c213d067a08076a2d304046ef8dfd020a384406691691c0245b48b58200a2db37f40808ddf030e021c03280e51f4e198412e8732a2d7313c62684070812102c7078e0d1c2a12c474d5169810e0964105840d0edd459e0a98df8a2cb062c6fe516389723852262c40b098945861c98e10a2bf0bac7474b518e161c1c7bf8b50a2bb01b408080e2a2b7062412a8732a2b3021c12d8fd4a2af082c70382c31c0136f61988dbc9f1f01c46278c4d1f1e01dc6ff803b036e010c01c83311c1545560c991339c0e0b0c6fc504b81ee01ac20380892096381412b91330e163f540c58187030a38546fc8dfb0236174462d90ad1c25412e8258e15074e3b74705810101ee101c1d78ecd1c26007c58f870b1f9a1e5440084931bf244ee0d08154a0970e9c76e80f7080e14ac218870b1f9a412c3ca51339f9a1e542499133030e06146fc8b2d1bf544ce12b806b0112101c07b87330e0e0ebc07b84071c262c7c1d38edca24f381410780f904ae174413c450f8a1e10da860c3191c0d418e0ac8df8a09712546c4c3af1c251dce07980768d8b0b0c703450f882e1d1c86d837b1b12383c28787731c29173612e821f0d8a1732814c2bf1c0d4066043904a9f8f0abc186ce03061a37ea7b1c20d1bbe398e71a8e5d875a384271ac579082e03e42e88e351bbe0ebc7098dfd18b61c2c7e6837706f60c941958d89092a383c70a84231bea0f2272dc579082e3f348108377002e3fe271ac0f904c2083432d4c658002003c6324e1f87a20f1a1dac3b51bf137d60c381851bf237ec842871a9b27313c62686428ee7060c2e880f90812364c1bb8fcd0e161dcc21b83d10a4a278c42c80351bf6063c0c68e091bf20b340a94d93864a3b4a6c4c2570ba2004407c840900d63e5a6acc0ef1bf9334e3d58ca79bf631fe0c28dfc8d9f0e6c70683a71c16021c13080690af2105c1938dfd1c0e1b3c70483ad06ee44cc70848818af232da25bc23d066512ae440888709a22242251c4ab09461812258c4b1096e3c3a63ac0ef034d31be45a88c498c3318471a83d71c2131861ec83d31c1d26be4d78e5b04aa39724d7c25104b6398a3eac0f3135e0a220b1cd29194634743ea8c888247058c143914f075e048c1438c610c163a9c63741718c1205c2637c63f0c0e0b9c0fb91531b36347c5fc8d1098c7061c24c814698c3058c143914e98b7102486041638c0e0a1c173816298af021c89d4869881a32120b1c8690c7e347c0918cef02c621a4292863f0bae14f48568cb1030e03bc8288fa690d321a40b181230c160a1c2e78cef01de35a48a98bf91b36175c6cb8fa718ae19ac05986fd18b61d846cf4c5b8c0e182c27590ad09263c346584c5781de19847d34c4781de321a612c2ab192521a643480f30b4a058c0208607050e0b9c22b80950ce2405403b820b1a6e21ee2c7915090d3181c14382e70bae365a3eac49906c11c9603083708a73039c62344578c0e0b9c63543ff80b61824305853887bf0f4c144859d02cb1c243c883bc82c70a04143816301de039c671906318ad058e0b285d70c12182c140828702c634946df90630462018463c8e1f2052311a0b1c1650bae0a1c22b834302c61d5c63741638462387c31f86090c0e182c14385a500c20dc41ff83df0c1201840f081b70052182c1188e1f06e20f4409185cf02c6432c6238c4d007e321c33586fd0ec23b4c63f41638c12182c70f837107a218fc303828702fa1d5c6318c5f02c61c2c8108c6b071a0b846388705855e1d720b1c5cf0ec210cc63f8405033a058a355c05f027114e6197912682cb059422bc287047a0d0e3038fc682cb0a1c2eb845700860d0431f85a50b9e100c3ab8c7918b608c470f8c870cd61bf43b0816518fd0a261e98df482cb10344f1843307a631d20b1c609051216942bb866501163d8a091c607050e0b9c0b181230226045466987050c12436468880330c7e182c140828702ca04d40be82331849058e06f8123022632c408a8cd3031a182486c8d110e0a01940848035003e00cc305828102ca068c6cf813519a6021431f86090c1605f411980a71ab20dc41e481b31b1a364c43484ed1f1a058a0b2ccb10bce17bc16a8d8903fe34dc10581b118c1048e013802d006618fc2f385ef0c0e17b41448281050e0b9c355812319620d0c071816503360b546c481ff10f60acc69b43438d561c14143860705ce182486c8d110a72366c2eb8d9701e60d0a355c607050e0b9c30490d91a22046c30490191112074443b43438e0a01042028109006a007c01986090c160a0413985cf072e321c33086630cd602cc7b586fd08660f441b8858f04020d0c65d8ca70af2) (ReplayFast.packedGroup 6 0x10c28c6c0bb22ff0c6418a5179864e105c2b983770dea19ac0218fd1988e37f277dce0b0a3a383a382d16520be105c035825d010e1a4c39986830afe198437a8efb0e0a15e47008f4b21ba37fc157804100ee45fc6fc849d2292185a382c08704ba105c77d806b20be411c79c86830dea02ec3aa919906f637e4249917f1c021c140ab4efb80d6417c34186f50176313c2b9875523320dec6fc849302aa055c150811f22ae297486c8dfe9537417c03583a71bfa382c0c58fd08dbb099c148829308460ff470790db0dda3f9c36e8e0304ba167410e46dd8846383c86d86f50cd6417c1188eab037e08d46ff8ee500820bfc03b8e0922ae098c6fc81930ee11b6e12e8a9a87fb15cc2bc8e0104ce4374149829122a216a42cc82dd1c0d0ed67a98e00828b0ff41ba40d19e723f4a05dc1451c22417c36e8e0d01a2380405d840b1c2a06840d1819d1bf238246fd82b3076a377c36d8c838afe199c85e43b58dba38348bc80d11c02051470880bb081638540d18e09034237e41598dfd033a374482f852d1df502ee0a28e1120be37f405d8e09033e066c0d18df91ba238541da8add1c250ed66418ddf0dba0e6470640bb828a384482f83b51906377c05d8dfd01a23804034818304be1a4c353918d1bf206848468e14a31b03447008069028a384482f80bb0306097c7ea9021056607e40098f4881770514708905f0dba38340688e01010a02ec6fd8199033606746fc8e091c2a45c424b917899070514708905f01a238048c68085000200346fd8199033637e47048f43190546360a28e1120be1b7470680d11c0201a40c182611faa405485ed0bf19b5417e07b8dfc876b1b7470683b50736377a1e7c1b9046208a21dac3b501a2380412f81f103da38248c783ce876b1b7470683b519b70e3470543b581a238040348183008642fc1da866103de02cc3998085001a37ec0a081991bf11b760a28e1119b6377c0688e0100d21b746fc8dfd01ee10240cc8dfb010a060c0cf8e0904be3f5480a8fcd0af23fbe643800706ed336e0a28e1108121b746fc81991bf602140c180d11c0201a46fe80f7033e382412f8fd51f9a068470a83af1c26125466e46dd828a384420480d11c02060c6fe80f70dba127470a81a3033a38246fd8dd104be0acc8c94c63875e377a36ec1451c2237f420480f71932377c6c48dfd028a38440c186dd0edf3dfc3528ec48dbb03447008c630ede417a0a2c145075a377a0a2c1451c12067c0cd81a31bfa37e46e88e1501de0e7c1c98e0b1c1a010c7a190688ca70e4c7064145828a37e46fe80ef034238540c18653035a14a41d48e128ca705146fc8dfd01de06646fd8085034238540688e0104be01a40c186a10e6610547f78e0c828b034470082b30306194c0a281471bf6067470a8497093a466c709465381a23804159818301ba1a542bf8f390dba082c1068dff1c0a336c1188dfd1c0603bc04381b50ca51b760688e010566060c06e9031217a1b740788dff1c0638141188cda876b0344700806903063d7c0428dfb0332066c1da8e08a0bf0acc7044fef81be104470783351ad9207607a8dfc8edf060c0cf819b034637e46e8905f1c290f3e0cf819b231a37e2068c76f01a2377c36283ce81a303443b78dfd01de01940d08e15033e382440e818300ee40547f78eab1c0610648ac4fef8d8a1dba068c76f01ba035c0688c4f189a01040218dff1c1606dc10081ff0c460b2c0a58dbc8edf20746fc91911fde1dbc6fe519da05238228c8c3cf055e467c6fc500f8b0608027f7cdf9103a060c6ef8dfd01de403c7f78147231f15fc333807ca267102c426500f9bbe46748078041231e37fa807c81d0ede03bc0c1900f00ee00347a7500f80ca20740c180ef0ede211c7af8dfb04c6066c7044fef9bbe207406e8e13092e126470a8e0d033a37ec6fe80ef1fde1dbc42380411bfd0f3e06e81ff01960f3a40ec0cb01ba207480791332342464440e51a38d2e1bd41bd51a181ba07fc01080cb1d9a20728c8d1a10ae6160c70683a71c160abc6fe8e5d082e0c9c07b919106ee3824378819b034615fc6e886171c29468606580dd079e08028cfcdfd075e0e9c1cd83ad1c26382c7068e1118c63b64400481d81ba377c8cf8f33040a37fc8ab8df91c0e0afc40e519fa33e37e40cf81a1232e38228cfc5831c1a105c8d0919f1c2a068c40e51a19bbe032c06e81ff036e37fc1078e051c0e4684149858d05c146866ef8e07041e381418c881d903a37f28cfce0d093a15cc0c182af028e1a5c37a9198a33b105c2068e0d072238428cdc3911c19466624e837aa32f191470a476f855e3aac701825d010e03740ff81b71bfe008410280cb1d9a377c3b784170b06383240ecddf01de38240c180dd00ca207415788311d5608146ff8e030b06383420b9195a2b240547d3481d9bbe03bc70480df01ba313c6268e0704c64644706858304023d4c40e8e03092612c40438e15083236ba8c8c18304c6105c8c8849d1c2a06746fd8dd1232702147a4519187fa36bc04380111c060df42b98f52a31f377c07780dd036e3fbc7998e0d0ae6105c64e8dc51c15463636d8dfaa3173aac0438e02a31308c4148464d855e07fa09fc1bf1c06021c0db8df9231209bc24e8e150346124c2b9873b1bfe37e424e8e15035e00bc014802101c6107c2118e111c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304c0828e091b720acc700434580fe37e42c08035068a031403f839b1bbe417c2498df90212320c0a1434580fe37e48c88109080a1094210841d1c2a383c70881950112417c32c841d1c22417c03f8df900ce10142128e15032a46442108e0f01121ccc33084971c260e2c1cc8e0b217e377a0c7c07f1bf24644084818f080a1094210841d1c2a383c70881950112417c8068497072e384a0c7c3450afe199c1cd8ddf0d9e38040c78e050f77207485e418f8176063c133917c8d9f0e6c6ef83450afe199c34a8f3923221a4c85e8e050172063a349c20d0a7e00140f9434580fe37e41a28581830e37f21a2c07f1bf204240a0418f80fe37e40339191021200d41a2826704d209947008e091c06064c043818f0b023f522bdcf471fa50d1603f8df923220424013802d0176038c8ae80e51bbe37f40c381411e9215fc00087e885eb099c019864c831f3dfc810814915623f4a0abd00d023f0abc101407f868a01fc08d8dfb010a047c08e9191189e31340ab8e0504ca099c7018e01031e0bd43678ddf0d2615ec70646939c0201a420b8d5921350bd603f81571c0a099c700811b04d2099408e82f50d2638342bc88d68d2701fc0ab8e0504ce38040348345023637ec0429191031e466c84d8581a0be45820c7c07f02ae38141328e0304ce38040da80e1232200d47f3821f0b3a46820abc1571c0200cc08e811f189e313470382c3040616047c8415782ae08347b1827d1bbd055e40e818f1c2a10640ab8ddf1cc609f61cd8e0c82af0d14034811b1bf602148c88fd51f9a411c79c80bb04fa38342bc8ff90f76005c157837d0926055a13ec345023637ec0429191109a010c66d418fa33e01a440e834500fe046c6fd8085023e04748c88035208e1b3479c818f1c121a4c6ef8dfd04fa174472e4693868a01a408d8dfb010a46447ea807f01c200d43498e5b1c191a4e25c80c50ae618ca0c7c0e104da380c0da8ff9031e38321a2c11b194d063e6278c4d097215ec062407f831e383c03f8bf0831f104c0168027017601fc07180e523263804034811b1bf6021408e91910212063c70686931dd20d1470a4693882600b401380bb00fe038c07291931c02046c6fd919102121a4c8b9418fa32638042bc818f005a009c05d807f01c603948c98e01023637ec8c8840f18fe3a22349c069010a0d160c886931f1a37820c7c02d004e02ec03f80e3031e38248c98e0120d638341cd8ddf041a381c70282c106320d12835c02d004e02ec03f80e32326380408d8dfb232200d42bc8f631c0a45740828ddf1bfa38440c28771234130d61608e0680ff063c70491931c02046c08e91a920d6469c03f8e0d1ec6381470382f3186901fe8c98e01235241ac70181b5023637ec8c88109084a108470a8e0f032213b42ce807ea34f46a48358e03023637ec8d38e0d084a108470a8e0f09da167451051a7a32638048d4906b1c0606d4202811b1bf646447fc85790d6e406437a8191234e385419591ab8846383a8d4d1a91ab2377a8d4d05f1cb941ae0c78e0920d6381c8bdc2c119a541ae20291931c0201a408d8dfb010a46446278c4d1faa3f348bd84211c1a15e48d383271c1600d40198229079a16ac83551a7880a0dda8bdc11b1bf602148c884052326380403486931f1a3f547e681091c1e378470a84251c1a15e48bd51a5881e46866b68e0e831f009c01680bb031e039482f80e31c22107c8cb519b823a046c20c8417082638547068e0f1dd23a6a0c7c11b1bf6063c17b91931c0201a408e9191006a00cc8cd8e03036a468410f859d1c1e3b4c8cb51a1810a46447f3909b233f105c8cec4131c1a3b8c707519b85de08ba8c9c6c5232546660198200a32700cc0ff51919d16093c01981ff1d16098c8ce4e8b84c2380270fc19719a60b047044c619bbe149c205905f071a382c85f866b0dfa387c3b444a3817605521dec0650a4e102c82f87330e0e1da470f918e838705546fc41c1877a313c62684b11c2a07040e184a31c26149c0df8e03071a382c7718165881a10a47078c61231e16741948164877b00dc0628e9b080a10947078e15077a38040df8e030b3a0e5c1cd838d1c26377c7058edd0a4e0ca40b28768877b109470a840507791e460c584c4877b0e5c1cd838d1c26377c7058edd0a4e0ca402187691d161c2410587911bfe0ef40dc859d1c053f86130849d0af23f828bec40d082e104c7088e0d1c1e02443a65169830e000c1c34c5b8326019c82f8c5b1dd6198480a80b3028200341df4eeba0be321a62dc19300ce417c000800302823dfc1dfc40d077d2a6e0348e03010e19843998e07108738240c98df9031e37ec08d80bb19a60af41768f128cbb105c2bc83768a7f083424d433b9c1a0cec2b985791c020ebc7a58e131bfe45f42db8760867714ac2838e0d064e102482f842901760ddc7e6870b0ec20ebc709853f092a16f43228a9b0cba382404388431bf6380c25f82eb1e610b3e7058e0d064e1024035809120be02ec2118dfd059e01b4080915d1b7219941348e011c0638242bc81891dd64562167c0910846383470580bb189e31346ef8c5b0ae615e47008f4b04ce36e46ff80631ea643741008e03006645a419d82cf1bf1316e204905f193921a682f88691c1a174462d48699c1614b41cd8ddf00861744434518fa0be10a47078c61080e) (ReplayFast.packedGroup 6 0x3f520d5d1811c1d05161448e0e802309f41678e0504ae0eb4708905f1bfa06ac6fc8d890812061c24c81450022452a167c3a71c160eb47088dfd0736383419d904b1c2a0b3c70741ab9cba0b146fe80050176313c62681ab031606240c28e151c1237ec25c84bb1c1a412c70784231bea0f2478982e91fb50b1600284a2835709f40d583a71c1506ae2048dfd20be001419382c5215a385429581aa858b0c9c6fe840920be384c29681ab9bfa001405d815509260dd437886a7035505160c3849902890706204896c818b0704807407b8176109403d826706fa3ef203dc425189e3134702807b018a124c25c84b11bf21eec33080b305890ed682f826f04d638247018193010e0efa162c20304020abc13781470326382203dd05f064a0cb419a8e0b1c1e101c7a98e030ba20f7a016ce0700f63814133825b010e45bc07782af00e202ec161818f1bf238440168daf18ae374404683c50e9a4492016c105017610140168db880f7096c10b808722de03bc0328273058a083c6ff807b036e0ed46438071000a00ec0218e0b17220e34707840f1c190ed633386a718e90b168b782af1c0a20740029029076a381c16182c5057637e47c791691e9d0ed604687ef0f990df686e81051c220bd6703818f855e0b0c15f8df918b638220abc0411fa10526106881d202a01f2090c66b0dfa0e344348dfc823f105c12b881d023e380c04381211c023d8c32d41219c26423c86a8e09058637e424c81932295047e12b881d023e3d4c7b18e00823f196c1da40d182aa054c25284af147902d61cf8e0a80ff062c752402d8122383c2078652803f1a9480a8c46800b00d40c78e0d000a10148d2400585ea385405a837d024200146fd818f1c1a01fc6fc801f004e00b470283c51c2237f464c8ee71bbd00b60c78e0d005a38042bc82f51c2a02d41be812100fe37e48c88f630b02047a05ac121005a38040c78e0d00fe37e48c880b50af245c4704826904da38147018f631c6a3f9470886b70dea3cbc4408efa816b0384090802d1c020bd470a818f1c1a01fc6fc8109016a417c40e8e111c0a196413281491c061a542bc80d082430bd470a818f1c1a01fc6fc80bb09261264709812120be0df470880e120e1048603f8df90b0200b4700818f1c1a15ec704812104d209b47028e03010e06d42bc8f6320110486090807f1bf200b470081571c0e0abc2bd8e09031e383424c8e1300ce464405d8fd5202a185c3198bf1041a318a319c02d1c0200146fd807f1bf2019c8c890190f82380c0d882eb1bfe089c7958e048c2f07bc03e8c628af701fc6fc802d1c020acc0abc02d1c02063c706807f1bf2019c8c885790c66048617a8e15006a02247698e0e805b00b409082f51c2a099c702881d00fe37e41378e090326038405d906122ed048617a8e15005a09ac70180872322099c702881d00fe37e41378e09032603840848033017641840ab402d800a37ec0908035003e009c0168033189e31340ff82010afa29ca1bec027005a02ec072905f01c6107c70842f580660df4700857b04de19341be8e010af609bc03f8df9032a063c706849d000a37ec8c8810905ea4034043915f1c050bd601982f50ae608022bdc6451c110df603f8df906fa0acc30b8e0886fb0df4702818f1c1a15e42bd807f1bf2065424e919102120bd480b900c8c2f0df4702818f1c1a15e42bd80bb055e45fc703457b831e383403f8df9021209941348e031c120acc2bd861686fb207403f8df9032a063c706849d232215e47b1811e83f315e408fcccb1d0e0df2002c11f1c0201fc6fc818d031e38348c88579082e00143678e05103a398c0fc8ddf05662ac470446cf800a03840c78e0d023e38042bc807f1bf202ec13282691c0638240da902d05663f84249849903f23854709905f20e23842002c18f1c1a047c700857900fe37e40848027005a02ec00280e520be038c708841f083638544688e0e800b063c7068417023e380403f8df9031a02140339191208e3ce43678e051ec6398c7fc8ddf000a3d7a367c07f1bf2047c70081f91c0e0acc70486cf231907e60c78e0d082e01fc6fc818d2322021403386830dea411c79c811f1c0215e40fc46cf831e383420b811f1c0215e403f8df9031a02140339191055e0bd4319d0470d063ce437a81f995fe07e217ac18f1c1a01fc6fc8109004e00b405d80e520be038c708841f083638546598e0e823f00cc17a811f103a4274702411f85ea1b3c01987e904de099c7048e05023e18ca3f4c2f523311b3e0c784171c190bd601982f504de40a40ff42f5a35215cc70482f5031e383420b807f1bf20634042806723220424013802d01761a0c80686f50926127424c8e151c2645d43678e050f8e0ebc7088ddf21b6383c1d182ce8d9f15cc70482f5031e383420b863380fe37e40428067194a37f217ac18f1c1a105c03f8df9031a02140339191021200d401980bb055e0bd4702881d03fe426c34180e11ed21bd46b68e0f065637841be90611c290d1620e8e10831f01fc6fc858100fe37e40c787e91c02381c1598e090736377c36783450ae60abc8c880bb156218cc5f8d17f1c0918ce1cd8ddf0d9e0d142b99191103a08346328632956309a41368e051c06207410690188fd3160c1a246cf872645aa32cc07f1bf2009c01680bb0cb10d161a291608cb3)) (q (ReplayFast.packedGroup 6 0x314127826b1c06047c708808704f2383412d802c84f300446ef8583067601ec70a402d9c1600446ef80b51c0e2074062824f04d6380c1378e0904ca37fc08f8e1106e60c9c1d8827921aa00b46fe42798022377c03280050176313c62685730afa1d1c0688fcd076a37e208fc0c504d6380c12780b5103a00446ef82651bfe381c1c983a9073e38347059179023d0996020820f036601dc330809920f5096e0088ddf041e37fc0db8dc482cb455442640c580e202d440e80111bbe019405d80c51c223e2c707808904b638340b2840f0656083c6ff8e071e66423c41882c304ae15cc7048df903263f3a12dc0c522c105960628e1100e202ec0b28e15083e1ffc07182651c0505962078089016a20740088ddf04ae45943aa884d0ae601047998dfe818b02d40088ddf0176031470681650ae6095c2e8818f0356083c6ff8e07211e20c41618e091bf219140c98e150ee2383c2118674835720740088ddf0ee6001c3a386f30d9a09e20c7c5d1081200446ef881d0cc219ac7b086fd0a1d059605a82730022377c7998dff0082083c3b986690d9a449a05ace05016a06ac70881651c02099c062c583018905960d58e11081a38140b2818f1c0609640d58e1120be00446ef8065065a021c7ea90211fa60abc12d80b500e6001405d83451c1e02440718269078b38241599166868b063c70182590356384482f80111bbe019419681c3836a070a196c25b031e380c0da8e071c0a02d403981650176030442182690632038c14980910b9e383c2ce85cc84b7063c70181b504b200446ef8e070356384482f8e05016a019420284250842385470781c31c3e06546fc41c3810e411c36186da831f00446ef825b1c0e082c6ff81ab1c22417c70280b500e6019405d86650386063c21284210b9e0c6470a8e0f1bfa382404482610312131212dc1ab1c22417c70280b500e6059405d8e07065a199412d8405084a10846ff8e151c1e06c40448ffb04c23ce41e287c0865b381c0d58e1120be381405a807302ca00446ef80650176380c04382591fca408479c832d068a038c2028425208e38541e2ce1f1fbe37e21a2ce0301220994707432d9c06021c82f80111bbe01941348e0910860efa132c59d0fb5096e0d58e111c0a02d403980111bbe02ec33281c310ce10842e78e0b1c1e010c3ea41ab9c0a0e4c05ac1651c1a02d41cf8e0b064e00446ef839f1c16010c20b83770dea19ac7e840b5816a38340b280111bbe02ec708905f081206ac70790db1f9a1c2c12d8e03011e19946dc8e0104ca0cb42e784331dba09841a28867041637fa132c06f1bf200446ef85810ee2097c1e2425b9c1a05940088ddf1c2206ac70790db0de63ce412d83db1c0209647e982650ee20abc6698df887b7096c10b81ab1c1e02d405d807104ce3e7c6dc8da50b3a205a12dc1ab1c1e383470880b50176096c70082670b8a3ef212dc1650022377c86d86ed1fce06d436d41ab9c1a384420480111bbe417c05a816500ca001405d80911b7238040d5825b065a380c1498e0704d2382442191591f9a40841bd875d09260abc1599062865b02ec820866484b702d405d80911b72380412d8e0c84cb10240088ddf20be019410b8e070632382442182b322b240847e9425b881200446ef905f02ca01941308345041637fc70383191bfa38240c481c31c062a6c8ac8fcd1fdd070e1329188835702d405d80911b7238047088e0d0022377c1308345041637fc0d58287157e3be20d5ce110baa313c62686430022377c1308345041637fc0c78e030e0a3854204905f02ca0fa464e8e0a831f099480840b59c1a0594070825b0c82063c05a8c59052638442e781ab10f638020d5c4050022377c1308345041637fc1188e030e0a06d419640b5831e059405a8e01038606ac70843c5a18238220d5c0111bbe09841a2820b1bfe381c11883191c06210c38287710355070e0088ddf1bfa03bc20280e101b60354032800501761f1c20d82611c2a383c0c580891faa3f3479787590926070a1a2c0111bbe417c32d40b5831e0a1c0b28405068a384405a8dfc877b3aac827824a816b00446ef80ef193a02d21a2c0111bbe1b7470a87051c060bd4755418f82ca038414880111bbe175c708905f12fe101403283bd1c020d146ff8e07063237f4704818f03123aac8ca8e02877b00446ef82611c0e0c646fe8e0903121dc47078423232d0d163578f4a84b703846278c4d20ba101407080111bbe01946c990a3046a08fc7018dff010e06cc70383191bfa3824077818904b6411c3618ccc865b173470a859d235505961968e010af238341968e0104c20e4c1cb838d1c22382c1a280bb00e6199470180111bbe010c708905f1c260cb4700840d02ca024407182691536321a0b2ce1102ca14b46fe4345884a108470a8e0f01120cee1c68e0b072e384c0088ddf22ca0ef20eac20b036201043b981d50d5a19a2196c57304ce3d2c7a990dd065a38442eb8c590522092c2d4859907523c2a196c5731ea6380c05d825d04ce3ef41968e0d0022377c202905f0e0a38541fe84230baa383c195859d067645444bf433b8022377c7a58dff0082099c10081af21ba3d4c0328c4f189a369414389df22ae37e470390971f3a0f6c6fd432d84ce03141a242e980823d02167cf0f0401051601c832d066a0514705427d84ae) (q (ReplayFast.packedGroup 6 0x3c12e9182800b003c00282571c09001600791870186382403e8e0100f6005c6fc80111bbe00b40728005017606fc05a8dfb108e00ec0208dff0462076a061c263001d01f670380171bf200446ef802d01ca01f46ff8041001e097c70482531c0a0c6412c8e0300f6001405d82df055e211c6fd80b585d63c4a03ec00f04a6381412c8e03005a03341e7407b801e3a2c007807b04c6382203dc00f018602d2007c00f002201ec0168107082e194a03dc00f22da00b2007c00f00f6380403e80b5a052005c6fc802d01ca03340088ddf03fe08147908dff041e381408285831c2237f4706813f193101f600b8df90b02003c03d8e0100fa005c6fc802d01ca00446ef80651ebe000c0208f491bfe0abc08f407d810e0214701915f1bf501ee03d802d01ca02d4702807d018b19a4366827680fb01ec03e40b580f6003c00b8df9005a03940088ddf1bfa061c7a28e07055e0c6405a8087010a0c3205ac0171bf200b46fe818701ca00446ef8065213101ee00780171bf200b407280111bbe0194106820b1c0a37fc7038105063238446fe818700f61ccc7ea86611f9a42fc05a8e0b000e000c7a481ef0e8e06aa03dc0171bf237f40c38087010a3f1c03d40b5805a03940088c871bbd003e00b8df9005a03940088ddf00ca38240c9800f1c0a031470082b315ae02d46ff40c5801e38140628e090022377c8278dff008200b400b8df9020a38440c980e500ca3aac7019159202a3baa007c02d01ca00446ef8065002e37e47048193001e3f5481087330cc2034470082b30d25034606280111bbe03440208dff023f06dc01680cd03fd034606280171bf238240c980111bbe019401680e5001e1ccc33080cd1062047c6ff400f818a382400b8df9005a03340438001001e380c0688dff0372050409086611ed605144188e00828b0acc0f94141805a03340088ddf041a07fc7004121805a039400880771bbd034606280171bf238240088ddf041e034470082b30f9503468c580c59c1203140688e00823f00446ef820f005a039403b40d181a2003400082af002e37e40c9802d01ca00446ef8f4f190d034615780d1005a03940088ddf00ca38440828dfd194a3812068c01105ea377a062c2af002e37e47048193005a03940088ddf00ca40c456b820d1bfe381405ac07b0e663d243308003190d01ee01680171bf203940088ddf010e0034701814110ce15fc7058667217d005e03d8e0101a20514062802d002e37f407280111bbe0194090820b1bfe381c1608e090312097c39980871c06089c08f80b4828b00b400b81051c220b14204840b22c6383205ac07b1c0200446ef81211c0e082c6ff802d002e37f40828e1101ca033405d88670462382c14790bf0b9e19ac37e917d016a38ac709412181a200b400b8dfd020a384407280111bbe019403e8785202a30d47048189077d047e03d8e0101a20abc06286d51bfa0bfc704818905f9034600b82c5005a00446ef811f1c020df431080d0823f00b400b8dfd058a047c70684b91c2a062c0828e11081612b4709852d0022377c86380c501ca01940908385144a2b3c3d381eb0e65048601680171bfa041470882c5023e38342568e130a5a12e48638e15018a03940088ddf00ca3184707807f03da07c44f3411f818a3d84162849319b903460628f61005a005c1628493019a00446ef8c4f189a0df42b986ff096a38348b6837a818b0b1401680111bbe005c0628e0106fa188433080e50192031c0028c4f189a055c85f8dff1c16413c0db82cb1b790316330802d002e041470882c5092603940088ddf00fa082c6ff8e07217e382c4338e03071a09647068409115a45ec42140b5805a005c6fe81051c220b1407280cf000a02ec6278c4d095a129425784a901a238340de8e150812371429584311c160f447e1918e80fb00b4072801100fa377a00bc0111bbe381403d8e0102921a9416280171c1a12e470a84ad1c2600b40728dfd031614a40d640179c0a01ec70082530022377c10682c5092602d43308f611ed615e40fa801706f102d600280bb02a600446ef8e0500f6380410682c5092600b407280c9018e00146278c4d0c4a02d470a84b302ae01dc6ff8043028a06f46de8e0a816b094c0088ddf041a10548b2802d01ca07e203dc00501761b140a9402d831e00b42c08df8805b0b140c7811f1c2201ec70680111bbe02d40168e01041a20740628df9032a38542538e13024201f2062c11f1c22031403d8e0d005a380405a881d0022377c25684b91c2638542938c610292383c3858431071a3b720c7c11f1c22031403d8e0d00e602d40168e0104a600446ef820d103a001405d818f1c06096c705804302ca21343308089001e3dac70781f308420abc6eb83c484b701ec0d5c38d1c19063e06280b5005a380412980111bbe207403280871faa00446ef80b5005a0524700416580861dca0a2c0050176054c15e8e06823f01ec32940c5a33a01ee0088ddf016a00b47008253041a207432d402d818a02d408f8e110ba210341358e03010e09bc704824f01a601c440e80111bbe09946ff81b7005a059470681451c2a01ec1c29174828b00446ef8065000a065c899873300761c1c0a24165881a20740088ddf031e15cc86a8165036e01c40088ddf000a00ec02180391c160d5c0f0418f8ba2063c0d5402d816a) (ReplayFast.packedGroup 6 0xc7c17b80c90f1a3ab43b287630e261b4c83e82b7068e37dc2c587a08193036c06b851f0af502ae2678ef28037006c039811110be119a014c209184d006e00d877e804f01cc233401b80e61f5c013801b005204dc3d987990f1a1e7c75687650e4e05ec0ad8f570f3900a6039831701b6009c00d8467026e06040148cff0752442c32140298036009c09b80731b3a0444157802901561f3c0c080d7004e032419082ff1e2503263e7831700e201bc12086430bde424c16b40ab8f9e036406487b680db169c289402983020c5c064806f00da006c0148bc703c202ac3fa80ad0b46190c6448ce31846273c65140ab92d21f3a039c7cf062e01c4037807308a20acc14385a501561e6c32188210bde179c171877f05b63ecc17b85070f5d02ae3e785930192006c27e84fb01560b7a159c2b309fa1dfa159c073062e006c01482b305c6076c41085930baa1fd4688864285671dfc22887cf00e201bc013801b108604dc3e1863d0bde179c16b82db06321762039c7cf01b2032415987a500e61ede148832105fe1e3a3d2c7cf01ae009c83b84fd22221eda039c31700e601c43d286430bce17ac3048e508f4b1f3c15980d7004e006c3d28235048236943db8ca102fa04dc5f184e502761efe1cf85408f4b16a43e782b301ae009c2cc877f06420bfc3d28f131b391ebe82287b28f4b036c06b84e5205e148c141479b862e006c0148ca9203d0b5e038806f0bde179c16b42b385661e3230ec2730ea50ace30e82b309be0abc038806f0f5e1ecc3cd90390eca1dac32f87a50f7e37dc41247bf8e26139426f879b0f32211c29e8fb30b1613ec3df484790f61f3a3d2c7b30f9e191e2838d9520890ace3d987af056616dc42387a485671ebc81c87631d621dac32f861500e601c4037879b117e220471f8e831d320acc24e8646917f1f3c27c854110f710a41ed47c3862e032400d8ca1208621ea3dfc8810f863e0c3df48818f3613343cc487b985202b229fcf6b0cc214fa433c40906e921762d48c68908f01cc037903310cd20ae1d18570904f142487841f3814e07ca412c85d1c7520160c581a88af701cc038806f0af635023e7c7cf104a201441585af104d1f3e40280d90192006c014858b0f9e0a4c0f08847104301c40368978900b20142c78824900b211c0398071100a208473485791cad20862c988210f9d201600d8029100921362668eec908f211c42682e690d3083c6f5486780e601c4682484d8b2216dc41248479056165c173484389f24502420c50109210d6e2ab8f1906b615c2418c9ad0a2226a240ec00b15251f063e08146902f02145da48058b2607823ffc41706f51fbe6028be7174e36cc5c447e989ca13e424847db8b6a123a3eac3270f9b01ac20b8fce8f9711e413e42f58c260bd2029c0531d9a03347b68f32835b16ac0d647c7899a134450c47c5881a174421b47c1882e468a355d0cb0d5615c20fac71303e91eee02c81e08ca701dc329803f00091e9e86f8bfe8f0b1334485477d8d2a32f45714773881a32aa3aec0a70b5630023acc46d02611d5685985ff1a4d1d3621685d28e8f136c09a47319cd63a441048e828e3f022c122470f806a008c09c46ff8dfe1a92382c14104de15ea37fcf7f0b891b76234813a859f180416746d581d61f12367c5bf16691b161d685d8893f184c23285090c5641b424f46c38c1627722e6c1850b991ade0c28840803f010c00f46af810e42222d6c5610b59071e2b081c68d5b1394277469588122c0a349c2331dad19d627f88be8cb7039c7844659850e38f2329c03d2009193624a8804804b00c4012464b8b4a2b22319c1991e61187e07f9122804b00740124617853e1c3a2f0c05d1e0d173607481a88b8b06347cc458189f615022bdc5f521a11456097812d0ab5144e1af83f88a1f09bc10244c5868e13446ab44b58b4a31a2258c15d095f16ac28944ad8ac2166216fc5a5050e0b7c56444a585fe33f20e4c1fd0391128e27e8d99063d11f687c82ee8867117c78184f107fb049439843e9870a188423484bc87b7386419143cf8b563ee21e2c347168d0efe1df8c0d0b7e303a1dfc5b10b6e302a1dac62109850df60c581891e350de622884ea868b13fc244433b810e192a196c55514090b56261811308990b3e16a82d704de0b3a186c40908650bf602483511dde025a17ac4cf1d750b7e0ee81e10b4a429a165c12f090a300a162c4e5026d0af62048c98851f061c0d440c183da157c77b8fd6801f104c00740b989a61c7438f8f610d4a0dd406080b9035109f620a8529092a0dd428a84d284f30f1c88383b0803f007c3be426b9d8a3cfc56a426582fa015c0bd425f80ba01640bf425b822a05aa11dc0570155089e39c86d10bc215920ffc3470ac507e61b5908083eb177423e41f38b5609320f8c6c9221107b601a8023026107ae88b8906835b111476541ab976e14345ee418f97762f820a4c14912622434265891a82af067479e4153833a3c4a0a4c1492142240a0a4c4d111fd051647888f309a223f20a0c5f50c060b5209fc6070c3e3c2c88f82d5063a08ec51d8b2c82430d747dd411f8b5215c2083c4651a5903462f38d7c8187068c29040bb81fe02a205ac63718d101f62d5897c80f718042f982d2805b0fac4c7401781ea09f2008c0f718a9003e1948eae800b0014157807d1c02)))) (q (q (ReplayFast.packedGroup 6 0x2f8e2d889428357063c2db81aa9567433487b486b8c062aca427d0b1048d20fe3d5908b05dd20ce419883f10d6132c4274bc5974e3c0c5f34bbb89820e5c2634b97866e130a2d9c185030e16cc796867a96db2aec4534b6ba03a1a0255ecb2d05a12aee2d888a890d321a46f88de7041a3992434ce7710d2396255cc0e91ea9168611885a0831f2eec0c74ab38c020cfa0c7cbc50a22063a4f3c323063e368413489e693bb44fc1b489dc93cb36d42ad878c91e323c44bb497b87a60f6471442df85be2aca475c42d0a6643c42e98e4104ae062c7ad48e983b2006a104cf0320fa049410448e5811e022c12544e18a8e1c645f18f848137306c270809b01c5237e5b684cf16d5231e74d83b08ac7151c2b1897b0ca91946328801685470a8c111888785e6451c12d411191d604444634883868204944204111822222c240fc887099e220a088c87f11960a6430a811111be238c22f8311206e1d94474875b0a8e162c47341118c6e0a6430a8111103e21744f288e6903f140447284cf11c244f45df881f11cd1f6e3ed8b5a93cb18b43b285470e321d6c1a08abc822323ac0888b9713ca2ae42c58aba972f04444f28593157127964f2854703a2439251bc609146d04462d8811111d92af622d8c8c8ccb092c5cb824c80573b4c01542f5825e04b43c141118b26044203ec7f30cca01f2088c11113261854088862b0eca1ce4159d0f31f09044630a862b0eca1ce455e82f511ce185431587650e722af43a185471f0a3ed40e5834102223ed41a085470c2a2efc10c89fb056627e255eca6103763e1217ac61505ea239c2d2862b0eca1c4c39c8f851f6a0d0455e81d1055627ec8a189fc957b31cc2fd8c8c85eb238447388e5112e074417a4abb957616bc55e4bf19e062f925f1c1cb068204425e3c5011ef52a6e54d895285af134416b43178a060c5a3e2c0f90f89127e267849e95b703dc56d4bc181ee233215ec0ef057919d6235867496a3061466881871e5a32ba1dcc639049a0ee412542dd8c76013c02881808597120c165413f85ba04fa1efc40707bd2c7e0338b508ee7095c3b9493d81ea456a008c18b0021241e483893c95b7102458f48cd831642321fac20d15b5044608883f50fd9133646684cd119d2ede2d28c72976b008c052805f18012e46310838508d2136c2264b778146018a5acc3850c4211a416a8d3c8feb1fd401c477b89fa1dec65047c389ca1f0a104c34104112d1e7818d5d061e3d5a57fc15d14a515a62b4892890df21d4678886e852b08f414a43e989b60fa23c2c78512312a5e27c8a9695af433c7ae47b38c6e1eca567c4db1a792b261ae8402935b04c401c835500351fde3fb89ac838709840e1438b89820e2c26342a5a2260a924eec5ff13ba1e0a0d5c1ab0a162f02562c45f1ee92afe56784d115892ac62808a96953705745244a978c420e1426d846905aa438225fc1a3033e12fa381c70307b929ce2d58c768f2f182c3cb4a69822644ea52ac0fd047524567a98914947b016402e8180947700e43c18cde946f16a4670496194aa05744b0490ba21e242a512c96502ba2962317c54108a6204a2f1c62f0eca1c4c36885e3055928662d88774941b0a740834a0581ba279e0658290926341fc6858246922b245410047c78f8e24c24eec12d2069272e26884cd16ed2456133824692271894234897c86df0dbc3c14825904a244a483c907099a2452482c92909a224122eec3550bb9077e01b802303bd26b654b8bda8917122c1ce848e93530f1c040497f8196033c28f41f1853a0bfc0ae81f08e9f032c68b41f1a222369487c81f08d7b1d3c0ae86bc92fb182c302863b091525b630583590f190a961528b9a926328342678a1092070c2418580e291ff04f412548f18a0217fc28a848a91a3091c3dd8248917f053c0984881a09a122a05ec60f017921ee0d180e290bf0d5401c484788ce1502412c4cd120911f623e82da90430a741778b2d05b51fd6096801a8fb716c45ac461d860e038a013c4fd0c1e009c2a082f70852187419047d7824a40d23e7c4f90f9d1b7626c86dc8f9f136429d458188961602132c4fd06460c7c8138da10346066c7d98fb702fa09946b247c385c6128a3dbc0a70a0605f2251cf7709460a0a013c0272089082628182088f6712d40ae479788d21e5a3d2c7a50f5f1ebc1ea83d31c411ebe74983d91c451e967128e9d07ae3a523d0c2e306451e7e123824b0f3b03f4149479b837a40f23ccc19b02f5006e00d87da8bc3006c2f0451580361452251c01b09450b2e00d82ca8ab7006c2ad479780363bc23c7c01b225d1e3600d8a728f07006c681477f8036378a391c01b1a1d199600d8b908603006c18045dd8036272a21dc01b087516d600d8a368af7006c3914577803633d2289c01b0cc913d600d8dd689c3006c2bb40e38036038a233c01b1d6500e600d803886b3006c2da4317879e16b216fc5df03fd0b5e1a384c50bb617742708562856729a46844209814e1fb40bf83b309e904462d580a70495036e02180ef1b91036615f8eaa81af0d641a240c9820a36e2039c11302a9006e812801a80e30c9c1a8401b80361e0a037c2830642141c82940278a0e0a0a00dc01b00e60444171878f0f9e01c4037829d05fe0b6a00dc0730222006c3eb87cf004e217c3cc87b309a21dfc28187970f3a) (ReplayFast.packedGroup 6 0x1ba282c5a91006091a167c5ff0bf20b3a23ec47d06c6162c03783210aaa141432889508aab11f42c983630b160c8403785550b52047c72286010be620aa2aac593064201bc5028951053a44444fc803302d514162d48555023d11f62c5859308fa270439887bf0b5218242828fb888fb01bc23e860d85fe164c403447d9092162c037860d0b26201c314829d1b4a3d4c23e86250df21e142d789068c1b01bc306836309f213946988c8d08da2134182830702620074423484d8c1a21261b18c8d0bfe047c27c913d0b260c846748a050a463bf2415c47d100d1e7e1d1811e8c1b21e43cf828700de183417f88068c1b21e43cf82870c1a201e4c187bf8b622612306c06f0f3e21e42c58287053a36947a9847d0be61834312811f0c560d043b28713109a41f4559479f80de1e7c43c85a9056e091c1908aab0ab220aa3cfc59300de1efc2d482b7048e09342c58e8f192a21a43cf4803823e1564555479f8f3e25323dfc06f06420bfc4a847538a0204bc0c0472181020c640f446518c6e0a7417f85c70ca217cc6e64651853a0bfc6d286c915791556722807a89b313e429e854109b21cea0e4c29f039114ce5ab808088c70574219c46314490ade17f832083d707ac2db890a84df0e8c3df406f84de01bc15b859308662f1c55a85b1156d0ade0378593056e14cc2aa858b0b6e2afa2aac06f056e164c29986310ed61db432f872f0b62200c4038ac111d62b42299cac715b22b0c5698fbf15990ade137860909fa0adc219c59300de29142d88a42839b0d9c1ab872280df01bc0e68593086512062df8b18886727dc2c58720839b09bc0e685a90c6e31a4219806f0901132e2d88a088903173c5b6443380de10cc2c98a151462282c5118fbf1451118e4b085af14ad10ce13784fd0c12073415bc5a90c8617e408f83a30571073603781cd0b26230a0e6c5b113bd01be30a826f00de073421984630b522d5c31687630da60ada231c50102ba44f44674433839a09bc03785930c2a18ac3b186d3086616a45ab82b7856e2172230c501023e0bd4432443382ba0d261fe8a24839b09bc088884900df01bc2c9894e80df162c137806f0b5218245ab86150c5a1d8c36982b70e5a0734268859309950ae61cf8788839b01bc3a9811f0aaa164c55986150c561d9414c806f0ea6047c2a1875b0aaa18242d48b5704de1d8c36982b708661cb422f8955039a2e042d78b7e839b118c2308615053218ac3b186d305721db4397876b0cbe1d9438987010da218a4240834908ee0ab40e685330e9a43c4673818b1c8219424aacbdf0b5e2f72240c48105560b8c7334753886609bc03785a90c122d5c30a862b0ec61b4c15b872d0b261d4c4a7c58b15651d4e1a0862b0eca1c4c83e87530b622e023a9c3410c561d94389907d09020aac2c5839f074639bc2168a1c886701bc2c986150c561d9414c87530682047c2a185550eb6400c22f84328ea7185431587650e2610cc83e8bed0b7e162c5f54433975e0f6e2df858b17590ade2fc8081023e0bdc1d382b703d24074824869080df01bc1ed83fd8b62295a1edc06f0b262962037c26f02ba04441ed84c90f1210a414185070b26185431687650e4e0ff43a9827300dd0ff65548a7114fe2b1454843db84de164c0ae84fd0c2a18ac3b2876b0e261c9c32f83fd1292253c137811109fa18a421985071f6610a41ed43fd955229c453f83fd1521253e2d88a7c929316c454748498c521f0a1fecdb307fa3c0a41fc2e313cd144e1db8a0e870316fc4b0426f8b260b544b9826f05aa269416a89c5053226cc22f903722090b562d8888c84df21dc1b1826f09923c5c2c585931496044430486290e6216a408f85ff0c0217cc2ac848d10920b8c40f82d507360e044bc82850476092c7728513107e305c5dd473192c625942d7896084df0d8c2c5859314961824314826f023e17fc2fc85f31092252439882730c621dac32f894f12aa26e42df89c2937316bc3a6899c92ab267c3a689c4929f26e44da85af136d25262c9858b129a252c2d7894884df292c1b18593129e251457b86410b1604443148a4d12aa09ba526c48908b63bd44b0854d12c509be1378a4c95ef162c30483630ae217fc2fc85f31092164c5258629128a1cc44aac2730c2a18ac3b5865f12ba25942e9842d12a91cc652682e30e6129361d782e312f10f6e17183da94970d8c6988c8d0bfe180c236811f0262008412d887c8f3f260c2d7898083f73d4c0fd879e9457189430284c305820202066c84f047603341174a1da1be2f7a50bc28314030ea47d949ff9ea621a24fccf2306320bb222cc0cb08b118d6309863493e700bc018855e93db22ec46249eb924e0edc47e44cba1be24b20dec1bd18f50a565888af709962bf202cc0590529026e2d2809a904f294452588271499266650089f913fe0b5c4fd48d393da27bc26289ea919f233c469490f93ee1c864fa85af13e5117622e84cb0e41215642a8b849203430c5d448cf899e233a45dd115117509be86e820504de0c823e3c7c7145628742658a1690ab132c5be484d921e2134480475d8a061d7205dc85502f902a66008057017602a41fc80cf13312af655e82ee989b0e9c24448c7918e0fe212dc1d31826096a61ac5a3088e30a61ae8de4982703741149146862b0bb48a3831498071e144a14bff9282)) (q (ReplayFast.packedGroup 6 0x183c08f88d31ffe2bca0f5c09b0032196410b80bf0b4a009414383110eca1ce431487b303d609b415c814502950ae65c08fc1140d09b618887650e86183c08f89090a8e336410c851283d71ce40f5811f11e507ae5cf8fc11421026e00c80bf004a001404d826d03d627c2136c019013602fc2d28025050e00140fdc9051612052c580409b817e006432585a5004a196414380050f6604f448289290296026c50f40bf83f602fc15b82b906221d9439c826c817f07ec05f42f5859e0bae0e882df9f0a2bb2167c4cb14150ae62d8894a856f183c4a68fff138909b60e882159f0a223208fc739023d02fe00280be83f7006443e8629204e129417141eb850e196432584b50f663a3c09e81fa816b07ac05a41fb96d61a420f5cda5046a0ada0eac92d099e245a0e6cc170a41067e27e823302fa3354746414ba23202f204dc5d90b1e0ea44ff40258cb20a1c012832105ee09b418390450136141c2218fb2828316c458940bf937e16c44de406f970e16c45c440258c522ab200cc025003201bc4498141017e0c443b6872f0eca1ce40e88f85044e15ac0928341206a210423484c902960574527882714b1052e3d98a56828325140e883110c1e3af44a88543053a25dc4ac810712b502fe0a080bf09ca210c01389e08283251405fc3110eca01ee39c81d1044e15ac09280ac80df009400283110eca1ce40a081d11f0a15ac53e83471165009600288bc80330064037802500f625144ec89d1139a2ac43d989d513c2275c267842d017901ee002802500de006403d814b0c5221e41718ab1017e14640e88e6c82970c443b286d10e72159c51f856b10b629441a0812512ba210481a84db1512180c0838a84803300140a0800500de01ec00283110eca1db439787270e261ce4307819f029629b43f187e103a2086426882270a92152c0948127003229ac7c68b46833f0c443b18eb10eca1c9c39c860f14ee28e43f387e503a20864113856b0bbe15242a5804b14ea142c76a84f105f629ba0a5c4c5068e159c2b5414186221d944ed873913a2274c08fc34705bd01be03786290f8621e2037c00500de18a4171831f09460bdc2648f1b0a0e280206dc3470ad501be18887650e72257c85590b90ad5009601280db00de251206dc025000a01ec18887650e72074405dd11d1f0a2a8a03dcaff12bd0096012807b0c521f0c4a2407b8c5200943e1807b0c1e3ffc4b140ad86821fa203dc0050c521f0c4af406f82ba2732031c2e3063900960378005004a05741c08a56804b0094031894512ae3df410a40258c1e18ac3b28739004a257c4ab8347215636444ce406f8c520b8c43c831f064609a417b8f77208a141c7d98451140a119a012c62b0eca00944af4063869a2a52012c739215615aa002c58b057201ec002836302f21182002c0050b2600940f5400580c6164c03d85a9004a00140378629015a047c0fd86010be6156417381cd05a609cc282406380f601bc60e82b90c52001401285930c621d9438985a90c122d5c056811f03f617cc16782e721ce02ec1d784eb029e1e0c050824d00c609cc0928b611d8e1ebc5598f03164102ee08f85a91d2e39ac74f8e83065206c4044841300d2098405d80a1027a1e0c7278df30212036a05dce6b009a092c71382eb07ae39243bb8e4e815b075403dc025000a2a6a012c2b909fa0014037862900f60d8c2728d31227a323478b812f025a0b9c2fa85ff0c06291c08f86c9004a052c0a08705062602b405d414ba27614ea012c4fd004a171c8a3814a80f7164c15c84fd000a01bc314807b09920c247c9830b05ea16a43048357023e1564173819e86af0d5c1b385b50c4a16a41c681fb05ce0b4c25f893086170ae451b8309800a29242c9807b09920ae4002806f0c52009417a862509fa0b9c2e3830b02950bd637c85b10f09052e184884680f7164c002806f0c1218a423e84630b52120408f86010be615640fd82e7059e067c03d8a8d02960bd2282caab048d120623181d5800a18a42c9806f0b5215841d183a7073e0b9c7358df31d42075474181fb83f62452231c46308fb0ae427e80050c121f7453285bf14c5118e0028a48819b015c06642b9800a0ae2167c2e7059d067e48a8625059e01ec0cf82f5955641fc12342b9932a265a10ac4d1136900162c5847d000a0d8c10a85a9178e1184017808b1dc90856002847d0b2601bc10a8305060e118c2808f7709ca211a10ac0050b260c84674847d06c628142318bbf0a46285a0bac5ff05ea40d2002c47d0aa600142c98175063208540f5847d0aa601bc002859302ea0c6410a827305fe0736318876b0cbe073210ac5a90c12128c39685f90f3d05d623e855300de00142c982ff0b5209341238505027a3d4c1d182b903d621a4487400588fa154c2d4817506420a1c0f583210aa616a423e800502ea0a1c318876b0cbe09cc0e6c1cd0dae1d3451741cd89022c720bac6090a661cb2002c55306420a1c13985a908fa01bc3048637053a30746d2911102ce088c2ab872d0d263d4c0b48b57039a190c01d811f02ea17cc0318a9d00ea0ebc1cd84932206141c0f586310ed61ae43288ec7000a2db41558214800b001471b90231c6519463188ab321fa24922abc2230e4607342ab811e8c1b3ddc233878a8aa7164c2a945558b621be22a9c8c30b62154a23ec47d0c1a) (q (ReplayFast.packedGroup 6 0x31c1468c1b0525074e609816b03a50dae097836a8a1f0ebc62645058ba2063a278ce7d082a3a12277c88f0b6e222a0dac06903690b4e76680531e3e0b4a265c4a508c2323212cc223039106d60da8259067513162738f0a8613142c18444a58b5215640eb857088c317fc794835886d30da423044a39f92038a245c5b112710dbe1b7817489032a646ce447f8baa166209fc637027d11f60e889e0838f19f4358867f038e1aca09fc29d05fe04fc888446783da19d2231cfd90799110e26d83c3087b04bc1b2903488770714427436b86d62dda216c9cb11bd041608280e308860a421f0c29d13c90f7e8948070878b088c7c340a181421d4a047c08f0e3d0f0e2ee877e870f3c443ac8120869301ec0884265814e140c6a2838702f9051628180a31c7102f61cb858481773d4418f407b80f605141ae82b7028a01ec05d87f30fda0d9c1f040bb828a182c15b807b0c5202ec18b80bd0c52051415b860b00f60c5c41f40bb817605145b2807a81770adc03d85ad0176163c1a440bb856e01ec2d6860f056e01ec2818629117618ac3b287390176072c1e185a304c90f0e52b85b114b10eee1ae83fa870f04543fc4145856e01ec0a28d45014e140c0be81150b563ae43fc8c0086cf0e8c1d487f2857331243ab8c7c828b05141b382b9028a22d42c782b7028a0574307862b0eca1ce405d81d113990d9e15b815d14ad0ae62d88a2484cb0b8c18f83230a1e36840c1879920aa07a43218cef1a2234dc619820b00820e1a120c1131b39071e2958566828b0adc7bb807b0a06051405385ab02fa18640ce8e5f078643bc13f843a828b01ec15b8145099213ba0a2c145056e18a40e3883e828b01ec2258969056e01ec2c084c90c52071c05ec2e304c901ee00c81cb056e02f4264807b1e2a176c3168765044e220c782407b817a0d9c1dd807b028902f62b0801903960d5c1b382b7078a18c43b287391f0a089c092856b06820f7c280848f0c0611a405e82b915da041c5bd40bd856e090458680bd163900de01b8ffc87bf00640e583670c621d9439c8f8500f623e21e2c56100320adc27e8a3d03c2072c1ab86310eca089c0928ca102f6090c54c8c69077718a415b80190ac20d5c27e82e3146a08f419141458c5205121c0c76d0e5e1dac32f87650e02339c475437f955e28d21b3c629155a15841abc1dd00310d362688ad0856f0adc088430b86fe21aa175c44509f643aa15bc88d06221d9439c8f8503960c2c17585b1069a0adc7b2864b013e25a421e830119f90d36185888d0b622614175834b888e25a218ec9630b622592185c3110eca1ce42b090ab1f0a258a184c50d134d0bae175896b0c2a0b2c0e58ebd0a8e267a175c60f0596072c1888ebd0eca177c2a387390da21c9c4b8856b10b6047c1a0812513462b3c3f489b1135626dc05583d31f590b2e00c8005132600641658988819b033433242cb859600644ba829d05d6263430983c5132e0c244c884cf14f618ac1a587631d621d943a184cf0a1a041c81d883907760bdc6d48cd886130f144c5860b12a625d427c8b5d200d0bd62d8899685d7006416582eb12ea0a7431b899105ae262c6e68543128d0bae00c89970c1e1c641a083470dba262a167c34708fd0b2e00c811084df43c45c3426d89ca13e40d1854104de10fc59f8522839315740e440d788d6035a11ac6030d7907ae09682ca831b03dc3c840bf86520f7a037c18d102d009e07b87d4804b05f40c081151761006600283110eca1ce405f8025004e006404d806f11b60bd405ec3110eca1ce4136842d0b6227d40e8856b044e0d040928841099202f4582406f86221d9439c89ef1f822c3200cc027004a02fc18887650e720064002806f046a07ac120c60f0482151c10c8aba84830c443b6872f0ed6197c12082cf0e9a10b42db82731eb20bac87880bd0a0e2ee41f48be885d713240ea893911e22ac2167c50106221d9439c8a2703a215ac1138341024a40d487086031786041c5ef424186221d9439c860f1462074410c856b044e177c1a08125177e40d40c78603089e2fb211ac933046716c449a4141970e2f2c26790f080df009401383110eca1ce403781eb00f70c443b2860f023e01ec1888765023e242203dc5470b621c42037c00511ea01bc49985b117ee3efc5f3406f974e16c45d24027804a02fc188876500320014013806f013601ec4fa85b113ed01be31480b50f85009e01283110eca1ce4013814100de047c17a406f80de07447c28af28283009c01280050137050458a4027804a0c443b28739004e026c0f5c2cf03a2067e7c288f8813718a405f81eb04e60064013802506221dac32f8765023e026c11a82411b4a32843bd82e3024a3ae43fc8227079a07443d785d31429026e04d82331942049411381d100df284c2d88a14804f00140128019017e0c443b5865f0eca1c4c314806f03d609cc0138da501360b8c12084a319421dec26481251d721fe45e283cd0f5e174a013c3110eca1c9c3898629033e08cc8888ca102b604943f780270b6213245f88ba483d70c845c98322813713f47dc824b0bde0bcc1768173063230946884025817e00642d282870cb2192c05081eb004a140425a85fb14f2020455580330bb2122c1d4839f1fed00960f5809b017e006401283110eca1ce4307826d05d6234a136c3110eca) (ReplayFast.packedGroup 6 0xfc0208e311cae0b9473e82bd1c7612ec2598330804f01940c4893d004d0d7e39d804685cb05bc144c1031d06001c6f480af1c36392c0168e810a5a03f473a83e30cd61bf43e240af815e392a0d5c4071cfd032e69b8d390c8502be0038de9007a011c0168e81188e198c7f980af1cf60b940d540af800e37a401e8c470cc63fcc0168ae31d01001e003839b1cf9001e07d8e1b02063a0c023802d1d020a2473d82e5005a3a042048e4b01f6386c0818e8301962b6c38587091f9a3fcc3fe8e31067e001c1ba8493093202ba19fc0fb0356386a144ce4b01f6386c0168e8101ca0f640248adb0e123fcc04b4103875e040c1cb8e7d008e0a24725433b89261a52144ce1b1bd200b4740840901ca06b40ab870b189639ec144843105cb0f441ea82b59c8639fa144c5250e9d06ae072809682af124c25482bd1c75040e0238397020603f473a80fb1bd200b47408e7d01ca010c64386610cd6405437e85d1005a3a047b086950926392c07e8e75081201ac0728289086e39fc29281571c8e02140c28016808f06ac023425d872e39f20d5c02d1d023a142958e4a82070e8c73d40479d0a040c73e81ab008e386a0c6c3a71cf5011e0168e81081603940c68e75020237a40238e7f07aa0ad42184047831a39d40808de91c9601ac0168e81008e09743b082b5835a1c2a12ec18d1cea04046f4802d1d02102c07280cf0b72148c73d81ad0e1608b621883d11fd506b680a865a808f392c041802d1d0200443308046831b020c035802d1d02095c2e8818d1c9506ae0818e7d00d63a140168e8101fa39d472581ab1cfe022412b85d1031906ae0168e810816039406781ab08620f4432741ab9c9603ec6f4802d1d0203940d680fd04ae39d2081ce85020606ac7718e7e8387414432d41ab805a3a0420581ab0e16405412b8e7501fa04040238e1a836b0e3c6f441ab805a3a04072843107a605ba081ce850206386c07d80fd1cea06ac6f48e4b005a3a0407281ad80ca1c2c38390150022000464341ab805a1f1474041a5878e39fa081c1031c9505be1c68e7a8207020c0168e811d0a102c0b78103002105be0168e8101ca1984383843107b239ec1c78f091bd1040e032839b1bd103fe41e8e4681930e4c73e40af80e638ea04fc3a91d05011e32d8de8805b039408180ff1c36392c6f4803d1bb6311a013c6a101e20fca007c0a70b5613ec29a82650359002e31d863702fe0f442d4800b1d1e003c0eb82310ade08dc5558c8f080617041d98ee3075a1ad47e586991f021a4433c8417009240ac36a400f8bfa17e42f885fb06be1202005c5f91e6e18dc0bf85a90016092c057822d005a0fc41d38081008e1a3434f867f02c206d43e981b3082619ec2ce825d00ce0cea005c63b0bf217c42d4856f0802003c0058249191e100c2eb8ee308360eb434d80c90d0216142bc90008017027c2fc8f3700163b340da400b82fe16a42fc8f37013e06940058fe9056a18ec2b783f91dc60ecc0b6816f004e06ac02986990d1a1ac40b086b50ebe1562013c6911af236046768d751f5e35c4029806b064e3fc469a86f50cb9002e31d856f07f23b8c7f4816d02de002c33781c31af236046768b511aea34d42bc802683873fa40b686370356346c0da8c3d064625d20dac5b30cf906ae31d856f07f23b8c7e5816d02de0f4476687730d6106967f48f3b075a02047c0868d0d2219f434f818501ea002c2ce8413036a1a02007c5a90c7615bc200817f02da05bc1e880dd0196037c0c181a5006a30045498d6d1fd2068c62983f9075a1a6434686910cfa19ec359869f103a19bc00780f500ce10647ee41a5830603742d4863b0ade10040eb85f91e6e05fc0b6816f0be217ec1e8858106d23fa40e183f90d8e0cd419183211ede423c0d184c7034a14f42c585930b2a26b41df86ab15660b94307862d21be1db4716872f035614bc3b98d868387060c06f80cb01ba17e42fd8f3b075a0cfc040869f0d1a1a4433e900f18a6104c07a81a503861a021b4c56f0c7605fc1e885a9191e100c1d983ad0cf21ad434c8f810d1a01ac20b804904ba1ddc33e417f82fe15bc3f681d703b235143db81151d460d9c7fb417f8c96140c05383690b52182432185fb0be217e42fe83b91532120401987f902fd192e048835f0fd916b611185ac8af72d8c55386510c962ab20a2c221049101f62d5857b028a01f2325c64b16351af667e815c8c97192c328cc0d0b62302a325c2ff19fa2a9a2b8c5b11265120630485710c7218121bfd0d9147a0dfc24081e086ff0dfc0ee461991120d24448461595d20d245704601883e21ea2ffc0211f3517ce0438c2c83b728f40ed45dd8db22a822edc6091475175618887650e861c9c28583b7208a3eb468982f70bbe056c82d82f08a2311942888c5c8b8f072c00c458183b2075c01c456790aa2dd22acc08704ba1f522abc06b0112103c7ea44ad87b219dc37e86710dca3f3419381c1061a0d4c2b985cf09590cc608983310bc1154e0c0817d022a3a9a0ddc1bb14c1152e030805b0cc91526540848e8a87074450143e18c6e30741f043f58af20fd229dc5a71ecd112e22585a30bb114d62228ac88a6741bc12185348a470f6476481c08a43101c1e987688a27021c7d043e581663d8424e8415229241a21f1c043190e44840778e4c85270f8c1f2428d81a6))))) (q (q (q (ReplayFast.packedGroup 6 0x34e47d38e5707ee1cb2038c3d107d606ac218403d81ce196c01e86671d0a1a9c402404780e2392c0d28e810006011c73d817700020e947418525071e39f4204814382861cf471d4143830e0a3c24c81430d41069602383a11cf505de076809787423a02023c04701d2392a023c0030a4a025c74181a51c7605dc1d583991d0239f4204804682ef14946f48e4b02ee0a3a0d2c0971d06000c2928001022642b4742873d1bd2392c0c581c282ef06b4352416b9c8e000c292865b0cce1a9c087c5cd1c95025e04b8e3b021e0f441ec83d71d022a2c73f410f8092000400f873d1bd1025e02480030a4a043c24c8e7d1c960a3c3518ff302ee025a087c04902d61bc4339810f012e39f40bbc3d107ae06920b5c0030a4a1a9c1478e4a821f0c9c20b8374803f196c0738c428007000c00f8e1b075a01c63ab8de8803f000c00f841b00e101d624982fc803f000c00f809e80e3015c67f81770195007e000810f0e7a37a473f8003072639f400f8e1b0512124c24a8e85083e068428d401f9cfe000c1c98e7d081e01d473d8001021e1cf46f4804300ca0224045807102e6392c72380ef188e007c0c286611d0a1ccc20f81a10267093c071407180ae01c4099810f9cfe01d473d80031c760ea41c983ad1d0639f46f4849900861e5437a866b188e392a03ac003073a0e841c48e831bd239f403a8e3b0932147473f82890f2a386c378861f0afe05cc164407580e24512001c071021e39ec02f8f891c763a0403a8e83021e39ec0b58e7d074e000c6f4416f87aa386a0b5c10f02dd050e7b080b306ea00540a1403d81ee00f432d86631fe6025c36f83d10569043e03a8e831d0200041728e851c96043c71d873d003e37a2087c18b01ee102c293849702d6391c0878adc82d7045418d80c902d610c40cd870b163e39e47bf82f9028d0c6e0b980471c350b96725834100ea00041728e3b03421cf41d884251db50b96172833f1bd10b9674080751d0614b407b91210cce1a9c14740759d02000412e807505c9032600083d107b208ec70d4075874639ec03a8e4b1896386c0b98e47030a0322172c0710269032618d8de88007000c725407180e23a0c0648e8105ca0da473d83451cfa0bf41a74345873637a4890866b0dfa0d142908e7f078e0f442068768869f01c41b48e7b1d060324740847307be39f41cd8de922420d3c33343df86d239ec0388e8301923a042398695069e1bc21b4c2e500e23a0c0648e81071a39f4725852d05fa24421afc65b0cd61bf41af84951d0a392c56d83d513c639fa1afc65b0cce1bbc14484d31cfe149c198c9e31d090b960388e8301923a04239849305ca39f4198835f177d0cc6064807105ca39f45b284931d063a0423980010476386c1988e7b06bf0e9c6f48e1d069f1bbc26983458a5a392a198c69500920f641ef42e596ca3a04239800107360e346f48e7b177e010c89083c70476198c73f87a50dc60b9217ec49509323a145348e3a80e3032474084730002121473d82fd07a201c412ec8131bd101c602191210cc61b8c038825c85fb121473d80c91d0211cc1cb8e7d064e0cc419f8de900860bf4890433f8002204a198c4851cf600041ec8e1b00ae08ec72581731c8e0cc47668de88663061418dc04310a50bf6809866281930e7c0648e7f05fa39ec194847309262cfc0bb8e1b00920f5c1a886e10dd23d8433587950cb639f41ca8de885fb146448e8e84819303245454157a2763a12064c15701910b96194835085a31afc1a487f682af055c74183d108e6392c1ae8e7b068a0c9c234827d1d0a10e428d8183034606740d082d11c8e38ec087849902861a3c34b86e30e1a0d3c1a484d4859317147234289a26a196a0abc3d108e6121473d83ab1bd2392c07780430722321c73e86630dc601c2081c1350262046424440fd875a3a0207dc4e5026903960769067012d031e0008ecc815f0f6417e402d800230e41d28e7b215a3a141d583991d0213c407b852b008e04f470d4001815e386c07e8e7501f637a40008e851c96062c0168e810816039406386a50d4e40543578e7307c63e9c6438e7b1cae00ec2b782372169031e0008e851c9600b45e08e8080cf421c571404787b242bc571400180021cea013c3991cf9000e24c82bc800300b47408493000239ec0138de9224219847b080b30d2a39f425384b91d06000c71d4027800239ec0168e81020203ec0138e751c36392c73e808307b212e471d8067030e1dca013c0011cf603ec70d8049005a3a041ec84930d2a1bb47f9833e800300b474080010812001e1c68e7c800300b474080011d060e946f480c71c95000600080270992001c2fb8603008e0e3c2614047800e17dc30182c9023a12e422640278002001c6f48047004e38ea023c02d1d02392c0c3876f0007392c0c38493005a3a04072874b0006011a013c2c9023a3102000ce4b1cf2009c6f48101063600041d28e828003009c6f481011cea09540c480011c3600b4740852d01061e4c55c40278312000470d802d1d02039401e80c7008e3a0a000c02d1d02039407d80fd1bd239d47258189018e3a0c0238001004d031e25381571cf9011e2969064800f00b4740840d015e386c0818e83000e37a4725802d1d0214b407e8e75008e1744642404786be124c1448e7b1c96001c6f48047005a3a040638d371a72) (ReplayFast.packedGroup 6 0x5600881a501de000c718803f1d0a004462386631fe6005404a8e1a802b198404c81a30002107c27a8e73001a022c3008fa5049e0872008c0271d06003473f80031c623a0400a80f70a5a386c0088de9007e01d46238c851cf6198433585d100b6026437e8e7500e23c9402c8e731cae00f60d986da8023005470d80271d063a0407b8e85001a39fc0018e31007a39f41d38e7b07a600441e98574807b000404581a3001a39fc21280e309ea09a47398e750ba202fc02240279d0a0e5c73e800d1cfe000c718803d0a32124c2548795004e38ea01ec3a31cf6003473f85250a6e3a0403a83af1bd100360068e1b015e0052006c0831c9602bc74080f70c9e108c742800d1199009e76c8f0c801b00f473d800d0d4a40548908de9004e1a8401e8e7b0d4a40548908de91d0a392c00683e5005b00b471d40af8752003201ec3a3001b00f4059800d008b0e3c73d400d81660cd4210800d1c8e02bc7428191000638c408680451c363a0c1e483e71d0209ac72540b3815e3a147418e7d007a000c718800d1c8e0434059818c807b02bc742800d1c8e011470d8e83076600f4740914d018e39f2057cd4d008a386c041c3ef07da032a006c0af1d023a0c0228e1b001a3a142118fed1cf6000c71880831c76042c56a86851ec220047718e7c81070034742819d08460244000811b0c66310414e890305b10046372870b15b500360578e81008a386c74183b3000638c42938e4b0316020c07b81a90d4a1a843548f7f0dfa204471d8199001a39ec1f5876101da0f22006c0f70a4e062c0d486a90dfa1a9434486a101220ecc0018e3100022b543b08009001a03b40998010807b37a4079803c815f011479d8e1a810714a40018e31064a0cbc19a8e7b1cfa11e424a80b8808b3a0c0018e310126011472580e90106005474280af1c8e147473d847901ea38ec5fe852510b103d620d810f0c9d02be72580031c620054741810d01fe1a2456a80fa81070ecc0418e8301d2062c294801503520e843528e7b1f9a193407a40839bd2039c01ece831cfe000c7188de9007e020c74085270816321c64286610cd63d8437e843107a203b4057803c81db3d8473f84211cfa12542db87fe815f3a0c0418e810a4e37a420580031c6200fc643866b0dfa08b2041c0031c6237a401f8083190e19847b0851d1d0600f601e8e7a810734dc69c8292807b19341e38e7c803f0e2473e4015810637a400a80031c623a04022801f07a20f5473f832f13c63a1401e8e4a81070e9c00ace811cf62b8c3388fcd189637a40018e31008a0464741801508ee02bc0138ae30ce21b947e6866d07b2020c03583270d2a07041a986490c36073c14d8d8a815f000c718810b021a38ec72387c9165a0cec73e401595c619c434480ed008a02bc00a812a82332b8c338868901da11e456a8015015d039620483d901c900f6295803c821f421487c40ff800638c434e830e81f7147473d40f5872a39f2064c0f5034d031e0018e31021a147473d80b38c9a1a1c56a4075a2423ea42904003800639f403a83931d0101d619f8de900ea39ec20680c6808f010c623400380ea032474180470006149407d847309f2122408c810f1c7612647b8871d01660f942e280ff1d09043e00180fb09f201d4064848902321b742398e7b064e3a0c725827d02ad03ee07d80010006032403a8373088a204c1d840fb8002011c11d8e1b06e6032474180030a4a043c71d849901f613c4725814321a6391a0a1c6ff0b99043e0648e8300ea39ec02390bb1bd2196c3308f610c9a3a1438d816a81f7011c0648e8300ea39ec001852509322c0c378857f0dde171426b8e47059604548654075819201d474083a11bd2011c30f8e1b071a39f402f8e830cb6198433380b30d4e1bbc07d84730272044c08a8e3b1c8e12642e240fb81923a0c02380030a4a3dc42698e3b092a044c0874075871a39f4023800101f61c2c80a80751cfe050c70d865b04b9050e1f5823a81f70e3473e814302ee0324741840900be011c0018525067e37a407980fb02de10c470d8e7f07a2196c1b886670dde15bc16584d7092a0cc20bbc0470e1d05be001852501e603ec0b7843080eb03247418fcd00ea1e520a1c0c9008e00040bb8035065e035c73f8cc31c360f540a183a71bd105de2398e7d008e00041d38de902ee1c2c80a865b1c360d7411d417781e6032474184090006149407d84311c360f441af41438cb619ac37e86670d4e039c02380030a4a10c4205810f9d0a20f40878e4681f7011c30f8e81000208ec001852501e601c2064c003008e03ea063c0470006149406491211f521da2023c0030a4a011c70d805702e6392c7238185028639ec0bb8e8101ee06a435290152242031c6f44177828639ec0238e1b1c9605cc7238185000614941d68de9008603bc8324143808e386c72581731c8e06140018143071205dc0d2c3a11bd105de29280ef03521a94353901502ee3e9c72b417786660fc469b8d39096e08dc2998e751ce613c43574143808e386c72581731c8e061404280030a4a3a0407b81a90d4a1aa480a86fd02ee39f403584091eaa050c6f48f4d1f4e01c421b82751cae016473a41439d0205dc73e84091c96000c29280f700020e940a18e8282ef06d40238e1b1c9605cc72381850006149474080f703521a9480a80011a6e)) (q (ReplayFast.packedGroup 6 0x3f426481030a0203fa081c81f0a8e03f426484f901ff183c3168ebd0eca1d8c39c82a70ac503f607e8825069218a42f284cd0e520bfc2aa8cfd180503f637c86290b261e142d7858b120d03ee019812d022e096a07bc0f511b216c42cb88da81eb03d407b88da81eb164c45788cb11aa03d43b2873911ba0a1c07d88d91f0a112c2e340fb91ba023404f88d881ef16c446c40f586222372076c8d90b1616fc46b409f9ab61d0c39c860f01ea3e140e580fb01ee138400c88cb013e16fc076858f1241027e07a8349053a356c3a187390c1e03ec07b84e106221d9c0768589076e163c04f40f781da03ec07a8d5b0e723e140e580f7059503ee43c8525012d03d629280f5012e21e407ac0f50b2603b207ac0f511ea23542ea891e81eb03b407a817f01ef1694314852510fa21fc1438b49110a12ac0a540f58b4a149446a891f1112239c3d98287120a052a076c5b101da183c49a85470432000a076c5b1124a16c446188db0baa23ec0bf888e81d3040c24840e78eaa0012022c9790007229c43b88971126225400188a1008a165c2c88a18808b039c451878711560d248888da502b6059c0b4889f008a088c6728899113a0b5c059889a8007225431b889310ee225c07388a3001e000c45583491da20062001c4fd0b222b7c00140e78b1622942db859311510396309862b0eda1cbc29885b70a1a0df42e585c91a4614ba034c0690a25038e30984e881970d8c265400b8bd205b431c863b1532076c11e8bbd033641d40f0800b1b5503262ae8584818f11bc5cb40bf89b62d62024c04901c902e617f8da5222202d41908f23044a059c08284d90521018e17b8062802b1c4c3938014816f171c78a40b388d2110a057c2810289025647d85b111f1023604685971622163c2c98b0b13de3df4584408d961e16c4586406f81ce376c329402b89ce00ac448802b09ce237427287b309ce2ffc015c095005601bc04688c9053a132426d89190c2618ac0838924811b01bc01584c909b62464309808d126a18ac3b286d106c61ec414c888f0a0205d405581cb055a230c09284a511d102ae6938004811b132426d806f00562464309808d0c561d943938095015602bc888815b21062492057c06f005623b2055c06f005601ec4764095805601bc46d402b8b2600ac444802b09ca1ecc46a402b8692025415880ab08ce00ac43e40ab812a111c1ae84e50fe6025e0ae88ae812b132431884db012e232c04a88e0813f16fc47b40978992025c31887650e7213943d985c71f0a236204bc6310eca1ce416581cb0429025614e810711c50236272806f125e02342c7892a811b13942df892c80df139403785b1125901be03785b10b6e162c49c406f89b601bc2d8891680df1324307862b0b7a16c42b887650e4e0d241578923099e02ac841850908ca10ac217806f0c69020e27d83ce80ff27ac4a0400b8016352203ac303064101c6304832c80b31774688404f9f8a22f2025c6430bde0bb2023cc1518462fe462440458b5a088403e402d870a18845c884db08e1009e6f78552803f015c08a81730261005622f820880270cdc25e401192e616dc4b7400380061dd2004c0110b2e0022008c01117362e8c006807b165d00465cf85bf0b162e72006cb2f00122bc417f86bd134100265cf85b11741001e65f87b8800716dc2d88a2c8003392c00480011d0214ac07b800d1cfe10440018e31002239f40038e7b00960ca41e98075086237a438583990dca12847414007800e004600080091d02062c0068e7f0656004473d83a31d06125443386f10d4e3b12008c00d1cfe0cac00480011d0214ac07b841107a601d42188de90e16004c7e68866800300240c5800d1cfe000c71880011cf6012c008801507560e446f48e7d01de321c80a8556802b3a0c0068e7f0112000473d80090822062c00880151bd2000c718847906520e5413e8e7c8027002424a849d005a3a0a008c01100120e4c73e8495013d004605b80111bd2000c71880011cf6012c0068e7f0012104464386610cce3d843778b031cfa0e4474185291ba900460068e7f000239ec1948009000638c41ca83ab1cfa1f2c74140018022391c0468013033206940068e7f001210440c580031c620004032803f01de321c33086671ec21bdc03f86a7049e06a4071841d1cfa0cac3ca8f5d0a12170c1e040138012000c7188e3b074237a401f80ef190e19841f2801e802300240068e7f000638c427686b7034900260068e7f0826004473c82630312003473f8089000638c40048de900ca00fc0778f27188d00260048e7b002239e413180271d060e3c73e806b012e06240068e7f011203dc2968f548013004473c82630312009c741800d1cfe02240018e3108f200546f48013001201ac73e804507a60e547404045801a39fc19480031c62012c1a886e70d1604aa009c00d1cfe02240138e83002239e40c48263002a37a400980f701f9004e0068e7f0112062413180151bd20ca40018e3108f2012c7ea909b19921a243728fe70d420d441e883d71c36013c0648ad51cea004c79286db1ce5005603280ef1e4e011a008c0271d063a140068e7f000638c400081a30022107c27a8e73002a39ec0258479065201146f4806501de011c33190150dc60d441eb8e1b011617cc0c281871c8e38ec319811b12063102022c3ad0021) (q (ReplayFast.packedGroup 6 0x24341a3812511fa249c03f87031ba502b64a0893709fa003c47e8ca102f6024c0ad88c5015a2434493807f015d02b627e817b02b63284049800f003a02b448d894111fa249c03f846507ba33e475a40af868e1cac6d9400f9122003c4624095814e3282044c341068e3de447e408781f62542042c1d11151017e04a805f0c5a183c04a405f81661d943a180b1018221bc3b28727012a0214044805f010e02fc05d807b015e214205dcda505fe168419040878eca1c9c3a18095010e02ec03d4087810a021c428880d10da2d244178eb50bbe1faa05dc05f0e8633c440a8ed10ff5017e3a1872700be02ec40640bf8e4e021404480bf1011017e04a8085011218dc02f8cf110ae006466b86c31075017e31b8095010a02244288cd7106e1b0c02f82ca81831d943a185930112021c43a859f0a9a3ada05fccd7101502ee6788814816316c43b28727017602c443140bb8e4e43b2059c0b3105a16c441440b3817602fc0598822817f072c3de8095000a05fc3ef40bb905202ec2c9882281773e146b38cf0816707443e840b1810a022442b8cd709ee13cc41d884b0a0e1f3a057ccd7106d025608187b480bf02c4634405b993617446484045860a1872017d0a903e500b62d5816e803b00740098591172200b408e814d0f5600bc0888094805f00bc5b28013003a2ac454b8b91008a16441b1896921b20b2c4e389c8803b00740818013155a040c01783630b3100e6853824c803b00bc1b1805b108a1694081801306ca0d5426d846900be00e42cd80b3025a2ba42bb8223003a0c5400f80ae812b297c574405f8026044202dc013020604445b3857b0b5e2da2022c02d1dc20fa2017cbbf0072040c01780130f4100be567802f177e1b0400986dd09b62d940fb8a550462221c0228103050e0b8c0f68279017611643d28094808b2efc01cc01309c604444cd402f802600bc2718b65177e052c017c02f177e2d941658013017e040c14383be805f2cfc3208bbf16ca004c05f8247049a081c64a810305c6011200ec0390aee4322009c4690c4a016c038801316ca136c00e8355005e17e44be83cd0102189402f838b098610940d1875107121e2428f405f80c218940a780cd05820b4a017c0130c16016c038801d0c4a11a43cd401d967e2b3c5df863b00ba373406084db08d222fc21a401380e2016c31284690c16017c009802f011627cc1dc86048027017c0098bbf06aa11a421e80d3025a007408186250c1600e40638f531e1e0b9c31c88ff03d1031e2348013177e136c0b6801d0206016c312828b16ca004c5df8e4308d210f41aa80d3025a00e402f801d09b601c4081805b0c4a182c0a880c7038a18943d480c905e605cc125847f0489032683f8e3d0b31031e31b80cd01020c4c39e405f80262efc1aa8469087a034c096805f007207f4064405f803a0a34047401381a6136c2348013091222040a2401381a6136c5b2807100b61894234860b0c8218ec27c84871b9a017c15180d50abe008c19c80c700263b844bf90f481ab136c2348435070a0fa47708ea90761034e26d8b6500e2016c31284690c1643840ab8acf1226166c320863b06ca050c472879702a5007626d8b6500e2016c31284690c1600740698dcd01aa43840ab859b0c82054a06ac60b01a6189402d8469003a01c46e689f3018202cc0e2865902061662069c4db16ca016c31284690c7217e431d88e512fa1224440898f028a02040968e2f060e0c142518d630e7a033200ec4db16ca016c31284690c1610d41c283e9029e00742fc897d1a9a28ac04081791e3e1cf200ec4db08d210d40a78b6500b618943058db50c2e061400e80b313ca43e444091110c82017a00ec4db08d210d40a8814f07d2007406980d50262183428f4185a1c22b3c320836511ca00e2066c179065e354a02fc05f019905e60f48f35010105be27f8bb480e3016c0b78dcd08d201c40818b650ada164c0bbc005077d05be31d913c82d716c458a4145828a04c20a9c55f037a017e010843a80b7017c02d82a1053e0a7426d8acf177e05dc098405f80b60a8414f829d00be13fc2d58401030a415c01c8131066a1fb202fc05b05420a7c14e8469030a415c09881530f6d016e02d829f0542217c1b1829f0542016c0bc813102de438202dc29f053a061402f806100b6152c0bb864109ba06040b5418588d216ac05281f900ba19920bbc46911021904280854b1a7a1b04066416f8c820784472416d871a3ec20a9c2a1053a054c3f88f1282d70b2c4c3415786aa2b3a0a5c2cb1335050e1d18625029e050a0a2c14f0c4a1d1c0a1c38d08e104ee1e2815c819318841c280c8826b424419141339bda0c8c08182e2825712b4571411b836e1eea08cc10d0269045e1db8510822b2f5c190410f83fe177c16741038b2e1644081848b1275043609e855282172f4c2d88bd0820b16dc46141038b2e16dc49f40ff8b6e246207ec6fb091a180c2368cbf0b02074c11a81b9228d03b60f48c7681cf03f407f80ed0ad2132407383630c5227b440f88cf03ae076428083c322721222076c0fd020603b426484f91e2e3522076c4c906c604ec30188b7117203b40838310820703f407f8103108608ca081c0fd03aa03fc49987ad0196230207fc0ff12460d2407e81030c2618b450688d882072d041a48a87135602d457c40ff8a8e) (ReplayFast.packedGroup 6 0x13400b81890cc23d847b58179004e03146bb8d331ae60c9c1058172818b083c896817b018e34fa00bc039002e011c0a38393073e013406281bf1e3a33bc0778d8f029e3632062c0c50cc206260c48c47004e33ac0c5c20f093503161cf8f6102f203146af80c71ac105e668e8d19018f0c9c0bc40c59ec2019401381b3018a35dc6b98327196e031c2498499021232b41669184818b083c0788251018a01da0a3c5730245011e30485eb0bce181c72980391846005c01386090c0e18f402384451866036415f8247028e0b82023c0170c0e18242cc8039184631242f6807f008e10d48528c3282f7009c6bb912d1a85005e091857300720e4c00b8c231a3a0e7c0268d19064e05ec0c4c0271a1a03c464340d3832e1054025864c802f034c0918393187e0e7c61d832700d630dc2b9841706ee3f340138c2f0312005c60f41898312307a069c393004e01040698d771b4e083c07880770cd21b3410d8cfa81a70e7c02080650246009c0c58da31ae6083c07880770cc2105c0698cf683170c9c0c580410ae605ec0138c4719d5062e19380410ae6083c078817b00ed06162b980271892360c6e5839f0082083c0788dc100ee0c9c0bdc6611ec205e620b837682e706c47fa41238c12181c2cc404d824630ec0268c2280730e4c01c4151804e182431e81b705863aac09ac8d103b900e601c80270c1217ac2f386070b320b8c17381350b0900e60a88d8d00c2009c304860b0c7a077401b8ca906e20fc401c41518c12181c6198599072615cc6c780271ad603c40a7c4171939051e1ab85dc8247010c0208d18820330dc64e8da281830a9448040bd9b6203646cd407f8c12181c30587c708ea07441528bce804f18fc30580bd021a02f4060802704e6179c2f7860702020b9c17183190246338c6118d15031205cc42981e7007e0b6c03f8c88824702f430380c102020b9c01386090c0e182c0448003009e00640e88367014e209415c4101804e1824303860b19de30cc0778089000634447d381d10cce2094353837d034d030631f860b0a2e28d205ec2730c12181c05e81e7000622240e88172817b181c04480c104e618fc2f585e706221dac43c865f0246223c2e984ef085202f42a040c18c16181c01386090bce13ac0a48d9b0c320b9c18c882101ed01fe31f860b165a090202fc6090c0e0b42025c6f50181009e01383850096009c2f58d048097009c03f81fd04ce079c02582730c12181c0808151029e0224001817303a2072c02787a300be01f400c4101804e160c03f82af0ae6124c2f683b50202051c1d78c19187e061c3e0410183ce09cc303810102e7022483c8002820304040a3c0270b0601fc157804b0ae6124c6778cfb193e0c6467981930f81040601385830096124c0778101196232ec18c8417196a062413188ac820303bc020807f055e124c0c38f43028d0166304860703ba016203fc60900fe077430382e3009e344203fc07f0c0e022203fc04b00fe006403d80270c0e0e1408082e300be0d9c25f831e8203012c142807f003201ec13f873f0c12181c305878f05c6017c48283671b3501fe01385eb209e438a025c04b00fe0404091863d004e17ac134879d077a438a025c07f004e181c31f85eb0bd218f40888ae900963aac87141018c0e0b8430481dd0376344203fc5e70bde181c03f826904ce1ea203fc07f004e43ec3ce90c50ae6124c303860b070a0b9c8a7845719de365c6c784090efa0af41bd8d8d19621bb40a78ff30ff2333c8a940278c12181c0138598815f182c45a405f8c122222013c05f0202048c249863f0c12179c303860b0bda175c1d383af0736130c39e80af03ca0b9c85b8357004e224202fc05f00ff048c30481dd03760d0a02fc60700fe048c0b9860903ba173c139835707a205e46118d070e2a344403280f30632338c68a826100bd05e60918609009d017e0c4805e82e705e40b98267040a08047a9803309be099c091817b0bde36940ae9147184105ee30380f482f31bac84e41739e96099c091863f0c12182c1028201055e008401981730586347c09b8047009e338c65189cf191105ce249860b026e02ba072c4cf01c902ee0ca849d017503ae075827682df10b42b3415382a600020b6c3091061042e081816d1792164c085416d8af60c443b28739143607447c28bd082af1b3c599858b166205b459c83110eca1ce40ab8b3482db1b3c2c88b3282af3e140e889fa82a725840f78a32829b11840eb8258829743bc88841458c060a5c7d1848e8287169c663405f80be30c2072c05f01c9047602f88ea81f7017c3ea40d580be1f32069c05f1279005e02f8016819b017c3b940c980be195a063c05f0c91030602f8682817f017c7ea40bb80be4032059c05f1f2d02be0578d9a815700141b689dd015502c61b08c96815f0d8464940ad866a0cf42c2407581ba0c0c0b3807502f605f44f48e5505e102264a08be300ff01fc05688910f6603d203fc891118a02241d9807f0a06029c1328c8e80ff01fc044d131128602bc10b88c5121a250400188910b2624dc66c81d10e8a1cd40448ede815f23144a088ef01ea02bc1438be2815f23bc6d287a0815b2244007c00f0b262ffa007c00f10862ffa007c0ad024a24dc27e800f11fa25044868347015e024c0be815b124e374c77f8db2815f02b4007893711fa)))) (q (q (ReplayFast.packedGroup 6 0x114476180088083105c1fa40398076372c05890a51b1d00ce01c8017005200ec2f385ed007e01042c7820300661132020c3a9005100fe00b84510012107c01385ef039a030c01ec3210c12181c30a4039802e00a422880090b1e0ea401e8bef01ba00e201ec0270c7a005c2c78f53007a091c01483a908a200ec2f385ed09860b0c6cd80af00b100e600b802908a21154004841f0076179c2f682711f7900de16082e2801300a41d48029002e114401b80270bce181c30585ed007612f400480390b1e0e7c3e3807f007e01043228d6e80830194078820d0082350c69f8d3b04aa034a020c0271ea600f44d78d191a2a034c68e403f804e3614695820d1aa23d4c01e40399bba00243228db0801317b42f3803b097a00a400b8441088e114422a8039006e0194013803f0b1e00246ee8d831b96106407882570082331424e819500962c0a020c2c100bd002630586090c0e0304419816f00fe0d1c0048041099e0a54481830105c10106303860b021644745ca403f8bda179c01d84bd002e00a401c8037007e114401386070c160e7c3e3807f1ae6083468c908f1a7d00fe1cf8dc080770e4c01440398052005c6cf803919de11441d48d9b0a520e4c6cd8d9f0bce17b46c784bd092a2cea01cc027064500de01480170bce17b401c803b1892130401b403b8052005c303860b06f200e4014839120e500e601480390752312201cc027002e181c305863d006e124c1b08c15022635a4760824d08a231ba01bc6070c1611440a44029802e009c31e85d8802f00e400b8027024615cc0238029006e30bc6aa8d330e6e3f947b58661004e18243058c8100ee343401d803f21b204dc64840378052011c0918039002e010401b80270e6e18f430481dd11a206bc01090d9115215cc305804300ee00fc09b805a808719843348f6b0d9a44ac13b82511a5d00de01488a9002e0122014c047024600e400b8029008600dc6228c27186630ac12980f90ae6181c17182af1fa6408436585d104f500de31e80270c12077446881af0042092401b90d90e6e08346a58d2f04a215cc30486070c16013469f91210cc219ac04c8f610dfa087c0e08d43070a0e5c6a785d11c2e1f140738bb3180e11745ec404d8c12182c1c683ff0e4a350c6a380a721b604e437a804d1915010e023863d004e182401c802903ba23440108249006e43640918573002e182c6bf8c2f1aaa34cc6b58737008635cc3c083ff0e4a35ec05390db02721bd4648804d8cd6296a021c573004e181c021804d1aee07043798f3905c60abc7e9404d8c1243642b98027070a103464386611ed601a47e98183055e0564656818719d5011e00b8027008e06e484f8ca900c201346bf8c2f18ce312c6b9404d809a011c0dc8ca900c2427c01c801700ce08346a58c5f00ba34fa033c017008e427c0dc8ca900c231146088c3b00bb2b8c1ec86770dfa385a026c047213e005c0dc8ca900c2017401d88a9009a01242e8806f18f101360138d7f185e319c6b9806702c9011e01c8029008d010601c80291152005c02080498ba23112020c039005222a400b80410ba2352a020c123007200a44548049008215cc29f912c8093005c2e88d24805301240148c23041a341a014c20f005101260138c2f1a1a082c6994047824615cc0238039002e009c45485d1185e34346998737190219847b58ffa808f00e400b8027188a352c6bf8d250e6e0834174912c8073182430380390b3100f601386090c7a06dc09a4039807a005c3048583007207740238c451846174423e8a9e808f160c01c803d002e011c30481dd0ae60e8c02485d10bce181c2f688a9041e3444694804d0986021616182e2809b181c3058c028093371c6928257041e01040c586610cd23d843668f5d01d6373c1ff8c78808f18242c1803903ba00f42b98017008e01346e34047804e005c39b857304ae1744454820f1a3a012468c4039807a15cc00b80270c12181c31e85ed008e31142e88c33012600e41d18c23048e31240428eab180e0b0c21a80e6812731142e88257187e03e461d804983823e543794047807a005c3048065008e371c2e888a9041e363c68e80390236423c0a88db718e2369c65d83d903260332023c03d0ae6005c023804d004e005c39b803d0ae618242e888a9041e024c6888d8d0236012463540938c0e0b8c2e88609057e0b0c0498ca31972046c0248c5081271024080825700ca064c32280cd01aa03ec3b88dc307a20c944f18dba809b009c39b86071b7e095c07d8d9705c60afc1618dad03263302023c0270c7a00e4126824707fe011c6928dcf00822b5c0c540479d56095c2e888a9041e3484688877101b20b0c68a8193194500f62b98017004e18f46bf8c2f0b0603cc6bb804d0126319c01e82471d5635ac06c82c31ade32b4131819301f61dc40238d72807b009c00b8573185e160c6bb8d7f0126319c079804d1a1a103430486071162177400c8d6b07a202fc6b983ff1af6436c36486ed1aaa3f9c01e40bf80ca03cc013860703823f3438582e3061a0afc16185bd1ade32b40c980be8127009c6bf80f3009a343430486070c7a024c12688b10bba00641e88538809b009c3048607007205c408d8d73007604ac633404787fe35ea01cc06102e1005e1d480390c12181c00b8d29072606142cc4017808e00e40a38393073e) (q (ReplayFast.packedGroup 6 0x4f411e8048800313f4000813d0ef632843178051058900060078321008a002413680010032012a000c4fd0001012e0818088808b003c081832106463ddc7d98453087e0114171404986460c84021c67d0b660154348400f8012003c50b803b9a9a1c82007c4fd007608fc08180090032003a01cc03900862e9c0098bcd00362e240248c0706221d943938a410065012609f8b5a808700e41ed8c1d0196165400d8043077e00cc14e83110ece01242df83b717190126019858921ad00e66028baf0b2a01c45ea8c0f06220a7401c4043983a0a7431b814d14b901065a08041008616fc2c6810a80872d042d88b4280832d1402180411679010e2c5810b0b7e2d02020c62916822d1418887650e723e140e889fc800300041bf403f80020f8201bc00108c500d6000831680630004821402f800212ba016c00119c1008e0009094804300045ae401f8002181200dc10301ee000400d84b10d5a006e00d8d010b4e16ac00f834912bd007e68085ab12cd006e00f88b1003e006c2228b65098a0084011809703ba259c855851902da039c73840238752006a010c01b00420ea43aa40218002006c2248439227e01142d3801f09fe3c645498642803f000400d801f00420eac27382e703d23afc27f85ab008e25d2010c35d0242008401683868043035c3ae401f89fe0d74010801f0911008600d83ab099200842d584c5088e11142148b650046029c05080310d7e063c7638273005d00c628c86b314e5008e00d84ff06ba16ac2008449087201142338a9314e5008600d84ff0b560d7420084a508c20ea4788401b86ba13fc01085ab185204f45b2801b0056231a00fc5fb14e5006e2c580210b5630a4052835d09fe057c20087f316ca119c02180e909ce04f47718d6d01c2037c202803f0036120c00f803100464444173401b891e161c00d403180020ecc15784830bfe04c4117810900460b9c4688643063201e40b086b51d9e02ec33d4023800207a488d857d0f19008627f8b6505d6008401185a30b26077401840238002008c01082eb06ba13fc5b28035227e162c2d3806d118e00dc2a48b991ada33a424180d10002178435880790a0a1a4201bc5a7227e0d7427f853b20b205d405440358046008402482eb06ba00d40488d6d01c2166427f88b103ba07c44a8822b06d607243fa403580460084175835d09fe2d941fc83bb0c7200d401b80410706109a020c08b116207740f88951013a028c0228359022a072201bc0010c460d74045804309fe420430b80370c0a015c02080870ab500d602485988047008c01082eb09fe2d942d1859303be00c60008519038e190a011c0230b4e0d6a011c0010cea012c235802100920d7427f802307f20ecc19e85990ae6188c05686c901da0aec16186052036346c346869902c2156435a4023809611ac024835d0c720fbc2cc8001004600d4018830b13c9012e000846b004600d4018804906ba13fc61a8c2902860fec31c8ee3067a16643118585058e279415d831f11610086010835d027a0fec6b684ff08d6143a010c13d01c2033c7668021045222c46d2875312a1012626282eb1535011e0008fb88087180c2da8057210101061b5851512d900fe039815508da123a01ec1f50bc500ee00086428073041c019403780021de40f14009800213f42d58009012a3afc05387b7176a2a640f086648067040c01c85bf00662d2c2c78036807300cc5a6403780662d3c01985b1169900ce044803306221d9439c80370b6e00e445481d11f0a2fb201cc08900662a0c1a58033006e151405b8088806f00dc044803306221d9439c80390032072c7c28bed0b1e2fa201cc001007200dc044803306221d943a187390c1e22142708bed212a2c1201cc089150600ca01bc0370b62288201bc08900662a0c01b808900660c443b287391f822c1201bc089006601ec4428c1d1b4a0bfc8888223044205a40b3807d1cc20062019c033006e00e42c98a908073252401bc0370b6216dc2c58be8806f00040448593110a16a45f68b070c6e1cb404f8be080670004442803309fa00dc5f285b117ce2d745804037806e0004442808906ae4254580403797ce16c45f2403397b6022404f8be4805313441c0402785061e2403a85ba802f0bfc0ae831f06420a746d2911113f21a4c0b480b908f500260418001804e18f431f80010c16046400485d9027a005c01484c90c1217ac2f38607073616642c2805302c609340274017800217ac1cd85e70c0e1824013863d075a17642cc858500a6005c31f813d08060934458813306ae0b0c02c4029804e18f401486c5000100a601480010c1217ac2f38607075e0e6c2cc8585010a366a014c001004e18f43628029004e360c12b8cc5000218242f585e70c0e18f41cd83a7075a372c6e08dd90ba203e42cc88a90ae6161407d8053032634a405e81d1048e2a7a014c3af0001005e1d3800080130eb4000c009005200ec00b80270bce181c31e85ed0bb20ea42618037004e30cc6b585e7005200ec2f68017004e18f42ec83a9098600242498033007201040004009802e00a431f87170bce00cc2f7803d05b600240d08017004e18f476185d8807b17bc02182ef004e00f2014c5ef008e005c0148451001200cc2f38bef03420b6c01f40478012005c0148451083e030a021c009033a005c013863d0bb2) (ReplayFast.packedGroup 6 0x5e0008009001e003400b862901e9005e31b815d053a36948888cbf02fe162c019822302d200140ec85db053a0c4408380ff021500562c58000802728942db8960801b0034007c593000100360048001001a003c17a801310ba16c481f4013802616c4572401382220c440ab80330b160a744308b5510c216fc5a9400f8002162c5b0400d95360026004888d0002164c00485b1111d0026000800d001216a42c98835019613f40868001001a18a400482e709fa07a46a4400d801e00340008b2b001e16c4006400f801e00040bf85a709fa011c1fe400f8002164c0bf85a709fa011c52c400d8002164c27e800d227a1394533802714b100360198001000a0c443b2872714fe29c45548a591b66056c0064001801e004c00089bc8027004c00780010b7e26ea009c00f0b6200044df400f8002003c01083110eca1c9c00a801700260064888815b0066008c0128f570b6200e2011c3110eca1c9c0008bf519ca3d5c5e5801d174900660008b13001e00040b54013801e008400a8013002f00247bb8017004500560108629002a00241ab844505c6191c7d9401580022bfc00083110eda1cbc3b2800f003230145fa80330a1600545d2801b003a050200ac00109a200541374019806600040078019004b16c45fb401980020c443b28021001e402c2d882f7162a04ec0128019171200b40f08fbf0c0610f45d340258002005400d8ba68047000404d4021801e00043ed400f8002008457080210002003c0048a528043003c27e8021004600041ab8a60801f004c012800f02220a1c01981110c52018c805400f8026003c012802306220a74019802d8ece000428581070b1243f4016801d16f20edc5e5402d974a0edc5b7402580022fd42df858f17e5003e009800f0b4a000401a828703f5004e0008afe801f0004570400d84be2b2a000c3110eca1ce4012800d0596072c2b583411f0a0004009803308d2180c22d8227024a260c3f4816d089d003618887650002003c2808031001a089c092802f04860602006c025039600640008013001e14040068c6d0906072c047827301160d2460e8603006216942fd85f5004a00dc23480e706221dac32f87650e7200b401d8fb512f6174c573400d802600040e5800f006216941a483110eca1d0c019802d0ac218a4006803b0a8e1fac10b80a10b3207241ac403b8026180c0008311006611a45728107008100c600985fb18d20002017c013000211a428083110eca1c9c39c803308b63e142b58341044e04943f4800d00822d54284913680270d24000800f0026009401f82cb008600c401d812d025e183c0168033005e0a9c0208547022d010e01d8001004a00fc165803106221d9439c903506823ed42a1403f839600ee18887650e7215ac1a080011f0a00c411387d7132d00c618887650e7200040128019039615ac1a08031206a0494113403186221d9439c80250032072c7c2800f1da2260a017c3110ec60a9c01786110a8a2d0432a8465006500be572803f16bd00b60008031001e00b401780250ac2006405081e0806300b403d83110eca1ce40128019039606e47c2803a805f0c443b28739004a0b2c0e58f85133d00b601685b1004a2c9a016c025005a0b2c18881cb0eca1ce47c28b270002003c0178637004a00b415b82cb03960c443b287391f0a2e3c5db8013222200cc5bd90e9170500b60178001004a003c0168b29016a01ea016c001001e007401780250b4a00b42c7803500820114592402f80020094007802f0062163c01a804316490116591881b01c9010e2df8b26806b002c25a4031804a2bba017c0250596072c18887650e720b7a000c349004a00bc0008031006a2c9c2d88b288063000418887650e261ce4018810f0556036a018c3110eca1ce4012800f0032072c0188f85047200ee6d28aec8063009418887650e72003c0e58f8515da369411b85a102950036012801880030004012802f16e616c45b84001805e0c443b28743007600045d7854700661fac10b8da5166d000601980010b624402000c03100760a7400783110eca1ce42b085650bbe113c285800d0002055a01dc02f15ea16c45794031804a0c443b287390596072c7c289a2805f0c443b287390062072c017802521fe036c18887650e723e145934031801e0094165802f0b4a18a401d803105ce07a409e82dd1dce093201dc025005e183c2b08157133200d410c8547164d00d6188811f0ec900be0128019005e0c443b281cb0e72364418887650e72072c7c2858f175500be0e5802506221d9478283470e72067a012c00f004a00bc007802506221d9401a8fe3044d00d618887650e86003c01287390c1e138401a4025804a0b54447403583a227d2012c00f06960c443b287390566265a00ac4d10029003e88688b10ac20d5c52b803512c5002e0058639001e093409e8049001f002c0078009014e04f401d86b30be217ec0128f2d03d2247418c89a9098d009633e86b3006618dc3a08f3b0d6214ac046400f8c7618e431b8665153205f2005c00b03ee18ec31b8321027a0092005c1e9001e0f2c04080430c7608f4005817c80870ecc35a806b0d2209547b980431516193c6a686b1080a1aec2e880b2808718ec31b801b014e1d247d5400f8632010a004c00102fe164c08180090b1605da004c0011eee032c27e8d49146a))) (q (ReplayFast.packedGroup 4 0xf0c1b781ea801700cc0018001002e00241888765000a0234393815b2106001e00380710865001e57d85b115f100160008017003214040048f7b02b9000e00b800d001200043148363003600140e580150006164c00e862706221d943688007100e0c443b286d1003600140e583630022216c092802b01f9001e0058501028a001c252817508c2007a001c001002e006c002801521aa00240018629001e05741718152802f00540008017004600842c98b170b622a92010c0230042005c000817f1301008e01080170002008c2c9817f100d008e2c981048043005c00480010b260c443b6872f0ed6197c0468ab309a2008c2db880f0041008e40c83110eda1cbc3b5865f004216fc58e811d15d9008658c811d15d5005e0118001003205fc00281cb0012164c18887650da2008400b8027004a216c1a6803c804b002400b80210002008c2c98311003205fc00281cb0006009c01487630da61dac35c87650c1e0aa40948127004a1d6c2a78551005a2b6443981ef1e021724108821305f60be407880c8805b002401080010046164c188801902fe00140e580270b6e00a66048b8b17f621c401440278c1e16c43d384d10bc60aa401290371275009622f8032804700240ae800f801e0c72010c0010b262aca00bc0010b16005c00cc00f09dd) (q (ReplayFast.packedGroup 1 0x224000858b0002164c01980030002005c00c80ab00120c443b28005011a1404393800b04be004c0eb8007093e1194071850906e644dc1d987d9025a) (ReplayFast.packedGroup 0 0x206)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36655 : (runProg 6 (evenMask 217) (s36655,get4 s36655 0) p36655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s36655 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4350,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R Z5121 u32 32) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z5850,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z6888,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z194,(R (R (R Z4741 u12 12) u14 14) u76 76),Z194,Z194⟩,⟨Z1212,(R Z5275 u22 22),Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),Z6092,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,(R Z7592 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1581,(R (R Z5560 u29 29) u109 109),Z1581,Z1581⟩,⟨(R u126 Z2393 126),(R Z6332 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3672⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4974 u14 14) u29 29),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u100 Z1796 100),(R (R Z5728 u109 109) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 Z2648 116),Z6516,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R (R Z3976 u12 12) u14 14) u76 76)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4446 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2016 71),(R Z5972 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),(R Z6993 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z290,(R (R (R Z4761 u12 12) u76 76) u84 84),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z5301 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z6176 u80 80),Z2212,Z2212⟩,⟨Z3469,(R Z7759 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5600 u32 32) u109 109),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),Z6378,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3729⟩,⟨⟨(R u71 Z749 71),(R Z5014 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),Z5771,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u126 Z2809 126),(R Z6560 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4590 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,(R Z5217 u22 22),Z1118,Z1118⟩,⟨(R u100 Z2062 100),Z6004,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z3207 126),(R Z7254 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4780 u12 12) u22 22) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,(R Z5460 u117 117),Z1373,Z1373⟩,⟨Z2238,Z6214,Z2238,Z2238⟩,Z3522⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1712,(R (R Z5621 u32 32) u117 117),Z1712,Z1712⟩,⟨(R (R Z2506 u80 80) u128 128),Z6420,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R (R Z5047 u14 14) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5797,Z1897,Z1897⟩,⟨(R u55 Z2837 55),Z6614,(R u55 Z2837 55),(R u55 Z2837 55)⟩,(R (R Z4092 u14 14) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4658 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R Z5241 u22 22) u32 32),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u57 Z2091 57),Z6052,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5515 u29 29) u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2274,Z6284,Z2274,Z2274⟩,Z3632⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4932 u14 14) u22 22),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u100 Z1751 100),(R Z5644 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,Z6466,Z2560,Z2560⟩,Z3854⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5070 u22 22) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1951,(R Z5820 u109 109),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6725,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4209 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4383 u29 29),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,(R (R Z5144 u84 84) u117 117),Z971,Z971⟩,⟨(R u7 Z1984 7),(R Z5863 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4745 u12 12) u14 14) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1224,(R (R Z5285 u22 22) u109 109),Z1224,Z1224⟩,⟨Z2183,Z6114,Z2183,Z2183⟩,⟨Z3415,Z7627,Z3415,Z3415⟩⟩,⟨⟨Z387,(R (R (R Z4864 u12 12) u76 76) u117 117),Z387,Z387⟩,⟨Z1590,(R Z5566 u29 29),Z1590,Z1590⟩,⟨Z2402,Z6352,Z2402,Z2402⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R (R Z4980 u14 14) u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1845 100),Z5740,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2694 116),(R Z6534 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R (R Z3982 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4455 u32 32) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),(R Z5175 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨Z3071,Z7023,Z3071,Z3071⟩⟩,⟨⟨Z294,(R (R (R Z4765 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5307 u22 22) u117 117),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2222,Z6184,Z2222,Z2222⟩,⟨Z3475,Z7827,Z3475,Z3475⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4883 u12 12) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1666 1),(R Z5605 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6386,Z2461,Z2461⟩,Z3737⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5022 u14 14),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5777,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u126 Z2816 126),Z6576,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4606 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5222 u22 22) u29 29) u32 32),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2069 100),Z6014,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3317,(R Z7358 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4810 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,Z5479,Z1379,Z1379⟩,⟨Z2242,(R Z6236 u80 80),Z2242,Z2242⟩,Z3546⟩,⟨⟨Z519,(R (R Z4916 u14 14) u84 84),Z519,Z519⟩,⟨Z1730,(R (R Z5626 u32 32) u109 109),Z1730,Z1730⟩,⟨(R u57 Z2515 57),Z6428,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3808⟩,⟨⟨Z859,(R Z5054 u14 14),Z859,Z859⟩,⟨(R Z1920 u117 117),Z5802,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6636,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5245 u22 22) u32 32),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6060,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,(R Z7524 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4833 u12 12) u32 32) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1485,(R (R Z5519 u29 29) u32 32),Z1485,Z1485⟩,⟨(R u100 Z2285 100),(R Z6304 u80 80),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3641⟩,⟨⟨Z631,(R (R Z4952 u14 14) u29 29),Z631,Z631⟩,⟨Z1755,(R Z5650 u32 32),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6484,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z919,(R Z5099 u84 84),Z919,Z919⟩,⟨Z1955,(R (R Z5828 u109 109) u117 117),Z1955,Z1955⟩,⟨(R u121 Z2950 121),(R Z6808 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4218 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4402 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5150 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),Z5954,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4749 u12 12) u14 14) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1231 u84 84),(R (R Z5289 u22 22) u109 109),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2188,Z6126,Z2188,Z2188⟩,⟨Z3425,(R Z7693 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4869 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1602 u127 127),(R Z5570 u29 29),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u63 Z2413 63),(R Z6362 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),(R (R Z4984 u14 14) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1849 100),(R Z5748 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6544 u28 28),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R (R (R Z3996 u12 12) u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4539 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5187 u84 84) u117 117),Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z5988,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4771 u12 12) u22 22) u32 32) u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1352,(R Z5420 u29 29),Z1352,Z1352⟩,⟨Z2226,(R Z6194 u28 28),Z2226,Z2226⟩,Z3501⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4887 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5611 u32 32),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6404,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1866 100),(R Z5784 u117 117),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6586,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4627 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R (R Z5228 u22 22) u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2073 100),Z6034,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3321,(R Z7463 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z4818 u12 12) u29 29) u76 76) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R Z5490 u117 117),Z1388,Z1388⟩,⟨Z2254,Z6252,Z2254,Z2254⟩,Z3564⟩,⟨⟨Z538,(R (R (R Z4923 u14 14) u22 22) u29 29),Z538,Z538⟩,⟨(R Z1734 u36 36),(R (R Z5630 u32 32) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2522 57),Z6438,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3825⟩,⟨⟨(R u26 Z879 26),(R (R Z5062 u22 22) u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1924,(R Z5807 u117 117),Z1924,Z1924⟩,⟨(R u55 Z2888 55),Z6656,(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4693 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1177 u119 119),(R Z5265 u22 22),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2125 121),Z6074,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3375,Z7561,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4849 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1497 u94 94),(R Z5544 u29 29),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6312 u28 28) u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R Z651 u109 109),(R (R Z4962 u14 14) u117 117),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1763,(R Z5713 u117 117),Z1763,Z1763⟩,⟨Z2611,Z6500,Z2611,Z2611⟩,Z3868⟩,⟨⟨Z935,(R (R Z5109 u29 29) u84 84),Z935,Z935⟩,⟨Z1963,(R Z5835 u109 109),Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z6835,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4224 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4409 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5158 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u55 (R u7 Z1997 7) 55),Z5962,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6953,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5294 u22 22) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨Z3441,(R Z7750 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4873 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,(R Z5578 u29 29),Z1637,Z1637⟩,⟨(R (R Z2448 u109 109) u127 127),Z6370,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3713⟩,⟨⟨(R u71 Z742 71),(R (R Z4988 u14 14) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1853 100),(R Z5766 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6552 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4574 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R Z5212 u22 22),Z1109,Z1109⟩,⟨(R u100 Z2057 100),Z5996,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3197 126),Z7164,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4776 u12 12) u22 22) u76 76) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1365 u28 28),(R Z5437 u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2233,Z6202,Z2233,Z2233⟩,Z3512⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),(R Z5615 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u128 128),(R Z6412 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R Z5039 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R (R Z5792 u109 109) u117 117),Z1885,Z1885⟩,⟨(R u55 Z2832 55),Z6604,(R u55 Z2832 55),(R u55 Z2832 55)⟩,(R (R Z4068 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4639 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z5232 u22 22) u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2080,(R Z6044 u80 80),Z2080,Z2080⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4822 u12 12) u29 29) u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1392,(R Z5503 u117 117),Z1392,Z1392⟩,⟨Z2269,Z6264,Z2269,Z2269⟩,Z3609⟩,⟨⟨Z545,(R (R Z4928 u14 14) u22 22),Z545,Z545⟩,⟨Z1743,(R (R Z5639 u32 32) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2542 121),(R Z6454 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3833⟩,⟨⟨Z909,(R (R Z5066 u22 22) u84 84),Z909,Z909⟩,⟨Z1937,Z5814,Z1937,Z1937⟩,⟨(R (R Z2928 u119 119) u128 128),Z6674,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R (R Z4734 u12 12) u14 14) u22 22) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1205 u22 22),(R Z5271 u22 22),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨Z3382,(R Z7588 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1571 63),(R (R Z5555 u29 29) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2386 126),(R Z6320 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4970 u14 14) u29 29),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1789 u36 36),Z5719,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u55 Z2632 55),Z6508,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3883⟩,⟨⟨Z943,(R (R Z5116 u32 32) u84 84),Z943,Z943⟩,⟨Z1971,Z5841,Z1971,Z1971⟩,⟨(R u121 Z2958 121),Z6884,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4237 u22 22) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4353 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5123 u32 32) u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1976,Z5854,Z1976,Z1976⟩,⟨(R u121 Z2963 121),Z6889,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4742 u12 12) u14 14) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1217,(R (R Z5277 u22 22) u109 109),Z1217,Z1217⟩,⟨Z2166,Z6108,Z2166,Z2166⟩,⟨Z3390,(R Z7593 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4861 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1582,(R (R Z5561 u29 29) u109 109),Z1582,Z1582⟩,⟨(R u126 Z2394 126),(R Z6336 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨Z705,(R (R (R Z4975 u14 14) u29 29) u117 117),Z705,Z705⟩,⟨(R u100 Z1797 100),(R Z5734 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2649 116),Z6518,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4447 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1054,(R (R Z5169 u84 84) u109 109),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z5974,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z6995 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z291,(R (R (R Z4762 u12 12) u76 76) u84 84),Z291,Z291⟩,⟨(R u121 Z1279 121),(R (R Z5303 u22 22) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6178,Z2217,Z2217⟩,⟨Z3470,Z7809,Z3470,Z3470⟩⟩,⟨⟨Z436,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),Z436,Z436⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5601 u32 32),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6380,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3732⟩,⟨⟨(R u71 Z751 71),(R (R Z5017 u14 14) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5772,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 Z2812 126),Z6570,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,(R (R Z5218 u22 22) u117 117),Z1121,Z1121⟩,⟨Z2064,Z6008,Z2064,Z2064⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7275,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4781 u12 12) u22 22) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,Z5461,Z1375,Z1375⟩,⟨Z2239,Z6216,Z2239,Z2239⟩,Z3524⟩,⟨⟨(R Z515 u12 12),(R (R Z4901 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1718,(R Z5622 u32 32),Z1718,Z1718⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R Z5048 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R Z5798 u117 117),Z1898,Z1898⟩,⟨(R u55 Z2838 55),Z6618,(R u55 Z2838 55),(R u55 Z2838 55)⟩,(R Z4098 u14 14)⟩⟩,⟨⟨⟨Z87,(R Z4659 u117 117),Z87,Z87⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R Z5242 u22 22) u32 32),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u57 Z2093 57),Z6054,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5516 u29 29) u32 32),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2276 100),(R Z6294 u80 80),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3633⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4933 u14 14) u22 22) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u100 Z1752 100),(R Z5645 u32 32),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6468,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨(R Z915 u90 90),(R (R Z5071 u22 22) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1952,(R Z5821 u109 109),Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z6761,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4211 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4391 u29 29) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z973,(R Z5145 u84 84),Z973,Z973⟩,⟨(R u7 Z1986 7),(R Z5864 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6893,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4746 u12 12) u14 14) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,(R (R Z5286 u22 22) u109 109),Z1228,Z1228⟩,⟨Z2185,Z6118,Z2185,Z2185⟩,⟨Z3417,Z7637,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4865 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1591,(R Z5567 u29 29),Z1591,Z1591⟩,⟨(R u63 Z2404 63),Z6356,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R (R Z4981 u14 14) u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1846 100),(R Z5743 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6536 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R (R (R Z3984 u12 12) u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4458 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u117 117),(R Z5176 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2038,Z5982,Z2038,Z2038⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7024,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R (R (R Z4766 u12 12) u76 76) u84 84),Z295,Z295⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5308 u22 22) u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2223,Z6188,Z2223,Z2223⟩,Z3489⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4884 u12 12) u76 76),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u1 Z1672 1),(R Z5606 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,Z6390,Z2463,Z2463⟩,Z3738⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5025 u14 14) u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1862 100),(R Z5779 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u126 Z2818 126),Z6580,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4607 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u94 94),(R (R Z5224 u22 22) u29 29),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z6020,Z2070,Z2070⟩,⟨Z3318,(R (R Z7413 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4813 u12 12) u29 29) u32 32) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1381,(R Z5483 u109 109),Z1381,Z1381⟩,⟨Z2243,Z6240,Z2243,Z2243⟩,Z3547⟩,⟨⟨Z531,(R (R (R Z4917 u14 14) u84 84) u117 117),Z531,Z531⟩,⟨Z1731,(R (R Z5627 u32 32) u109 109),Z1731,Z1731⟩,⟨(R u57 Z2516 57),Z6430,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3820⟩,⟨⟨Z864,(R (R Z5058 u22 22) u84 84),Z864,Z864⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5803 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2843 55) 63),Z6638,(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4668,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5260 u22 22) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6062 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7527 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,(R Z5537 u29 29),Z1487,Z1487⟩,⟨(R Z2291 u76 76),(R Z6306 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3642⟩,⟨⟨(R Z647 u109 109),(R Z4955 u14 14),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1756,Z5708,Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6494 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z922,(R (R Z5104 u29 29) u84 84),Z922,Z922⟩,⟨Z1957,(R Z5829 u109 109),Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6814,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4221 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4405 u29 29) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5153 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z5956,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R (R (R (R Z4751 u12 12) u22 22) u76 76) u84 84),Z247,Z247⟩,⟨(R Z1233 u84 84),(R (R Z5290 u22 22) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2189,(R Z6130 u28 28),Z2189,Z2189⟩,⟨Z3427,(R Z7742 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4870 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1603 u127 127),(R (R Z5573 u29 29) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2417 63),(R Z6364 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R (R Z4985 u14 14) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5755,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6546 u28 28),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,(R (R (R Z3997 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4556,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5208 u22 22) u29 29),Z1105,Z1105⟩,⟨(R Z2053 u36 36),(R Z5990 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u116 Z3117 116),Z7154,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4773 u12 12) u22 22) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1358,(R Z5426 u29 29),Z1358,Z1358⟩,⟨Z2228,(R Z6196 u28 28),Z2228,Z2228⟩,Z3503⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5612 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6406,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u1 Z817 1),(R (R Z5033 u14 14) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R u55 Z2828 55),Z6588,(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4633 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),(R (R Z5229 u22 22) u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2074 100),Z6036,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3322,(R Z7464 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4819 u12 12) u29 29) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,Z5491,Z1389,Z1389⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6254 u28 28),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3572⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4924 u14 14) u22 22) u32 32),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1735 u36 36),(R Z5633 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2525 57),Z6440,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3828⟩,⟨⟨(R u26 Z884 26),(R (R Z5063 u22 22) u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1925,Z5808,Z1925,Z1925⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6658,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4709 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z5268 u22 22),Z1182,Z1182⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨Z3376,(R Z7568 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4852 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1498 u94 94),(R (R Z5547 u29 29) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6314 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3649⟩,⟨⟨Z683,(R Z4963 u14 14),Z683,Z683⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨Z2613,Z6502,Z2613,Z2613⟩,Z3875⟩,⟨⟨Z938,(R (R Z5110 u29 29) u84 84),Z938,Z938⟩,⟨Z1965,Z5838,Z1965,Z1965⟩,⟨(R u121 Z2955 121),(R Z6844 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4227 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4425 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z5160 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u71 Z2007 71),Z5964,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z6961 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R (R (R Z4758 u12 12) u76 76) u84 84),Z287,Z287⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5296 u22 22),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2204,Z6150,Z2204,Z2204⟩,⟨Z3443,(R Z7751 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4874 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5579 u29 29),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2449 u109 109),Z6372,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R (R Z4989 u14 14) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5768,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u55 Z2731 55),(R Z6554 u28 28),(R u55 Z2731 55),(R u55 Z2731 55)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4575 u117 117),Z35,Z35⟩,⟨Z1112,(R Z5213 u22 22),Z1112,Z1112⟩,⟨Z2058,Z5998,Z2058,Z2058⟩,⟨(R u126 Z3198 126),(R Z7217 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4777 u12 12) u22 22) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1369,(R Z5438 u32 32),Z1369,Z1369⟩,⟨Z2234,Z6206,Z2234,Z2234⟩,Z3517⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4895 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R Z5618 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6414,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R Z5042 u14 14),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5793 u109 109),Z1893,Z1893⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6606,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R (R Z4069 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4642 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R Z5236 u22 22) u32 32),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨Z3326,Z7501,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4823 u12 12) u29 29) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1393,(R (R Z5512 u29 29) u32 32),Z1393,Z1393⟩,⟨(R u100 Z2270 100),Z6268,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3610⟩,⟨⟨Z599,(R (R (R Z4929 u14 14) u22 22) u109 109),Z599,Z599⟩,⟨Z1746,(R Z5640 u32 32),Z1746,Z1746⟩,⟨(R u121 Z2547 121),(R Z6456 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5067 u22 22) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5817 u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6680,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4736 u12 12) u14 14) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5272 u22 22),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6084,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3384,(R Z7589 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4856 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 Z1572 63),(R Z5556 u29 29),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 Z2388 126),(R Z6322 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z4971 u14 14) u29 29) u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1790 u36 36),(R Z5721 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2642 116),Z6510,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3885⟩,⟨⟨Z954,(R (R Z5117 u32 32) u84 84),Z954,Z954⟩,⟨Z1972,(R Z5843 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2959 121),Z6885,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4239 u22 22) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4354 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z5125 u32 32) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,(R Z5857 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6890,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4743 u12 12) u14 14) u76 76) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R Z5278 u22 22),Z1222,Z1222⟩,⟨Z2177,(R Z6110 u80 80),Z2177,Z2177⟩,⟨Z3412,(R Z7594 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4862 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1584,(R (R (R Z5562 u29 29) u109 109) u117 117),Z1584,Z1584⟩,⟨(R Z2396 u109 109),(R Z6340 u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3677⟩,⟨⟨(R u7 Z707 7),(R (R Z4976 u14 14) u29 29),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1799 100),Z5736,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2665 u119 119),Z6522,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4450 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1060,(R Z5173 u84 84),Z1060,Z1060⟩,⟨(R u71 Z2021 71),Z5976,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3060 121),(R Z6996 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z292,(R (R (R Z4763 u12 12) u76 76) u84 84),Z292,Z292⟩,⟨(R u121 Z1280 121),(R Z5304 u22 22),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6180,Z2219,Z2219⟩,⟨Z3471,Z7812,Z3471,Z3471⟩⟩,⟨⟨Z440,(R (R (R Z4880 u12 12) u76 76) u109 109),Z440,Z440⟩,⟨Z1659,(R Z5603 u32 32),Z1659,Z1659⟩,⟨Z2454,Z6382,Z2454,Z2454⟩,Z3733⟩,⟨⟨(R Z754 u80 80),(R Z5018 u14 14),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1859 100),(R Z5775 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2813 126),Z6572,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1123 u94 94),(R Z5219 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2067 100),Z6010,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7287,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4782 u12 12) u22 22) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1376,Z5468,Z1376,Z1376⟩,⟨Z2240,Z6218,Z2240,Z2240⟩,Z3525⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1720,(R Z5623 u32 32),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R (R Z5051 u14 14) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5799,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6632,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R Z4104 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4662,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6056,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7518,Z3353,Z3353⟩⟩,⟨⟨Z334,(R (R (R Z4831 u12 12) u32 32) u76 76),Z334,Z334⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5517 u29 29) u32 32) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u100 Z2279 100),(R Z6296 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3635⟩,⟨⟨Z626,(R (R Z4934 u14 14) u22 22),Z626,Z626⟩,⟨(R u100 Z1753 100),(R (R Z5647 u32 32) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6472,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5089 u32 32) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1953,(R (R Z5824 u109 109) u117 117),Z1953,Z1953⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6796 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4213 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4399 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5148 u84 84),Z976,Z976⟩,⟨(R u55 (R u7 Z1987 7) 55),Z5866,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4747 u12 12) u14 14) u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5287 u22 22) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z6120,Z2186,Z2186⟩,⟨Z3422,Z7674,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4866 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1600,(R (R Z5568 u29 29) u117 117),Z1600,Z1600⟩,⟨(R u63 Z2407 63),Z6358,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3692⟩,⟨⟨(R u7 Z716 7),(R (R Z4982 u14 14) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5744,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2697 116),(R Z6538 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4459 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),(R (R Z5183 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2044,Z5984,Z2044,Z2044⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7077 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R (R Z4769 u12 12) u22 22) u76 76),Z296,Z296⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5310 u22 22),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2224,Z6190,Z2224,Z2224⟩,Z3495⟩,⟨⟨Z473,(R (R (R Z4885 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨(R u65 Z1689 65),(R (R Z5609 u32 32) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6392,Z2472,Z2472⟩,Z3739⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5029 u14 14) u109 109),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5780,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2821 u117 117),Z6582,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4610,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u94 94),(R (R Z5226 u22 22) u29 29),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,Z6030,Z2071,Z2071⟩,⟨Z3319,(R Z7418 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4816 u12 12) u29 29) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z5485 u109 109),Z1384,Z1384⟩,⟨Z2245,Z6244,Z2245,Z2245⟩,Z3550⟩,⟨⟨Z532,(R (R Z4918 u14 14) u84 84),Z532,Z532⟩,⟨Z1732,(R (R (R Z5628 u32 32) u109 109) u117 117),Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z6432,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R u26 Z866 26),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5804,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u55 Z2848 55),Z6644,(R u55 Z2848 55),(R u55 Z2848 55)⟩,(R (R Z4136 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5261 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6068,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R Z7528 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1495 u94 94),(R (R Z5538 u29 29) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2310,(R Z6308 u80 80),Z2310,Z2310⟩,Z3644⟩,⟨⟨(R Z649 u109 109),(R (R Z4958 u14 14) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨(R u116 Z2590 116),(R Z6496 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3863⟩,⟨⟨Z924,(R (R Z5105 u29 29) u84 84),Z924,Z924⟩,⟨Z1959,(R (R Z5832 u109 109) u117 117),Z1959,Z1959⟩,⟨(R u121 Z2952 121),Z6823,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4222 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4407 u29 29) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5154 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5958,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R (R Z4754 u12 12) u29 29) u76 76) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1234 u84 84),(R Z5292 u22 22),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2194,Z6136,Z2194,Z2194⟩,⟨Z3428,(R Z7743 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4871 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1604 u127 127),(R Z5574 u29 29),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,Z6366,Z2432,Z2432⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R (R Z4986 u14 14) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1851 100),Z5759,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6548 u28 28),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R (R (R Z3998 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R (R Z5209 u22 22) u32 32),Z1106,Z1106⟩,⟨Z2054,(R Z5992 u28 28),Z2054,Z2054⟩,⟨(R Z3120 u128 128),Z7158,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4774 u12 12) u22 22) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1359,(R (R Z5427 u29 29) u117 117),Z1359,Z1359⟩,⟨Z2230,Z6198,Z2230,Z2230⟩,Z3505⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4891 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5613 u32 32) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2482,Z6408,Z2482,Z2482⟩,Z3763⟩,⟨⟨(R u1 Z823 1),(R Z5037 u14 14),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1876,(R Z5790 u109 109),Z1876,Z1876⟩,⟨(R u55 Z2829 55),Z6592,(R u55 Z2829 55),(R u55 Z2829 55)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4634 u109 109) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R (R Z5230 u22 22) u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2075 100),Z6040,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3323,(R Z7465 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4820 u12 12) u29 29) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R Z5499 u117 117),Z1390,Z1390⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6256 u28 28),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3606⟩,⟨⟨(R Z541 u76 76),(R (R Z4926 u14 14) u22 22),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1740 100),(R (R Z5634 u32 32) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2535 121),Z6450,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩,⟨⟨(R Z887 u22 22),(R (R Z5064 u22 22) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1928,(R Z5811 u117 117),Z1928,Z1928⟩,⟨(R u116 Z2917 116),Z6660,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4151 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4711 u117 117),Z141,Z141⟩,⟨Z1189,(R (R Z5269 u22 22) u109 109),Z1189,Z1189⟩,⟨Z2140,Z6078,Z2140,Z2140⟩,⟨Z3378,(R Z7578 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4853 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1499,(R Z5548 u29 29),Z1499,Z1499⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3651⟩,⟨⟨Z685,(R (R (R Z4966 u14 14) u29 29) u32 32),Z685,Z685⟩,⟨(R Z1787 u36 36),Z5715,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u55 Z2625 55),Z6504,(R u55 Z2625 55),(R u55 Z2625 55)⟩,Z3880⟩,⟨⟨Z940,(R (R (R Z5111 u29 29) u84 84) u117 117),Z940,Z940⟩,⟨Z1966,(R Z5839 u117 117),Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z6866,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4230 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4434 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5163 u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u71 Z2010 71),Z5968,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),Z6976,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z288,(R (R (R Z4759 u12 12) u76 76) u84 84),Z288,Z288⟩,⟨(R u121 Z1274 121),(R Z5298 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,Z6172,Z2207,Z2207⟩,⟨Z3445,(R Z7754 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5581 u29 29) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6374,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3725⟩,⟨⟨(R u71 Z746 71),(R Z5007 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1855 100),Z5769,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u55 Z2735 55),(R Z6556 u28 28),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z5214 u22 22) u109 109),Z1114,Z1114⟩,⟨Z2059,Z6000,Z2059,Z2059⟩,⟨(R u126 Z3204 126),Z7224,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4778 u12 12) u22 22) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1370,(R Z5440 u32 32),Z1370,Z1370⟩,⟨Z2236,Z6208,Z2236,Z2236⟩,Z3519⟩,⟨⟨Z493,(R (R Z4896 u12 12) u76 76),Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5619 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6416,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3780⟩,⟨⟨(R u65 Z847 65),(R (R Z5043 u14 14) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R Z5794 u109 109),Z1894,Z1894⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6608,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4650,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R u57 Z2086 57),Z6048,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,Z7503,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4824 u12 12) u29 29) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R (R (R Z5513 u29 29) u32 32) u109 109),Z1427,Z1427⟩,⟨Z2271,Z6272,Z2271,Z2271⟩,Z3611⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4930 u14 14) u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1749 100),(R Z5641 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2548 121),Z6460,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5068 u22 22) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5818 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6690,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4200 u22 22) u29 29)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R (R Z4737 u12 12) u14 14) u29 29) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1207 u32 32),(R (R Z5273 u22 22) u117 117),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6086,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4857 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5557 u29 29),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u126 Z2390 126),(R Z6324 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3666⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4972 u14 14) u29 29),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1791,Z5723,Z1791,Z1791⟩,⟨(R u116 Z2643 116),Z6512,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z958,(R (R Z5118 u32 32) u84 84),Z958,Z958⟩,⟨Z1973,Z5844,Z1973,Z1973⟩,⟨(R u121 Z2960 121),(R Z6886 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4243 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4355 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R (R Z5140 u84 84) u109 109),Z969,Z969⟩,⟨(R u7 Z1981 7),Z5860,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4744 u12 12) u14 14) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1223,(R (R Z5281 u22 22) u117 117),Z1223,Z1223⟩,⟨Z2180,(R Z6112 u80 80),Z2180,Z2180⟩,⟨Z3413,Z7615,Z3413,Z3413⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4863 u12 12) u76 76),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1585,(R (R Z5563 u29 29) u109 109),Z1585,Z1585⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R (R Z4977 u14 14) u29 29),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z5739 u117 117),Z1817,Z1817⟩,⟨(R u116 Z2693 116),Z6524,(R u116 Z2693 116),(R u116 Z2693 116)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4454 u32 32) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R (R Z5174 u84 84) u117 117),Z1070,Z1070⟩,⟨(R Z2024 u119 119),Z5978,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3069 u127 127),(R Z6997 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z293,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),Z293,Z293⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5305 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2220,Z6182,Z2220,Z2220⟩,⟨Z3472,Z7824,Z3472,Z3472⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1663 1),(R (R Z5604 u32 32) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6384,Z2459,Z2459⟩,Z3735⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R Z5021 u14 14) u109 109),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5776,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u126 Z2815 126),Z6574,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4603,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1124 u94 94),(R Z5220 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2068 100),Z6012,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4800 u12 12) u32 32) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,Z5470,Z1378,Z1378⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,Z3545⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4908 u14 14) u32 32) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1729,(R (R Z5625 u32 32) u109 109),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6426,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3806⟩,⟨⟨(R u65 Z856 65),(R (R Z5052 u14 14) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),Z5800,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u55 Z2840 55) 63),Z6634,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,(R (R Z4105 u14 14) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5244 u22 22) u32 32),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6058,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,(R Z7523 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4832 u12 12) u32 32) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5518 u29 29) u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2282 100),(R Z6300 u80 80),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3637⟩,⟨⟨Z628,(R (R Z4935 u14 14) u22 22),Z628,Z628⟩,⟨(R u100 Z1754 100),(R (R Z5648 u32 32) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6476,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3860⟩,⟨⟨Z917,(R Z5095 u84 84),Z917,Z917⟩,⟨Z1954,(R Z5825 u109 109),Z1954,Z1954⟩,⟨(R u121 Z2949 121),Z6802,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4215 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4401 u29 29),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R (R Z5149 u84 84) u109 109),Z982,Z982⟩,⟨(R u7 Z1990 7),(R Z5869 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6895,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4748 u12 12) u14 14) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5288 u22 22) u109 109) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2187,Z6124,Z2187,Z2187⟩,⟨Z3424,Z7675,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1601 u127 127),(R Z5569 u29 29),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2408,Z6360,Z2408,Z2408⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1848 100),(R Z5747 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6542 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,(R (R (R Z3994 u12 12) u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R Z5184 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2050,Z5986,Z2050,Z2050⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7079 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R (R (R (R Z4770 u12 12) u22 22) u29 29) u76 76),Z298,Z298⟩,⟨Z1341,(R (R Z5418 u29 29) u32 32),Z1341,Z1341⟩,⟨Z2225,Z6192,Z2225,Z2225⟩,Z3498⟩,⟨⟨Z484,(R (R Z4886 u12 12) u76 76),Z484,Z484⟩,⟨(R u65 Z1692 65),(R Z5610 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6402,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z811,(R (R Z5031 u14 14) u109 109),Z811,Z811⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5783 u117 117),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u55 Z2826 55),Z6584,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1129,(R (R (R Z5227 u22 22) u29 29) u109 109),Z1129,Z1129⟩,⟨Z2072,Z6032,Z2072,Z2072⟩,⟨Z3320,(R (R Z7449 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4817 u12 12) u29 29) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,Z5489,Z1387,Z1387⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,Z3551⟩,⟨⟨Z535,(R (R Z4922 u14 14) u22 22),Z535,Z535⟩,⟨(R Z1733 u36 36),(R (R Z5629 u32 32) u109 109),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2521 57),Z6434,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3824⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5805,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2878,Z6654,Z2878,Z2878⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4683,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5264 u22 22) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z6070,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3373,Z7557,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1496 u94 94),(R Z5539 u29 29),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6310 u28 28) u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R Z650 u109 109),(R Z4961 u14 14),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1758,Z5711,Z1758,Z1758⟩,⟨(R u116 Z2602 116),Z6498,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3866⟩,⟨⟨Z926,(R (R Z5108 u29 29) u84 84),Z926,Z926⟩,⟨Z1960,(R (R Z5833 u109 109) u117 117),Z1960,Z1960⟩,⟨(R u121 Z2953 121),(R Z6829 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4223 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4408 u29 29) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5155 u84 84),Z1023,Z1023⟩,⟨(R u55 (R u7 Z1996 7) 55),Z5960,(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6947,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R (R Z4755 u12 12) u32 32) u76 76) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R Z5293 u22 22),Z1235,Z1235⟩,⟨Z2196,Z6142,Z2196,Z2196⟩,⟨Z3430,(R Z7744 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1605 u127 127),(R (R Z5577 u29 29) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2434,Z6368,Z2434,Z2434⟩,Z3712⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5765 u109 109),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6550 u28 28),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4567,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5211 u22 22),Z1108,Z1108⟩,⟨(R Z2055 u36 36),Z5994,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7159,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4775 u12 12) u22 22) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R Z5428 u29 29),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2232,Z6200,Z2232,Z2232⟩,Z3506⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4892 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5614 u32 32),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,(R Z6410 u28 28),Z2485,Z2485⟩,Z3775⟩,⟨⟨(R u65 Z840 65),(R (R Z5038 u14 14) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5791 u109 109),Z1879,Z1879⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6602,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R (R Z4066 u14 14) u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4635 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R (R Z5231 u22 22) u29 29) u117 117),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2076,(R Z6042 u80 80),Z2076,Z2076⟩,⟨Z3324,(R Z7491 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4821 u12 12) u29 29) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1391,Z5500,Z1391,Z1391⟩,⟨(R (R Z2267 u12 12) u36 36),Z6260,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3608⟩,⟨⟨(R Z544 u76 76),(R (R Z4927 u14 14) u22 22),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u100 Z1741 100),(R Z5636 u32 32),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2541 121),Z6452,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨Z897,(R (R (R Z5065 u22 22) u84 84) u109 109),Z897,Z897⟩,⟨Z1931,(R Z5812 u117 117),Z1931,Z1931⟩,⟨(R u116 Z2923 116),Z6664,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R (R Z4733 u12 12) u14 14) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5270 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2145,Z6080,Z2145,Z2145⟩,⟨Z3380,Z7584,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4854 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1553,(R Z5549 u29 29),Z1553,Z1553⟩,⟨(R Z2321 u61 61),(R Z6318 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3661⟩,⟨⟨Z696,(R (R Z4969 u14 14) u29 29),Z696,Z696⟩,⟨(R Z1788 u36 36),Z5718,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u55 Z2630 55),Z6506,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3881⟩,⟨⟨Z942,(R (R Z5112 u29 29) u84 84),Z942,Z942⟩,⟨Z1969,Z5840,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6878,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4231 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4445 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u29 29),(R (R Z5166 u84 84) u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2012 71),(R Z5970 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z6986,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z289,(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z5300 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,(R Z6174 u80 80),Z2210,Z2210⟩,⟨Z3446,(R Z7755 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5582 u29 29) u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6376,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3727⟩,⟨⟨(R u71 Z748 71),(R (R Z5008 u14 14) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5770 u117 117),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6558 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4584,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1115,(R Z5215 u22 22),Z1115,Z1115⟩,⟨(R u100 Z2061 100),Z6002,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3205 126),(R Z7253 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4779 u12 12) u22 22) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨Z2237,Z6212,Z2237,Z2237⟩,Z3521⟩,⟨⟨Z506,(R (R (R Z4898 u12 12) u76 76) u117 117),Z506,Z506⟩,⟨Z1706,(R Z5620 u32 32),Z1706,Z1706⟩,⟨(R (R Z2505 u80 80) u128 128),Z6418,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3782⟩,⟨⟨(R u65 Z849 65),(R Z5044 u14 14),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5796,Z1895,Z1895⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6610,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,(R Z4078 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4654,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R (R Z5240 u22 22) u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z6050,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,Z7506,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5514 u29 29) u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u100 Z2273 100),Z6276,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3613⟩,⟨⟨(R Z621 u14 14),(R (R Z4931 u14 14) u22 22),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u100 Z1750 100),(R (R Z5643 u32 32) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2556 u117 117),Z6462,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3840⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5069 u22 22) u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5819 u109 109) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6713,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4738 u12 12) u14 14) u32 32) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1210,(R Z5274 u22 22),Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),Z6090,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,(R Z7591 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4859 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1580,(R (R Z5559 u29 29) u109 109),Z1580,Z1580⟩,⟨(R u126 Z2391 126),(R Z6328 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3668⟩,⟨⟨(R Z703 u94 94),(R (R Z4973 u14 14) u29 29),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1794 100),(R Z5727 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2647 116),Z6514,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R (R Z3974 u12 12) u14 14) u76 76)⟩,⟨⟨(R Z964 u84 84),(R (R Z5120 u32 32) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1974,(R Z5847 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2961 121),Z6887,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36655 ok36655)
