import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s29520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785690750451723) (lf 90117) (lf 90117)) (node (lf 125906229436579) (lf 8855464075059188760628) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 1103492970520854566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789637) (lf 6272631660065350516762) (lf 15369789637) (lf 15369789637))) (node (node (lf 1155085) (lf 900825487650652224) (lf 1155085) (lf 1155085)) (node (lf 26391299260428) (lf 8855392020763685584954) (lf 26391299260428) (lf 26391299260428)) (node (lf 13758980291) (lf 8191029983444245594120) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 936849888703545382) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 6715425576528734748700) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8265123241897275113548) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 8191048000041778364428) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023655) (lf 936856480538820676) (lf 2023655) (lf 2023655))) (node (node (lf 10738704538) (lf 8043699245025388494892) (lf 10738704538) (lf 10738704538)) (node (lf 1564735) (lf 134702523580428) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987481672) (lf 882790193923571732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3260711))) (node (node (node (lf 1597575) (lf 819754097556504628) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 8486367065097252634678) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1103512762401538096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941383) (lf 101165405241370) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 981894678989979720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 9150485886046581620800) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 882806691161735176) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129789599792) (lf 882806693846089776) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 83418980840616371454885892) (lf 8855301932278463594524) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134152768102564) (lf 9150593983432754987092) (lf 134152768102564) (lf 134152768102564)) (node (lf 8855446076609906966672) (lf 7010528436916257636364) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7919747134)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 864796144299327646) (lf 134703328296980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338139) (lf 101166210138132) (lf 6510338139) (lf 6510338139)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 1116991672695062580) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 8265123229802647207990) (lf 12416589989) (lf 12416589989)) (node (lf 1646665) (lf 1103496271471706186) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 909828290536620064) (lf 2040037) (lf 2040037))) (node (node (lf 1695889) (lf 1117009263874179079) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 8486511185782886891584) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 8781650052977196253192) (lf 6376005711) (lf 6376005711)) (node (lf 9445818464107209818288) (lf 909831590682116158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269787) (lf 8855419025868775440412) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 8486529217773582450784) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734814781461) (lf 1071957875780075532) (lf 46734814781461) (lf 46734814781461)) (lf 3318163)) (node (node (lf 123708011454623) (lf 8043645206227906461748) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 1103475377529241626) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332622901328) (lf 936859778536783892) (lf 53332622901328) (lf 53332622901328)) (lf 3342703))) (node (node (node (lf 1237127) (lf 1080963973643681803) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 7822284280641524072506) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455614601) (lf 738665108095533064) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723248842) (lf 891813892295540772) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5435957257) (lf 1117015862219309152) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 9150539933640156676168) (lf 11879686289) (lf 11879686289)) (node (lf 16040714439) (lf 1071933684510261260) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 114361558040656) (lf 1859763) (lf 1859763))) (node (node (lf 6862900449933387776138) (lf 8412535047308448284716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1116998273120780468) (lf 1103478674856214536) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135254830104774) (lf 8781650055176219508748) (lf 135254830104774) (lf 135254830104774)) (lf 3260687)) (node (node (lf 15235063971) (lf 8855355988668131672116) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1103478676735262756) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 7305793441184017317910) (lf 6778806307) (lf 6778806307)) (lf 954848888546885643)))) (node (node (node (node (lf 286731) (lf 954857688331354156) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 9150666023434607001652) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 1103512761730449446) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 981890281211904064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 9150566947541339553850) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698504387) (lf 693629115311538184) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 7231979452087373643814) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 8486313007608072929308) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8486529206778466173004) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 828750301761896460) (lf 123709085556937) (lf 123709085556937)) (node (lf 991350) (lf 1071971067906162768) (lf 991350) (lf 991350))) (node (node (lf 1302559) (lf 8412670155297269645356) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1103496267310956556) (lf 4362592303) (lf 4362592303)) (node (lf 51683154083866) (lf 765699900402040852) (lf 51683154083866) (lf 51683154083866)) (lf 3195179))) (node (node (node (lf 1335443) (lf 900818890580885556) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 8412616117599299239990) (lf 12282355879) (lf 12282355879)) (node (lf 56630151028807) (lf 134704134553680) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504023753) (lf 882790195266093082) (lf 15504023753) (lf 15504023753))) (node (node (lf 253969) (lf 1117002666804314119) (lf 253969) (lf 253969)) (node (lf 7449468967) (lf 9150503900445091135552) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 7231979435594699227144) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 101166881636400) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 8412616103305648078876) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 8855473099850629562452) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6107603027) (lf 828759097855049740) (lf 6107603027) (lf 6107603027)) (lf 17249018081)) (node (node (lf 12819095707) (lf 7822239241346715402292) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 16442392596) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 999892582073188372) (lf 123710025195727) (lf 123710025195727)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 837769595577647158) (lf 11074084997) (lf 11074084997)) (node (lf 1515685) (lf 9150566945342316298294) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 134705073340504) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974473) (lf 7674701306558673305632) (lf 1974473) (lf 1974473))) (node (node (lf 1302663) (lf 1008926169741606923) (lf 1302663) (lf 1302663)) (node (lf 62125695672337) (lf 8855464081656258527296) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449731147) (lf 738667307118788620) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 1071961177267748926) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 9150621011627589025888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 46734747664404) (lf 855760900920426508) (lf 46734747664404) (lf 46734747664404)) (lf 3211529)) (node (node (lf 123708011454609) (lf 8855301945472603127860) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231119008) (lf 1103472079396962336) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490641) (lf 130849266401300) (lf 141302345490641) (lf 141302345490641)) (lf 774704900767711243))) (node (node (node (lf 13490004101) (lf 864793387331960843) (lf 13490004101) (lf 13490004101)) (node (lf 11745452195) (lf 8486367067296275890234) (lf 11745452195) (lf 11745452195)) (node (lf 13490495625) (lf 891787497707831304) (lf 13490495625) (lf 13490495625)) (node (lf 130857051963562) (lf 999900283352629284) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9731940489) (lf 1117018059967332363) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 8412724213885960978504) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 5903651734897633214476) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 7305793463174249873470) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 7379562415175108132908) (lf 1286173) (lf 1286173)) (node (lf 34088820293658) (lf 1103490769484300296) (lf 34088820293658) (lf 34088820293658)) (node (lf 135254830006422) (lf 747680004065902612) (lf 135254830006422) (lf 135254830006422)) (lf 3227927)) (node (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1103490771363348516) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 891795195497594902) (lf 15369789603) (lf 15369789603)) (lf 1026906483658555403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883859898412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 8412553067204515938358) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 1103490771766001706) (lf 117111478853765) (lf 117111478853765)) (node (lf 531485236082262054) (lf 7674611231267590848538) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 112710479126669) (lf 1035933474257109003) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693907620) (lf 9150611983537613340730) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921869) (lf 7305631303900850290696) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194287) (lf 909828291207708714) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465171) (lf 7084369465202851627036) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 9150666036628746534988) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 828752500785184780) (lf 123709085556881) (lf 123709085556881)) (lf 17249018041)) (node (node (lf 6375612447) (lf 8265123224305089069100) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 134700240912404) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 936836688792256532) (lf 122610245001371) (lf 122610245001371)) (lf 3211569))) (node (node (node (lf 1089541) (lf 954862082686615563) (lf 1089541) (lf 1089541)) (node (lf 12416508069) (lf 8855355989767643299894) (lf 12416508069) (lf 12416508069)) (node (lf 12027736546106405347334) (lf 134702925807678) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1974503) (lf 828753601639006240) (lf 1974503) (lf 1974503))) (node (node (lf 647179) (lf 1026932871938015243) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 8855392024062220468288) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027697860) (lf 7305793433487435923464) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303419363537) (lf 7453340386469849055280) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972877333) (lf 9150503880653881835548) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091751) (lf 8486511200076538052698) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916739) (lf 8191147079233580695564) (lf 14295916739) (lf 14295916739)) (lf 17248821441)) (node (node (lf 14966841503) (lf 8855256909476329340980) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 1103473178237517846) (lf 35738289045536) (lf 35738289045536)) (node (lf 14967070927) (lf 107764488110100) (lf 14967070927) (lf 14967070927)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 954863185889493046) (lf 13221798021) (lf 13221798021)) (node (lf 1515657) (lf 9150593966940080570422) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 5903588682303826657288) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960203) (lf 8781587015776552484896) (lf 16040960203) (lf 16040960203))) (node (node (lf 1695903) (lf 1080983764853276683) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678096) (lf 9150666030031676768320) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 101164465160204) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 107764488273988) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 7379508371979579588652) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639157) (lf 9150666049822886068324) (lf 12416639157) (lf 12416639157)) (node (lf 134154714497220) (lf 8191246158425383026700) (lf 134154714497220) (lf 134154714497220)) (lf 3178765)) (node (node (lf 1008911880453079184) (lf 8043681235024925491252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4765294659) (lf 1103489671583268896) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668560) (lf 720658409657204758) (lf 140752589668560) (lf 140752589668560)) (lf 819740903416971292))) (node (node (node (lf 106507) (lf 981886979388424203) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8265042167208377647162) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1071931485487005704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941677) (lf 882795692824231972) (lf 1941677) (lf 1941677))) (node (node (lf 10805715081) (lf 1117019160485757030) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 8486529204579442917448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192781) (lf 6493947545257412608012) (lf 62128917192781) (lf 62128917192781)) (node (lf 991351) (lf 891817185730150462) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 9150449846254446313516) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 1103503963624030216) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 882787994900283412) (lf 6510288981) (lf 6510288981)) (lf 3244315)) (node (node (lf 55528894341157) (lf 8412697181293080428596) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 1103503965503078436) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 6051252716781923729434) (lf 1859779) (lf 1859779)) (lf 1080949679992307723)))) (node (node (node (node (lf 1335429) (lf 1116987273641295879) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1103490772168654896) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 8191147086930162090010) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 1116998268757737483) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 7822320312737077985344) (lf 1433647) (lf 1433647)) (node (lf 360330306353922060) (lf 747672310840082440) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 1974385) (lf 7674701312056231444522) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 7084387479601361141788) (lf 5704687637) (lf 5704687637)) (node (lf 3557064724) (lf 9150566961834990714964) (lf 3557064724) (lf 3557064724)) (node (lf 132506252353681) (lf 7453232280287582666764) (lf 132506252353681) (lf 132506252353681)) (lf 2007277)) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 134701583253524) (lf 105015911309487) (lf 105015911309487)) (node (lf 122060489179290) (lf 101166075904020) (lf 122060489179290) (lf 122060489179290)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 1008905279020367883) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 8412670160794827784246) (lf 11879637129) (lf 11879637129)) (node (lf 15503794375) (lf 1103503967650562116) (lf 15503794375) (lf 15503794375)) (node (lf 16712081637) (lf 792721501253402656) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 8486484164185122619456) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027648652) (lf 891787498916200456) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057660081) (lf 999895880608448560) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214764553) (lf 8855392004271011168284) (lf 2214764553) (lf 2214764553)) (node (lf 135802102669463) (lf 8855464095949909688410) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728659) (lf 909828289194442764) (lf 1728659) (lf 1728659)) (lf 3195139)) (node (node (lf 53330676293661) (lf 8264979113515059462196) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 1103503964563554326) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 122058139484180) (lf 53332690018385) (lf 53332690018385)) (lf 3318163))) (node (node (node (lf 188423) (lf 1008906378532012043) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 8855473083357955145782) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614661) (lf 630578720528236552) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040878283) (lf 828755800930730020) (lf 16040878283) (lf 16040878283))) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 8265096218100487585864) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 909804095509004300) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 6863008545114027376684) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 1103464381204840456) (lf 16711622839) (lf 16711622839)) (node (lf 14161600663) (lf 936825694213242892) (lf 14161600663) (lf 14161600663)) (lf 3326221)) (node (node (lf 2886000675) (lf 8855337974269622157364) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 134700912541728) (lf 13356277955) (lf 13356277955)) (node (lf 140752589553824) (lf 747680007421476886) (lf 140752589553824) (lf 140752589553824)) (lf 900805696441352220))) (node (node (node (lf 1155211) (lf 1080966172666970123) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 9150503897146556252218) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 7231799291609604079624) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676941) (lf 855785095410728998) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1117024657037197323) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 9150666034429723279432) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 7305604284502109274124) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974903) (lf 999903577189843006) (lf 974903) (lf 974903))) (node (node (lf 15944663597068) (lf 8412616112101741101100) (lf 15944663597068) (lf 15944663597068)) (node (lf 104466155454618) (lf 1103472078054785036) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526963769417) (lf 738675003700232212) (lf 66526963769417) (lf 66526963769417)) (lf 3195173)) (node (node (lf 11611185315) (lf 8486511179185817124916) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 134702523793446) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778798148) (lf 7231844337501482516506) (lf 6778798148) (lf 6778798148)) (lf 810742494416699403))))) (node (node (node (node (node (lf 286725) (lf 900814488306286599) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 9150611980239078457396) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342723) (lf 1103496269055787046) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676933) (lf 6493992588950267789338) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 918839882200645643) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 9150539925943575281722) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 8781325793804024987656) (lf 14698520779) (lf 14698520779)) (node (lf 62129856897071) (lf 101166210547750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403111059) (lf 7379508363183486566428) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 8855419052257054507084) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 8781343810401557757964) (lf 132505178595533) (lf 132505178595533)) (node (lf 16577781943) (lf 999906875724726340) (lf 16577781943) (lf 16577781943))) (node (node (lf 87971467575436) (lf 9150503889449974857772) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356244535) (lf 1103489670241091596) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 891797393312530452) (lf 1794139) (lf 1794139)) (lf 3309863))) (node (node (node (lf 1204363) (lf 837768490630152203) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 8855301946572114755638) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 134703329247300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 7453340374375221149722) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980976582794) (lf 1008916274136809483) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3154468903) (lf 7822338327135587500096) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 891813890416492552) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129789599792) (lf 891813893100847152) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 3691241495) (lf 9150449837458353291292) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 8486529211176512684116) (lf 1499191) (lf 1499191)) (node (lf 8855446076609906933904) (lf 7453250294686092181516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7919616062)) (node (node (lf 12819112095) (lf 9150620983040286703660) (lf 12819112095) (lf 12819112095)) (node (lf 864796144299262110) (lf 134703462531092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087631) (lf 792726996127137812) (lf 6376087631) (lf 6376087631)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 1116991671687872523) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 8412697182392592056374) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453701) (lf 134703731114058) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 101165807894560) (lf 1876169) (lf 1876169))) (node (node (lf 1302667) (lf 1117009264881107028) (lf 1302667) (lf 1302667)) (node (lf 62126769446959) (lf 8855446067257749012544) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449747535) (lf 675616911396077580) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 936853188446388286) (lf 974947) (lf 974947))) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 8855464099248444571744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 7231979437793722482700) (lf 48933972254741) (lf 48933972254741)) (lf 3326211)) (node (node (lf 106113677893777) (lf 8265006135112823734324) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 1103492969715548186) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332622901280) (lf 114355115524116) (lf 53332622901280) (lf 53332622901280)) (lf 3252619))) (node (node (node (lf 1368199) (lf 1116992772206690358) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 8043645209526441345082) (lf 11611234467) (lf 11611234467)) (node (lf 13490512009) (lf 747672307484491784) (lf 13490512009) (lf 13490512009)) (node (lf 130857723248810) (lf 909828290805055524) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288604689) (lf 1035953265466703883) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 8412697192288196706376) (lf 16174686381) (lf 16174686381)) (node (lf 16040845519) (lf 5682272791614206427148) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 999913478834339920) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 8855256905078282829868) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 134702523547656) (lf 1531963) (lf 1531963)) (node (lf 122059885166742) (lf 693636807732150292) (lf 122059885166742) (lf 122059885166742)) (lf 3293455)) (node (node (lf 11476983971) (lf 9150503893848021368884) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 134702523777060) (lf 14161600707) (lf 14161600707)) (node (lf 6913024067) (lf 7674728322658879438870) (lf 6913024067) (lf 6913024067)) (lf 954848892238331932)))) (node (node (node (node (lf 548875) (lf 981879282806915083) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 7379535399074901999670) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182403) (lf 1103478677137915946) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 6494019610548032061466) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95117487743109) (lf 1008911876090232843) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577741) (lf 8412724206189379584058) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 8191047997842755108872) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143398363182) (lf 855775194571587622) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14161240211) (lf 8855247889082935050268) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8855464088253328293964) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 7231844329804901122060) (lf 132505178579145) (lf 132505178579145)) (lf 8121139288)) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 134699570364428) (lf 4362592287) (lf 4362592287)) (node (lf 51683154018330) (lf 101165807435796) (lf 51683154018330) (lf 51683154018330)) (lf 3244331))) (node (node (node (lf 1597587) (lf 918833285130780683) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 8855337975369133785142) (lf 15503646887) (lf 15503646887)) (node (lf 12027628456416746422278) (lf 16443179096) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892581) (lf 936833390794637338) (lf 1892581) (lf 1892581))) (node (node (lf 90119) (lf 1117002667811340360) (lf 90119) (lf 90119)) (node (lf 7449600047) (lf 8265096213702441074752) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323589) (lf 7305766411889671651336) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248952559) (lf 999900284157935664) (lf 17248952559) (lf 17248952559))) (node (node (lf 819742003734659206) (lf 9150485866255372320796) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531458844581576726) (lf 9150621005030519259220) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107586627) (lf 7010555458514021908492) (lf 6107586627) (lf 6107586627)) (lf 17249018049)) (node (node (lf 14966579355) (lf 8043600170231632674868) (lf 14966579355) (lf 14966579355)) (node (lf 35738356162593) (lf 134705073340436) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 101166881308692) (lf 123710025195679) (lf 123710025195679)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 864791188308672523) (lf 13221568645) (lf 13221568645)) (node (lf 1351817) (lf 8412724203990356328502) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 134706147213400) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040009) (lf 855771896036704288) (lf 2040009) (lf 2040009))) (node (node (lf 1433735) (lf 1008926172627337306) (lf 1433735) (lf 1433735)) (node (lf 62126769446929) (lf 9150611986836148224064) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989319) (lf 747674506507747340) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 891820490707484740) (lf 811059) (lf 811059))) (node (node (lf 85232590957988797898440714) (lf 9150611967044938924060) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076653869361651826838) (lf 9150666047623862812768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48384216432660) (lf 8191210129628363997196) (lf 48384216432660) (lf 48384216432660)) (lf 3227913)) (node (node (lf 864779649745649808) (lf 9150449850652492824628) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1153027620231053472) (lf 1103473178908606496) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 123710025113761) (lf 6272586621870053474326) (lf 123710025113761) (lf 123710025113761)) (lf 774704907143184412))) (node (node (node (lf 13490069641) (lf 900822189115768890) (lf 13490069641) (lf 13490069641)) (node (lf 12550791339) (lf 8855301948771138011194) (lf 12550791339) (lf 12550791339)) (node (lf 14027399305) (lf 936823494652624904) (lf 14027399305) (lf 14027399305)) (node (lf 1974509) (lf 1071957877390688292) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 1117018061242564708) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 8486511190180933402696) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 6051225687487578062860) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 7674728344649111994430) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 7822284272944942678060) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820228122) (lf 1103492968507588616) (lf 34088820228122) (lf 34088820228122)) (node (lf 1108007568218308758) (lf 765694402843820052) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277079)) (node (node (lf 8338730055520019054755) (lf 8486457135990288580660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1103492970386636836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 936831191771381782) (lf 1892579) (lf 1892579)) (lf 1026906486276390940)))) (node (node (node (node (lf 1106053) (lf 1026915279751708683) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 8486340043499488362550) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 134701583630378) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 765696604954247194) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 1080969472745799744) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907596) (lf 9150620990736868098106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 7674566185375712411656) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 936849888971980842) (lf 16040911055) (lf 16040911055))) (node (node (lf 3557007381) (lf 7822239228152575868956) (lf 3557007381) (lf 3557007381)) (node (lf 3557179428) (lf 8412697198885266473044) (lf 3557179428) (lf 3557179428)) (node (lf 132505178579089) (lf 7010501415318493364236) (lf 132505178579089) (lf 132505178579089)) (lf 1153058410315284664)) (node (node (lf 2080595991) (lf 8412697176895033917484) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 134700912082964) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 87966836064276) (lf 120410684874907) (lf 120410684874907)) (lf 3244337))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 9150503894947532996662) (lf 11208532105) (lf 11208532105)) (node (lf 12027736546106338197510) (lf 1103490773510832196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711999689) (lf 828755800662294560) (lf 16711999689) (lf 16711999689))) (node (node (lf 385055) (lf 1035940071326973963) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 9150539929242110165056) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 7674728314962298044424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363505) (lf 855780692129726512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214780937) (lf 8043735265026314502172) (lf 2214780937) (lf 2214780937)) (node (lf 105015777091735) (lf 8855446081551400173658) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 855785093665898508) (lf 14295916691) (lf 14295916691)) (lf 1157561459784024256)) (node (node (lf 1318945) (lf 9150404814656219037748) (lf 1318945) (lf 1318945)) (node (lf 4362469408) (lf 134702523662358) (lf 4362469408) (lf 4362469408)) (node (lf 14967070879) (lf 111063023042580) (lf 14967070879) (lf 14967070879)) (lf 3244369))) (node (node (node (lf 882795696314450053) (lf 981884780365135883) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 828759099600830600) (lf 8486529194683838267446) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 6272523563778688778248) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960171) (lf 999887084515426336) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695919) (lf 1117012562409111563) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333661712) (lf 8486421118188385828936) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14027448519) (lf 855760899175251980) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 999906881764573252) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 8043591158634331406380) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297269) (lf 9150666050922397696102) (lf 136901614297269) (lf 136901614297269)) (node (lf 16376307908) (lf 909804096448970764) (lf 16376307908) (lf 16376307908)) (lf 3195149)) (node (node (lf 1008911880453062800) (lf 8265042163909842763828) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033730115) (lf 1103490771094913056) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 8191075027137100775446) (lf 123709957996704) (lf 123709957996704)) (lf 837755296490422283))) (node (node (node (lf 221195) (lf 1008908580441292858) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 8412616119798322495546) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 5903633718300100444168) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177957) (lf 909817290588504100) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 1117019159478976523) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8855464086054305038408) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 828747003226963980) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 909831584239665214) (lf 8121147495) (lf 8121147495))) (node (node (lf 144131132739452940) (lf 7527172396562072010796) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 105015911211163) (lf 1103512759717183496) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 891795194289242132) (lf 66526426865737) (lf 66526426865737)) (lf 3277083)) (node (node (lf 55528894275589) (lf 8486484157588052852788) (lf 55528894275589) (lf 55528894275589)) (node (lf 46734412161093) (lf 1103512761596231716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 6272613645666841002010) (lf 1859747) (lf 1859747)) (lf 1116978478555529244)))) (node (node (node (node (lf 1597573) (lf 1116987274648551468) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8043645207327418089526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 1103492971191943216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 891813891624452122) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552966797) (lf 918844280247222283) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 8265042170506912530496) (lf 3288719403) (lf 3288719403)) (node (lf 43985633099788) (lf 8191102041038283653128) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856716849) (lf 8191210146121038413866) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004465157) (lf 8043618171436002656284) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296319140) (lf 8412724220483030745172) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855446076609906966728) (lf 8191102043237306908684) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17181868268)) (node (node (lf 6375596055) (lf 8486511174787770613804) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 134701985955860) (lf 105015911309471) (lf 105015911309471)) (node (lf 120410617757850) (lf 855774093314916372) (lf 120410617757850) (lf 120410617757850)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 1035926877187244043) (lf 1409392645) (lf 1409392645)) (node (lf 1450151) (lf 8486457137089800208438) (lf 1450151) (lf 1450151)) (node (lf 15503777987) (lf 1103512763743715396) (lf 15503777987) (lf 15503777987)) (node (lf 16175112393) (lf 855785095008075808) (lf 16175112393) (lf 16175112393))) (node (node (lf 1187975) (lf 981901276328181844) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 8855419045659984740416) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 909801897425715208) (lf 1695823) (lf 1695823)) (node (lf 17248952529) (lf 1071953475720118320) (lf 17248952529) (lf 17248952529))) (node (node (lf 5972959253) (lf 9150539909450900865052) (lf 5972959253) (lf 5972959253)) (node (lf 105015642841255) (lf 9150612001129799385178) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 936849886958714892) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 6510092321) (lf 9150422829054728552500) (lf 6510092321) (lf 6510092321)) (node (lf 141300197744817) (lf 1103512760656707606) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018337) (lf 130854232637460) (lf 53332690018337) (lf 53332690018337)) (lf 3342687))) (node (node (node (lf 319495) (lf 1008906381418037302) (lf 319495) (lf 319495)) (node (lf 10994520702000933650442) (lf 9150620988537844842550) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490512069) (lf 675614712372822024) (lf 13490512069) (lf 13490512069)) (node (lf 16040878251) (lf 7010528450110397169700) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473613) (lf 1080987063388209163) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 8412670170690432434248) (lf 12953460911) (lf 12953460911)) (node (lf 14966972619) (lf 936825693675880460) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 936859785516154954) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 7379517379178834346028) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 1103469878763061256) (lf 12953526453) (lf 12953526453)) (node (lf 14966907031) (lf 8191291194421656813580) (lf 14966907031) (lf 14966907031)) (lf 3162383)) (node (node (lf 3422904355) (lf 9150485879449511854132) (lf 3422904355) (lf 3422904355)) (node (lf 13624713411) (lf 1103512761327796256) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 792716003695263766) (lf 1859683) (lf 1859683)) (lf 900805692213133323))) (node (node (node (lf 1269899) (lf 1116994971229945914) (lf 1269899) (lf 1269899)) (node (lf 26391299309604) (lf 8265096210403906191418) (lf 26391299309604) (lf 26391299309604)) (node (lf 120410416455883) (lf 7305586267904576503816) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 882806693175001126) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638256168252833928) (lf 1117024658312331376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 8486457149184428113996) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 7453178237092054122508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 7674737355146901635140) (lf 7986798647) (lf 7986798647))) (node (node (lf 17594132365324) (lf 8486403088396713525292) (lf 17594132365324) (lf 17594132365324)) (node (lf 104466155389082) (lf 1103473177566429196) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510288969) (lf 765696601867108372) (lf 6510288969) (lf 6510288969)) (lf 3162407)) (node (node (lf 12148056227) (lf 8855446060660679245876) (lf 12148056227) (lf 12148056227)) (node (lf 55531042021381) (lf 1103486373450989606) (lf 55531042021381) (lf 55531042021381)) (node (lf 6778798116) (lf 7305631313796454940698) (lf 6778798116) (lf 6778798116)) (lf 810742500255236140))))) (node (node (node (node (node (lf 548869) (lf 918828887084204043) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 8855473082258443518004) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853827) (lf 134701315194918) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369543845) (lf 7231862351899992031258) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 954868679756480523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8412697184591615311930) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 5903651732698609958920) (lf 13893198019) (lf 13893198019)) (node (lf 7584210991) (lf 999900283486847014) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 8043591149838238384156) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 9150566957436944203852) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 6051252709085342334988) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023607) (lf 936857580050448454) (lf 2023607) (lf 2023607))) (node (node (lf 10537353356) (lf 8043735273822407524396) (lf 10537353356) (lf 10537353356)) (node (lf 4362592315) (lf 1103490769752735756) (lf 4362592315) (lf 4362592315)) (node (lf 52232909840411) (lf 936833390257324052) (lf 52232909840411) (lf 52232909840411)) (lf 3326247))) (node (node (node (lf 1335435) (lf 837768496066019380) (lf 1335435) (lf 1335435)) (node (lf 12282290339) (lf 9150449851752004452406) (lf 12282290339) (lf 12282290339)) (node (lf 8412670172896167501956) (lf 134703463465030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9076870067985174806694) (lf 7674701303260138422298) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046286980775231620) (lf 1035937874518523976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 8043699256020504772672) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871749) (lf 936849886690279432) (lf 130305886871749) (lf 130305886871749)) (node (lf 7583957040) (lf 909828291610361904) (lf 7583957040) (lf 7583957040))) (node (node (lf 10256632915856606773254) (lf 7822320292945868685340) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 8855464092651374805076) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855446076609772716176) (lf 765688908372852748) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7382745150)) (node (node (lf 14966595743) (lf 9150666019036560490540) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 134703730999316) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393756454942) (lf 101166478606356) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 1116991672963498036) (lf 4630814725) (lf 4630814725)) (node (lf 1450149) (lf 8486484158687564480566) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 1103512764146368586) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081609) (lf 999900283084193824) (lf 16712081609) (lf 16712081609))) (node (node (lf 1433739) (lf 1117009263874179083) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 9150593972437638709312) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 693631310173995020) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 104465953390654) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 8486511165991677591580) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 9150612004428334268512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48384216547396) (lf 7453340366678639755276) (lf 48384216547396) (lf 48384216547396)) (lf 3350935)) (node (node (lf 123705863938193) (lf 8412580087702768582708) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194036617376) (lf 1103496268250480666) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332622835744) (lf 999913472794427412) (lf 53332622835744) (lf 53332622835744)) (lf 3187075))) (node (node (node (lf 1630343) (lf 1116992771199516683) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 8265006138411358617658) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 101164196724744) (lf 14027399365) (lf 14027399365)) (node (lf 130857723052202) (lf 936849888569327652) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436088337) (lf 1080989262411497483) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 8855419050058031251528) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297862) (lf 7453160222693544607756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1108019663920054450) (lf 122058139484248) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539944263818) (lf 9150404810258172526636) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 1103486371437723656) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830104726) (lf 720658405899026452) (lf 135254830104726) (lf 135254830104726)) (lf 3326223)) (node (node (lf 12013854883) (lf 8043735278220454035508) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1103486373316771876) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 882787996242837526) (lf 1876195) (lf 1876195)) (lf 981870486713761803)))) (node (node (node (node (lf 286739) (lf 981879286095626284) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 7822257256844736544822) (lf 15369281669) (lf 15369281669)) (node (lf 117111747322053) (lf 134702523826218) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808136231) (lf 7010528444612839030810) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112709673787525) (lf 1026926274868150283) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 8486511182484352008250) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 828750301493461000) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 882796792335859750) (lf 16175194343) (lf 16175194343))) (node (node (lf 945853788618670227) (lf 9150395794262824747036) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550824099) (lf 9150611993433217990732) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 7305631306099873546252) (lf 114912724066449) (lf 114912724066449)) (lf 991320)) (node (node (lf 2214846487) (lf 8855392013067104190508) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 1103503963892465676) (lf 4228341815) (lf 4228341815)) (node (lf 50033282596890) (lf 882793492458504212) (lf 50033282596890) (lf 50033282596890)) (lf 3309867))) (node (node (node (lf 1597603) (lf 918833289358835764) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 9150485880549023481910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 134706147819630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081639) (lf 8191291202118238208026) (lf 16712081639) (lf 16712081639))) (node (node (lf 253963) (lf 1117002668079775816) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 8412670166292385923136) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 855758701897170952) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 1071957878195994672) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214780949) (lf 8265060165114212745244) (lf 2214780949) (lf 2214780949)) (node (lf 105015777091763) (lf 9150666041026793046100) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 7674638245168773726220) (lf 1745107) (lf 1745107)) (lf 17248952545)) (node (node (lf 12819095703) (lf 8264961099116549947444) (lf 12819095703) (lf 12819095703)) (node (lf 4362584112) (lf 134706147213332) (lf 4362584112) (lf 4362584112)) (node (lf 15101321423) (lf 855780690384781332) (lf 15101321423) (lf 15101321423)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 900819990092513334) (lf 11074117765) (lf 11074117765)) (node (lf 1515697) (lf 8486511180285328752694) (lf 1515697) (lf 1515697)) (node (lf 48933166964745) (lf 630578715964833800) (lf 48933166964745) (lf 48933166964745)) (node (lf 1117024664420122824) (lf 8191210140623480274976) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1695879) (lf 1026940571136852058) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 8855473088855513284672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 765688905285664780) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 909834889216999492) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 9150620974244193681436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 8855473108646722584676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134154714497220) (lf 882782498684698636) (lf 134154714497220) (lf 134154714497220)) (lf 3293449)) (node (node (lf 1008894837821505680) (lf 7527172400960118521908) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1153027619828400288) (lf 1103478676466827296) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490593) (lf 828750302432985110) (lf 141302345490593) (lf 141302345490593)) (lf 810733703893778460))) (node (node (node (lf 900799099506311300) (lf 918836583665713163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550758563) (lf 9150449853951027707962) (lf 12550758563) (lf 12550758563)) (node (lf 936859236700815496) (lf 74772696432648) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941733) (lf 7231979450987862016036) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 11879456909) (lf 11879456909)) (node (lf 16174817457) (lf 8855446071655795523656) (lf 16174817457) (lf 16174817457)) (node (lf 53331750395977) (lf 6125012663782550487052) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007221) (lf 882809986475393086) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 32438948806682) (lf 1103496267042521096) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332287332425) (lf 101165136265236) (lf 53332287332425) (lf 53332287332425)) (lf 3162395)) (node (node (lf 1351717) (lf 8855392017465150701620) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1103496268921569316) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 999881586957287446) (lf 15504007363) (lf 15504007363)) (lf 1035913683047514123)))) (node (node (node (node (lf 1138821) (lf 1035922479140667403) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 9150422830154240180278) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 134702523875376) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007335) (lf 8191120065332397817882) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293049477) (lf 1080969471201902603) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 9150666026733141884986) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 720650713075810312) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 999900283755282474) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704491029) (lf 8043600157037493141532) (lf 5704491029) (lf 5704491029)) (node (lf 3557179412) (lf 8486484175180238897236) (lf 3557179412) (lf 3557179412)) (node (lf 132506252353737) (lf 738667310608580620) (lf 132506252353737) (lf 132506252353737)) (lf 2105589)) (node (node (lf 4228112411) (lf 8486484153190006341676) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 134701180551188) (lf 106115691372719) (lf 106115691372719)) (node (lf 122060489244874) (lf 765702099425329172) (lf 122060489244874) (lf 122060489244874)) (lf 3309873))) (node (node (node (lf 1409359877) (lf 981883680853491723) (lf 1409359877) (lf 1409359877)) (node (lf 1368229) (lf 8043735279319965663286) (lf 1368229) (lf 1368229)) (node (lf 13490512067) (lf 1103496271069052996) (lf 13490512067) (lf 13490512067)) (node (lf 2040039) (lf 7010528447911373914144) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 1080976068271767563) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 8265123235300205346880) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697804) (lf 882780299661443080) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 882802289893998640) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959255) (lf 8412670146501176623132) (lf 5972959255) (lf 5972959255)) (node (lf 135802505339063) (lf 9150593986731289870426) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794259) (lf 882806691430170636) (lf 1794259) (lf 1794259)) (lf 3162371)) (node (node (lf 4362346525) (lf 7379535397975390371892) (lf 4362346525) (lf 4362346525)) (node (lf 106115691389105) (lf 1103489670912180246) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 114361557975060) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673))) (node (node (node (lf 1105927) (lf 981884783653765174) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8855464076158700388406) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 828739306377019400) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906660523) (lf 1071944679627096096) (lf 15906660523) (lf 15906660523))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702701) (lf 8855355999663247949896) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 882782497342128140) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 936857586492899398) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 8264952087519248678956) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526455) (lf 1103458883646619656) (lf 12953526455) (lf 12953526455)) (node (lf 14967005383) (lf 8191264172823892541452) (lf 14967005383) (lf 14967005383)) (lf 3244301)) (node (node (lf 2617548835) (lf 8412616116499787612212) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1103492970118201376) (lf 5033746499) (lf 5033746499)) (node (lf 140752589668512) (lf 738672808166719510) (lf 140752589668512) (lf 140752589668512)) (lf 837755301926486044))) (node (node (node (lf 352267) (lf 1035930177937129530) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 8855337977568157040698) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500821782538) (lf 6124994647185017716744) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175177933) (lf 828755801064947750) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 1117019160754192486) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 9150611991234194735176) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 7010456379322219577356) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 936853182003937342) (lf 8121147447) (lf 8121147447))) (node (node (lf 17594132414484) (lf 7822320301741961707564) (lf 17594132414484) (lf 17594132414484)) (node (lf 102816351084699) (lf 134699569807372) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 82469277843476) (lf 5973385289) (lf 5973385289)) (lf 3326235)) (node (node (lf 10773132750418740527108) (lf 8855419039062914973748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55530505183301) (lf 1103475378334548006) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 6493974574551758274586) (lf 1876069) (lf 1876069)) (lf 1116978477548142603)))) (node (node (node (node (lf 1138823) (lf 1116987273641295883) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8265006136212335362102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 1103496269726875696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 909828290133966874) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 954873081225707592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8412616123096857378880) (lf 3288719399) (lf 3288719399)) (node (lf 42336164282380) (lf 828759097586614280) (lf 42336164282380) (lf 42336164282380)) (node (lf 7584202832) (lf 882798991359115306) (lf 7584202832) (lf 7584202832))) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152768102578) (lf 8486511196778003169364) (lf 134152768102578) (lf 134152768102578)) (node (lf 8265082710607389065360) (lf 6494019602851450667020) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7449862207)) (node (node (lf 6375858207) (lf 8855446056262632734764) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 16443179028) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999919527894007962) (lf 90165859352596) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 1080962874132037643) (lf 2483134469) (lf 2483134469)) (node (lf 1515687) (lf 8855392018564662329398) (lf 1515687) (lf 1515687)) (node (lf 15503843527) (lf 1103496271203270726) (lf 15503843527) (lf 15503843527)) (node (lf 1974501) (lf 882806692772347936) (lf 1974501) (lf 1974501))) (node (node (lf 1302673) (lf 1008922873824018516) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 9150566950839874437184) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 936823495189987336) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 882809992917844030) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972860937) (lf 8265123215508996046876) (lf 5972860937) (lf 5972860937)) (node (lf 100617327796375) (lf 9150621008329054142554) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 101164465717260) (lf 14698569875) (lf 14698569875)) (lf 3260675)) (node (node (lf 106113677910173) (lf 7379562419573154644020) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 1103472078994309146) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 107758045659156) (lf 53332689952801) (lf 53332689952801)) (lf 3285391))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 9150666024534118629430) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 693629111150739464) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040681643) (lf 7010555471708161441828) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 8486457146985404858440) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040714443) (lf 76971719688204) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 111063023157322) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 7822239236948668891180) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 1103472077786349576) (lf 16711622837) (lf 16711622837)) (node (lf 16577716375) (lf 8781587004781436207116) (lf 16577716375) (lf 16577716375)) (lf 3211535)) (node (node (lf 11476967587) (lf 7822338320538517733428) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1103473179177041956) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 855785094336987158) (lf 6913040483) (lf 6913040483)) (lf 918820090991050763))) (node (node (node (lf 1400971) (lf 1116994970222805003) (lf 1400971) (lf 1400971)) (node (lf 26391299309580) (lf 8412670162993851039802) (lf 26391299309580) (lf 26391299309580)) (node (lf 13893214411) (lf 7674521149379438624776) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 891813892429758502) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 8043555121041219354652) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 8855392030659290234956) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 7674539165976971395084) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040055) (lf 891820484265033796) (lf 2040055) (lf 2040055))) (node (node (lf 88521223397517) (lf 8855337969871575646252) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 1103475376589717516) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120967257) (lf 792718200033984532) (lf 8120967257) (lf 8120967257)) (lf 3211559)) (node (node (lf 15369281699) (lf 9150593965840568942644) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 1103489671985922086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531914428452) (lf 7453205266386399789082) (lf 55531914428452) (lf 55531914428452)) (lf 819749699509993516))))) (node (node (node (node (node (lf 155659) (lf 954857684640038923) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 9150620987438333214772) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289283) (lf 1103503965637296166) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 6272640667264605274138) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 981890277923356683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8855419042361449857082) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698537163) (lf 828747002958528520) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 1071957877524906022) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 9150593979034708475980) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 6272613637970259607564) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121139288) (lf 936859779073704010) (lf 8121139288) (lf 8121139288))) (node (node (lf 10738704524) (lf 8265096202707324796972) (lf 10738704524) (lf 10738704524)) (node (lf 4362592311) (lf 1103492968776024076) (lf 4362592311) (lf 4362592311)) (node (lf 51683154083914) (lf 738678302235164692) (lf 51683154083914) (lf 51683154083914)) (lf 3162411))) (node (node (node (lf 1597579) (lf 864790088797028363) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 7822320307239519846454) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 134703731900490) (lf 1630279) (lf 1630279)) (node (lf 16711999717) (lf 7674728324857902694426) (lf 16711999717) (lf 16711999717))) (node (node (lf 139275) (lf 1035937872303685643) (lf 139275) (lf 139275)) (node (lf 4228243495) (lf 8855355995265201438784) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 101164197281800) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 936849889374634032) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282159251) (lf 8265042150715703230492) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 8191120057635816423436) (lf 1728595) (lf 1728595)) (lf 17249018097)) (node (node (lf 10671579287) (lf 7379517383576880857140) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 134704133701652) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321435) (lf 855777391849848852) (lf 15101321435) (lf 15101321435)) (lf 3162443))) (node (node (node (lf 9463472261) (lf 837769590141796363) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 8855419040162426601526) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 134704133767248) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040049) (lf 7453340377673756033056) (lf 2040049) (lf 2040049))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8486529200181396406336) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 720652908340871180) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 999903583229689918) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 8855446047466539712540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 8855473106447699329120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48384216547348) (lf 7674701295563557027852) (lf 48384216547348) (lf 48384216547348)) (lf 3178761)) (node (node (lf 123708011454621) (lf 8486367063997741006900) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119024) (lf 1103503964831989786) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332220182560) (lf 122052099637268) (lf 53332220182560) (lf 53332220182560)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1116992772475125814) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 8412580091001303466042) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455598217) (lf 882780298318872584) (lf 114912455598217) (lf 114912455598217)) (node (lf 129757540335786) (lf 101166076330020) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5436219409) (lf 1117018060974129252) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607917) (lf 9150566955237920948296) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 675616915825278988) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 130854232637528) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539877081226) (lf 9150422824656682041388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 1103489669972656136) (lf 34088820293674) (lf 34088820293674)) (node (lf 135254024700054) (lf 738672804676943892) (lf 135254024700054) (lf 135254024700054)) (lf 3195157)) (node (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1103489671851704356) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7674737329858134196246) (lf 15369789635) (lf 15369789635)) (lf 981870490002604060)))) (node (node (node (node (lf 548899) (lf 1008900880973791243) (lf 548899) (lf 548899)) (node (lf 99517413499013) (lf 8264979114614571089974) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 1103489672254357546) (lf 112713432342661) (lf 112713432342661)) (node (lf 531485236082262086) (lf 7453250302382673575962) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 95118293082253) (lf 1035933476472012864) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 9150593969139103825978) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 7231844327605877866504) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 891813892698193962) (lf 16175194319) (lf 16175194319))) (node (node (lf 3556941843) (lf 6863008536317934354460) (lf 3556941843) (lf 3556941843)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 8781370831999322030092) (lf 132506252353741) (lf 132506252353741)) (lf 17249018103)) (node (node (lf 4228128799) (lf 9150539918246993887276) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 1103512759985618956) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066907) (lf 891800691847462932) (lf 122610245066907) (lf 122610245066907)) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 954862086109429812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 7822338321638029361206) (lf 11879637157) (lf 11879637157)) (node (lf 12027736542807803314182) (lf 1103496270666399806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175128777) (lf 8781650062872800903194) (lf 16175128777) (lf 16175128777))) (node (node (lf 385035) (lf 1008918473160097803) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8486457142587358347328) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 8191210127429340741640) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 7231979457584931782704) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675913) (lf 8855355975473992138780) (lf 1543675913) (lf 1543675913)) (node (lf 101717107957911) (lf 8412724223781565628506) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698586323) (lf 792710506137124876) (lf 14698586323) (lf 14698586323)) (lf 17248952513)) (node (node (lf 14966579351) (lf 8412535051706494795828) (lf 14966579351) (lf 14966579351)) (node (lf 4362584096) (lf 1103469879702585366) (lf 4362584096) (lf 4362584096)) (node (lf 15101321375) (lf 104465953177620) (lf 15101321375) (lf 15101321375)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 918834388870463542) (lf 13221601413) (lf 13221601413)) (node (lf 1450121) (lf 8855446061760190873654) (lf 1450121) (lf 1450121)) (node (lf 48933703852101) (lf 5682227753418909384712) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040960227) (lf 936836689329520672) (lf 16040960227) (lf 16040960227))) (node (node (lf 1433759) (lf 1035947767908483083) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 9150620994035402981440) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 792710503452540940) (lf 7449862223) (lf 7449862223)) (node (lf 64877763379250) (lf 936856486981271620) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 87421711769747) (lf 9150666010240467468316) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719541) (lf 9150621013826612281444) (lf 106115288719541) (lf 106115288719541)) (node (lf 16376307922) (lf 7453376395475658784780) (lf 16376307922) (lf 16376307922)) (lf 3326217)) (node (node (lf 1008911880453079196) (lf 7822320306140008218676) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1597507) (lf 134702523744288) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 7674566193072293806102) (lf 141302345375905) (lf 141302345375905)) (lf 810733704162213916))) (node (node (node (lf 1138699) (lf 954865381221548043) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 7822320309438543102010) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 999873890375335944) (lf 1663051) (lf 1663051)) (node (lf 1941709) (lf 855774095059959844) (lf 1941709) (lf 1941709))) (node (node (lf 14026940557) (lf 1117019159478976519) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 9150593976835685220424) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843418185) (lf 6272586616372495335436) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 7674737351848366751806) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 8855301941074556616748) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911276715) (lf 134699301928968) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 855766396733407252) (lf 66526963769429) (lf 66526963769429)) (lf 3195163)) (node (node (lf 55528894275619) (lf 9150539922645040398388) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 134701180977188) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 1071939182068957206) (lf 15504007331) (lf 15504007331)) (lf 1035913685531148316)))) (node (node (node (node (lf 1204357) (lf 1080958476085461003) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 7379562420672666271798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1103489672657010736) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 7674638252865355120666) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693858444) (lf 7527172407557188288576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 43985633099844) (lf 828753600028393480) (lf 43985633099844) (lf 43985633099844)) (node (lf 1080995317645164718) (lf 7453340383171314171946) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3556941829) (lf 9150404801462079504412) (lf 3556941829) (lf 3556941829)) (node (lf 29140413874196) (lf 8855419056655101018196) (lf 29140413874196) (lf 29140413874196)) (node (lf 123709085524113) (lf 828753600296828940) (lf 123709085524113) (lf 123709085524113)) (lf 2105581)) (node (node (lf 6375596059) (lf 8855419034664868462636) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372703) (lf 134701314785300) (lf 106115691372703) (lf 106115691372703)) (node (lf 122060489244826) (lf 792723697592205332) (lf 122060489244826) (lf 122060489244826)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 981883684142137396) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 8265096208204882935862) (lf 12416589991) (lf 12416589991)) (node (lf 13893181639) (lf 134703328460868) (lf 13893181639) (lf 13893181639)) (node (lf 1892553) (lf 8191120068630932701216) (lf 1892553) (lf 1892553))) (node (node (lf 81605370723245044590002182) (lf 1117004865827602443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 8412697187890150195264) (lf 12819226795) (lf 12819226795)) (node (lf 1062962225558880396) (lf 7674737322161552801800) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177937) (lf 936845485422542896) (lf 16175177937) (lf 16175177937))) (node (node (lf 5972877321) (lf 8486457122796149047324) (lf 5972877321) (lf 5972877321)) (node (lf 101717107859607) (lf 8486529214475047567450) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 891813890684928012) (lf 1728707) (lf 1728707)) (lf 3187075)) (node (node (lf 6509830173) (lf 8043618184630142189620) (lf 6509830173) (lf 6509830173)) (node (lf 106115691389089) (lf 134700241453078) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 12348751892) (lf 1843297) (lf 1843297)) (lf 3211609))) (node (node (node (lf 73735) (lf 1008906381149601846) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 9150611981338590085174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 396360752573235268) (lf 7453115184498247565320) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 15906463915) (lf 828753601907441700) (lf 15906463915) (lf 15906463915))) (node (node (lf 1187857) (lf 1026943867054456843) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 9150503904843137646664) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 891789696731086860) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 108863999901766) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 9150395803058917769260) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184567) (lf 134699301371912) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 8781559983183671934988) (lf 14967005335) (lf 14967005335)) (lf 3293453)) (node (node (lf 2885984291) (lf 8486403092794760036404) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 1103496268653133856) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564843680) (lf 828753600967917590) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 864776894657298443))) (node (node (node (lf 614411) (lf 1035930175722176523) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 9150485882748046737466) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256454401242972170) (lf 828744803935240200) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16175177901) (lf 828759099599880230) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 1117024658043895920) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 9150620998433449492552) (lf 3959857203) (lf 3959857203)) (node (lf 53331750363153) (lf 7231817308207136849932) (lf 53331750363153) (lf 53331750363153)) (node (lf 974951) (lf 8191291221909447508030) (lf 974951) (lf 974951))) (node (node (lf 17594132414476) (lf 8265042159511796252716) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454634) (lf 1103466580496564236) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901717) (lf 1071939182068416532) (lf 8120901717) (lf 8120901717)) (lf 3178789)) (node (node (lf 10773348923200854310916) (lf 9150566944242804670516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042054213) (lf 1103478676869480486) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 828750302701420570) (lf 55531981545509) (lf 55531981545509)) (lf 1116978478823964700)))) (node (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 8412580088802280210486) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412634141899923931268) (lf 134701986283568) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 936849887898239002) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 954873077803057163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 8855337980866691924032) (lf 4228259887) (lf 4228259887)) (node (lf 43985633050636) (lf 855785093397463048) (lf 43985633050636) (lf 43985633050636)) (node (lf 7584202800) (lf 855785096081817648) (lf 7584202800) (lf 7584202800))) (node (node (lf 46732801122309) (lf 8043645193033766928412) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152566751396) (lf 8855446078252865290324) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855378520966094717072) (lf 828755799320117260) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 7919747166)) (node (node (lf 10805829787) (lf 9150593961442522431532) (lf 10805829787) (lf 10805829787)) (node (lf 864796144299327662) (lf 134702925594644) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1826911) (lf 765703198936973332) (lf 1826911) (lf 1826911)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 1116991671687872519) (lf 4630618117) (lf 4630618117)) (node (lf 1368201) (lf 9150539923744552026166) (lf 1368201) (lf 1368201)) (node (lf 8486430125394151096454) (lf 134703462678598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 891813892027105312) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433745) (lf 1035944469373550603) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8412724209487914467392) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 1071931485487562760) (lf 5436465223) (lf 5436465223)) (node (lf 141303419117745) (lf 891817192172601406) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972959241) (lf 8486484144393913319452) (lf 5972959241) (lf 5972959241)) (node (lf 105015642742935) (lf 9150666044325327929434) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 999900281742016524) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 123705863954589) (lf 7822284277342989189172) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 1103473178505953306) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 108857557303316) (lf 53332287299617) (lf 53332287299617)) (lf 3309935))) (node (node (node (lf 1122439) (lf 1080963975187660854) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 7379562422871689527354) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 720650709317615624) (lf 14027399367) (lf 14027399367)) (node (lf 15235375275) (lf 855785095276511268) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473609) (lf 1117015860944044043) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 8855392028460266979400) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 999876089398591500) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 999910180299456586) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868947) (lf 8043600165833586163756) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 1103473177297993736) (lf 16711688377) (lf 16711688377)) (node (lf 16577519767) (lf 1071933684510818316) (lf 16577519767) (lf 16577519767)) (lf 3244303)) (node (node (lf 12013838499) (lf 8265060178308352278580) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 1103475378200330276) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 101165136805910) (lf 6778806339) (lf 6778806339)) (lf 954848891969896476))) (node (node (node (lf 1663115) (lf 1116994971498381370) (lf 1663115) (lf 1663115)) (node (lf 24741830492172) (lf 8486457139288823463994) (lf 24741830492172) (lf 24741830492172)) (node (lf 120410282221763) (lf 675614716802023432) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 9150359765465805717532) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 9150539935839179931724) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 693631314334793740) (lf 114912858317001) (lf 114912858317001)) (node (lf 16712130743) (lf 909834882774548548) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971467575436) (lf 9150485875051465343020) (lf 87971467575436) (lf 87971467575436)) (node (lf 855786745484361882) (lf 1103478675124649996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901705) (lf 101165404733460) (lf 8120901705) (lf 8120901705)) (lf 3227943)) (node (node (lf 125905692565667) (lf 8486529193584326639668) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 1103490771497566246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778552356) (lf 7674566195271317061658) (lf 6778552356) (lf 6778552356)) (lf 837764092583575563))))))
set_option maxRecDepth 524288 in
private def p29520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c47cd491980e224627bec05b1ef93e3e02d8f8e8c270194309473780ba1cda2b1c5630ac93f660708fe29f9713047e54fcd853e3f327e8c0771fd13e7e1538fde8f8f12fc7ec47c580e23f723e0c2a31f3d019e02b8066828f01cc0a3421b80b6086a044c0710111096603a8258829301cc0a4414d80e60532217c05d085d10b602e842c810b01c4042447380ee11ca215c05d085510ce02e843288630174218422180b6088210fc05b043d049602c812488e301dc238447580ee11d223bc07708ed021e03880868f7f13c424b425b80ea096a23cc07708f1052e039814a8f771f147e847358f8a1cd23d3c7c50f4d1e5e3cb87c08f731e5c3dd47b58f2e1ed23cdc7970f351e663dc87be8e731f1c39c47798f8e1e623a1c7c70ef100463a180108e7b1cf400847398e72004239ac73500213dee02d8f7a9edf1bf47b74f4f80fa3d3a79fc0f71e7d122e03f848a814b01e405240a180f2028218fc6ed063d08b6031822c84df01f41374f2380fa3c8a2a7c6eb0a9d10fe032843e82570184095406d80be01b204fc079013d027603c809c814701e405146078dd2181a2a9c6eb0aa515463758550863b1bb418e43218dda0c8218dc6ed06351c4e37387129e3301ec78c416380f6058a0b0c07b02c13c3e0318f0ea01719e438d50098be200ba803c3c10e3619e41ad8216a007073480181caa00b01840d0812a9f2f19f414847899f2e1e22801c7311e4140062da8fff8a6a166a7fec67105253fee07b851e8f5b1e5c3d64ff98a1612c23b6c7c50ed91e0e03880db04f200f4042473f80221cfc3c14ff78056108a7fac07b03563fc27bac1a101a91e1e3c3825a88cf012c23340b7816e1a6c7ba421d80b608727cec05f1f391d863b080b69fe706842b24ff181f23e9e26a80d492333e9c044490f921e0e1c48c4fef85b603527f6c69b09f53fae3ce87469fd30f5423c4fe789c615aa7c7cf8f016d3dee1518f7a9fcb03e43e14fe18f3e1ea63e387a88f8701f415680d48eb7015c05b875b0f8a1d1c03380031ef90ba617480d48f4303d40e6475f816e1d6c3af87c50f861d1c3d08fe108553f8e22884f89fbf06540398fde9fc300140334fdf82020c9c39d4fdd806602227edc74b0f153f5e25e805707aa3f5a7ecc0571faf112c2164fd58f5e13ea3b2c765016d3f4e05b875b0f8a1d1c0334f398b7a3ce27e8c75b016d3dd67ba82d09efb3df410e4fc79f8e1e0a7e7c74b0f253f361d582d09f9716f427e4f8f9f1e087a7c8c38d10d11dc67c887709f0b004405b8f850e711e363dc878c8f4b1e5c3d24fa79f4e02da3aec75d016d3e1e1b280b71f0e051a79cc0b709fa3ce43ad425780ea095a7e4c38507593f1e3dc87568e7f1ee439f4fc58a5215dc2a34fc388be147a3b1c763016d3f0617b83149f7f071c1e54fbd85fa3eee1c683689f730bdc1b44fb78a521b3a7dac4e30b691dee074877a9f6701840d6833302553ec617b83129f5f09643c3c0b71f0a1e223bfc7c50f0d1da63e1877e8e971f0c3a5473b80b202dc3af873b0ed204923a9c7c70ea53dde7bb82ce9f3f01d402d81d91f3e09643be8fad8f8e1e227c7cf8f0efd3eae0e383cc9f53016c7cf4fa78eb61f143a847bd81b609e4167477b80f2011c04e4745808e06123a0c7a5016e1d143b247378ef61e0c39b87410e8e1e8c3de4fa58ebe02da3dec7bd00cd3e8e3e187a09f431e0c3dc87a29f3f076410e4f9d88d601b27cdc085059a3e663a98f978f8e1e427cac07f1f27134406a4f918f861da27c7c7c30ebd1e563a087948f7b001421647738f7a1dca7c0cf810ef53e363e2877a8edf1f1c3b7479d8f8a1e727c5c0b70ebe1cec3d0842a9f1302dc7c3c76f1f0b1f1c3ae4f8387720e8a0b2c07b02c93e063e287468ecf1f1c3b34f7f8e821e0a7bec783016e1d043b1416780f6059a7bdc1d90435059e08181669ef30b347bbc0b71eeb1e3c3e2875a9ee71bdc3904f7189ce12c21d0c07b02cd0e7e1d080cf073d1536375840d0a993dbe37587129edb1b342c44f6b812212e27b4c6f30e0d3d9e378872285ff1bb417f4f6585820eb217fc2ff06393d8e37f86e70e560d5c3894f618dee1c8a7afc1e1005d3d563738f549ebb14a42c44f5b8df21c8a7acc1bb075d3d5e3758f558a5a153a7a9c1b9075d0bbe0e385d885bb0bbc16e80d48d4f1a9c38d4f51812207140c14f4f856e09ba292c66f090612c228dc51b018214927a6c6f9070e0ca20efc1df03ba0df27a5c55b0aaa043279ac3e11e691dae05e80c10b69186e3de876a8c2710fc309861b0dc93d2606380cd005d07860ef81e10dc9158e380856300ca136421f4f4781e206840e54f4589c603527a1c6d90dbe15927a0c5a10b89074e07881a10399073e0e980bd039d3cfe2e58f3d89aa148a79dc0f505e13ce63e287ae9e6f0acc34b4f3580fe136424545698ad21b6c2b14f338b9e1c6a798c5c90e353cbe0e581cd1e5b1cc438d4f2780fe0f6c793445989a6019422c83d9087d3cae0d285cb1e5313542da446780be03cc233806c9e4f1284268848a9e4b1bd4385c57d0e153c8e0f1826e9e4319f438d4f1f812e07140c34f1d82160602282c5050a2e035278dc6f10e113c6608581629e2f1bd43854f158a6214cc0174f13858e1a92788c2fd07060d9a787c1e3056a08b2786c2c704f53c2e27784f5160d) (ReplayFast.packedGroup 6 0x43f637e86e70dca159c1f2864b0c25095e1398256a1f700cc2488086a1f3068c8714147832604040a350f380fa0adc06a50f18cde198a871c2b10749432608483a0a13f0144017509b8bda1c0c3724ff185ca19f404982928f130a6c166878904ad096614d81d704e6096274ecf99059d356634d82d091e713646ac48ed86e63d3a471c38104aa0dda46cc38f119f0c1c1bb48bf8136061a448c891079922ce2718f3691233fc42ec48158bba17ea3f6c20306351536395871a884b3c6c47984250e52205446c44258a9a1fb4039807700e205dc0d98425102a23642ec84e70a12426a40ac07300ee205485688bf21d2233a40ac54d0fda01cc038811502f115362128815119e01cc03b8071210a22fc84f854d0aa2438c4594877856e0e9240acf1b11e61b9c40a90c911d9205678d88f30dce01cc03a88e30e361cac40a8891030a056486d887691c701dc038866d0cde238c459849d07f243a445f48159e3623cc39488d921e2205404d8e9ca1e33c6c479872b21b22242876c6e721931c9c783c66b0e353a7603b8071211622ca739c0ef0a4135661f0843e9a9b19ec38d4d158dce229e394871a90771c9c38d44af8dfa1c4a254c56d0a9512960388075093307c413f44259eae43b446c8499094a12a4864867d0837106c00d8424895312944538f57117e43b446c856d1e3623cc3738071095243d438d872711da13d46ac84a10a3512a625288a71eae22fc87688d90ada3c6c47986e700ee43ec38d88b30e4e13b428d8f06894b229c7ab88bf1e3623cc25283f721e112964538f57117e43b446c84990ada3c6c47986e700ee01c403a8eff1a9a3a74144871b0e4e23b427a8f010946146a24cc8a71eae22fc87688d90ada3c6c47986e700ee01c440a90f311c60fdc2528eff1a9a126438d872b0e4e224447682c709ea1a9224cc07700e212a445984ed0931129687988a71eae22fc87688d90ada01dc038883b21f2014421284a5095e354a41dd0f311c6229c7ab88bf21da236440a856d1e3623cc68a81f110760d741904d1580ee01c468a8e73009e129c21250f9914e3d5c45f90ed11b215b478d88f30dce01c402890f921f6129c2508d590e3613d439388eca1f73c6c47986e700ee01c46a9871b095a1c9c78384f511d943e64538f57117e43b446c856d00ee01c4459841d09da0f6c6a98f0721ef03bc05050f5809e129c1ed841ca1e73c6c32088f2a1e3190447150ef85ea0c4a876cf1b11e61ca4373871b114e3d5c45f807700e219bc45983f3093943ae2d085c2a1d314bc2a750e7890641a2872c3f90939438e1f6849ca1c31b2c2fc50df86020df286ec52f0aa1436e1c2836aa1b301c403a9098a1af084418f50d586020c7a869c1590309434633f871ea19f104c2a850cd8e0a15aa865c705068d432633c86731166423c47650c78ade1c1a862c20b0641430e39885d0a1831cb438d50bf8e5a14542ec50bd85ea0e1c19550bb8826181a85cc26506f942de2f28660a16b071c1e450b387020de2858c4830b2942be1798314a15b16842c5509f80e601dc293852f213d42ae0398077210942a639782ed0799429e15b83a2a0171ba480550a58e5e1c6a851c6c30bf1179e2f485e7005d42860ac82e98a6a165a16cc2d905d1427e2c688cea13b07140df80d4a137126c4595099858e09f284bc11d02f11946328871aa12b099433150938dd61c6a848c26506ed0db617b836ca11f01dc038908aa11b0b7c1e3508b89e2126a844c07300e2421e0dc8176a10b14a42c6508380b61e8c7d18f7f1f4a002410e508180f203ac06a507f809e027a83ec7530f3d34b607080d901be34b283dc42d1fd73fac0334fa7834a03dc7d350798bd619826a7cd570c1a353a83bc047013d41d60819004a0e716c4838c5350b2941be0d3810302c141b633e84b6a0d7163c78c50698a6a169c2ca506781ba00fc24a8088a06f19b481b416582c205940858594a0cb1d1c033506383460742830c09b0305402601b80668c4317cc804461f8c3e18843724f878f4a10aa152c075054a3e1a3c3c075054a0d943c3505f9f5a096a1e1c3c30e354176269843ea0b7116c21f505989821eea82bc061035a035282ac1af0255414e3378666a04b0a8c0ec807500b63e943b187690f1a40927bac2df0ef51afe0308f748d731afc35c871aa0a317742fe504f81a61472826c365032a051a825c3a320930e94823c30706f90e4e1c980d49fe30ac40d88ff09e8b06c47a250458d2e410e2f58666a08314b42a6503f87a210aa81ec68f01a940ee7f48420a073138c8144f45857e3d1281bc5e50ccd40d63358666a0671254043503189a61472817c6bb0d6e1c6a816c2f706cd0a36146871aa0570bf41b44fd58f763f52814c2bf0d2d409e0ec8f8d0efe409610d825b06460d8c1ce50238e96019a810c4e1203f0f6421f501d8dda1b9c1b04fdf86663f7a80dc3d1085940663388290a02f0afc1d1501587b2116c21050138cde1c6a808c029020a0c7410b500f87020eba806c3d908413f6e7ed80669fd30f7c1ee86e49fc70afc1d24fdf9f6604141be839e9f37036c01e82791f353d1e27784968f030fcc2a2461b81b60a7401e81d504f2086c3be8f8d0ea61e3c04282cd02d20ea47a341258f02186c092434b8e0a0d121a1c3430dba0d2a7d0cfa108593f7608081249f37)) (q (ReplayFast.packedGroup 6 0x161a6bfc67d01360a4a6a1c0171fed23ee1c383ae918f013c05248b980fe01f4821484f8d023b22424c3c70ff70b0434f47d18fa20efa3eac07900fa19ec10882948fa301e403e82df04060a3a206c20306410efe1df87d510fe450442443bf877e103439884af081a20943fd87d1077e207c3fb884f1a0e01fc03c807d206e19bc25a86670a1217ac326484f80fe01e403e807b1172020c81b884f11f62352427c8eb117203140618079004e00546b188c708460e9c1fc838d1a8510363e887d5077e213c2068d6311aa207c03c807b1afe06143fb4d7f917201e403d808311f7050c679440d818e02e403f80790cde12dc20684b491c307c413d484f8fa21f543fd82fd118e213c470807f00fa19bc33385db0bd61b3c37d88f491c301fc03d85270a52166c46a484f8fa21f541df80c70172213c47086490a4123861df87d10faa213c4708d7f0c9223ea6bfc8b9118e01fc013801500fa13c481b88eb08460fe4767484f9172231c47080c70172009c00a884f115935ee3958f6e9adf13bc34e4d6b8bba1b3a671c07f00f6166245dc4f50d39219e356852290b713c42e048558d6e148a427c51d083a13b41f98ece8ff71f4443387d58e560efc25747d1877e449403f87d50ff644bc8a087d110b622ec427906910a9213e03c807b02862144427808319c605e4096817691771cc43758d6310aa050c45d4cf183e20c5a45dc07900f633cc0419013109d214603f807d206e01e401380150cde33c2408c3f90bf119ce339871a8ff71fec792912f0fa11fee1df87fd102221446b18855028605a42db80c3017201ec3fd48118b6e204478b8d6b1f7622ea6b5c07f00f614d4899859c9023358c2db9125018e0314061807f00fa14b42da85651e861c04406c6670cd219ac34b48098cfe1c823fec56f0e191f563fe87d51012203440887ca9043362c6bf816d19a1204637a8809218e3ef40a1913e901b1bd441290c710211f563ea87fc8ff707340db8df68fab01e403d87d5030a1f2a3eacd631f7620321dfc35f1af60efc3ea88210ffa0d6c3fd82fd1eae202468ec1190629341e33a8d6e99e312dc25a850908411036375840d0e361cbc291482185be01e403e828f03da0d6c38486f51f6220823eac35f0faa35ea439c07900fa0b9c8a2483785ea20da419c2f506290efe1af8d7b077e1f563ea8848904b01e403d8d6a8fab0d6c41282f510661f5441bc113062920ce89881c71e4a21ca1dfd12f06b609c4892807f002a01f40128d07077e0edc6c48833106e33c47019037042d20de03c814306ca20dc66982751b5920ce1db83bf002a09c403c807d004a20cc4108113173233346d1808304f2213c8038d94906701e403e807b1c02050c68e8837199a09e441948378fc6358c0898836906720cc6d38d95064e08c46cf4e0199de372c7058e0d064e09e470382311c0136263e8807f00fa0e3481b87cf04e201e400a807d004a085c3f581f11a26396a683c35b00fe01f468387cf206e1fac6bec1f11f61341e892807900f6341c72e8d7d1b12338c0968ce89cbb0d6c0a19137106e050c00a827100fe01e403e8025206e044c10b88cd03e237d66c3816d1991362613a827702e237d41208df09afb01e403d8cc504ea09dc6be82411af1347603c807d1a3a05bc6d14d2b84ee09cc6954cf180f201ec13b827319e1344e68982751cb935be03f80790a1e12d2683c07d2286341c0b6816f1b11341e8a1807900fa33340b58d069ad7071c0c14d6380fe01ec8a748339ad6358c1db8d6e8fc71f8c08a811310651f8e3e781190fc5358e6b18cc302da35926b5cd6b06ca358a6bdc87f1af644bc3fb8143226e23526bdc07900f635ec3fb835b108a454c8a6881f229601fc03e8e0303e240dc4754e0380f201f403d8ceb1c0209d4701515386b621148a8c1ed1f61453e297859aa29b01e403e807b051e452e1df81829af7452c8a6807900fa01ec1ad8845022633146bc82771af5453603c807d00f609041ad8845022633146be82751af5452e40f807900fa452c40f807900fa09047fe514b85be0a3a8a4c59f1eb5451e273869ca28b19dc149514380f201f403d8cef1be605c46bd51418dea1c2289fc07f101a41a44084fbb85fa050c7dd513d818e0314896513b85fa050c1b451398b42162289bc07f00f63ffa45dc8bb0ade232a89ac6ed0e3544ce2cf838d1ecd44c603c807b030544be03c807b030944b68228664a2570b04351512989ce1a92893c6fd0e561c4a892c023018604aa891c04f014144860f381e90dc9447e03a829b0ec51cd602d81d50e69416e1ec905aa23b13241ea860d0865446e03b84c70f754466153819d1f49445e0ea81f4a22b03d4889c1a301a9444607a910f834a0352886cdb508a236c2141c2ad0506442e0ee826ea213012403651038d022be2880c06122013f7e248848f19a915562aa83611fbe092418f50fd858e0eb2350c2c70d413f7e180839e8aab068c0e886fd0e520e7c38991030aaa1b8c37083711fbe192c31a856711e63f8c3344555a2061bf41cf81a303a21ca40e586e70e360df40ac8155200a0e9406982bf0aaa159c36f853721f9441e66e9105826e330a87ec6690cde122a2aac1d10e52401488285d10aaa43f2882c1d10dfa172c22f85650a6e18d421f5103834621da880c0650ad143fe07b80eb19b5) (ReplayFast.packedGroup 6 0x13c04e48bd889e125401f80dd097e0f448aa879f1f461de43d983fd0ae213e2433c3d1097e419c3aa8fa3085512ae025846900d90f063798708869b0bd436740558c1a453a009c0cd0176018c030844100aa37a48cc834d0782113401a8447089637646f28deb002609346738ddb01b212ac28e8867091a37bc30682491baa02247e39152895701841a68de907821134220844b1bd6111c6f284ab176e45647988dec8783018402f844118fe11242228c7d18f212ac1e0910100c2017c5ac8f3090af05f404f40138026463a301c5290a890d361a6812f00a90d3602a813106990f067ab9167117a15b42b988dc869b017c5b791991bd2015422080c9017604b464a834d196a110c65e83c1232a07421e0c3c11a1a154c8c9434d80be01540968c9516de018c64c91990882032405d8c85197a180c0e883c1076e32b4193871b0882018c030917322fa153c42b86db0dc60d32301c44100be01540968c950c06017c5b791910e35321602f8b6f232a12ac06680c9017632128ccc05500be46640978131194d46666f4806100be31dc2268dde990b3214291518f8956033405d84ad0a3a430428f4de980aa463c097806500c204f46f45197858e0eca8cac5cb2201464e0e3835b0f99463e032805f00aa463c65c51918b9a44028c7c05f00ca01840988c7a917b22f42bc88c299231b7c2a84c8f991e324c2218c90a31b110c63e408984f202222aac3b70aa9462e3b291898f7216928c3c1d504354616340860ea3071b642b5516d8d020e1c7b951618dc61b742b5515ba2b6328c2298ecaa2b711342228ca080ab01548acc59f22013ea622a8ed49db307647be4d7583e20c62301d17d0c0635d48b94dfb85463ea26dfc6811db112ae06680bb095645f428f4dbd8cee1c6a6bacdfb22de1932009c02100261bac374842098df05648ab4c698e0a456a633c6c7062917268b38f1b11b9015602a805f00ca31a40308d73026e36fa02ac055088e11042e48c671aea4582633c44d0896370a2e4c44100aa111c226844b1b8e3d5c6e18d750b9245646de405580be31bc02a916718da11242228c6b2306319a02ac05500be31bc02f916d089211146358c67230615fc46e518380be2d5c2208f570b9245628b6c05f18d945668b9871a80ab16dc02a511d8dbe1b642b346a78d561a9a867c7a90ef937ee380916c990b42940e8405580aa459c64285c09aeb008400986eb0dd210845d04d0d90aa1c6a660ccc7031a330a65fc4471d9d32066408dfb02de3432640c17102d633e202acc8108aa01540328061197e04bc6f44cbf80aa320422a80651b7d32be0998d74993714b48674c8b8de21c7a644c4830cc132068b38c81190b15e42b68f571185320602a805f00ca32e2628c5910b691d0633e809b097113ae3a0843280ab13d402a844922ce1c3447b419383aa456202ac4f709da13ac224844b18a21cbc35584f50e2e01540c98c8100c6017c64c4c818a6a160c02f8c810b2232fc2388cba9903032c064806500c2017c660856b0c1a1c1438083a5195e2172238c3d5223a3f84238419389ea13dc27584490896314438b872f0d56015417480c90196018c030805f18fe326463a8c890e0a3e7c1d28cac80ab0334064806300c2017c02a85b51936320466082a90c1a32146458073032646063b287970d15321606680c90b6a017c0318c9b198218340328061190a32bc8c0856b0e0a1c0442e518180ca018c03086db0dbe1b8c312834d10b9321600f80c90742032c032806106e60e94382856b0dbe198a628cc5100be110c2258449196931761ea847098a30084009844118a218f42104c51888245f4849481b903621040f888e6989f313c62f8c4d02da3172627cc4f18a205bc6424c4f82e205ac627517f83e217fa8bec021002619d4301841e90bf45dc651485790be215a83dc00f000641ea8bdc2e7079945e6634844318cd320e3068c8290bf13d442f51778896114476551758e8e1e74215507da0fa021a8b9c0210026180c21051718232152a8b7c6fd22d94596032805f197e183465c4d699f9e0b3a63ac0cd0192019403091650b69318e031806100be318c63a813d1ad1318e031805f026e04c4631516d80ca01842968566a2cf459c880516b8dee45a6340871ea2cf0334064806500c216d437e91658a6a159a8b1cca7026a31da6e6cdcd026604e46b64dcd9b1604bc6e64125824a088242ac0cd017621528b0c0bb019a40bc2914caf80c2017c6408327195d457e1c3888ea2bb0e1c7ad515b860e0d32433c0cd0176219a8acc29d1ef91cde39b821ca2af0c1c1bc515587a21114215515383aa453e154821ca29b10b405a821ca04713e481187b2a297011c074806ca28b006c0108027005a450e78a8550a27f138421f51338bd619a2870c4a7218f0f6c245458f8b1e0e82821c58502993f760c98fdca00f03ac0be809c87d314dc1f486e49fef11ec8394fbb8ba244042824f6f813619f425a4f25836a0eba49ac3550791241e04781828fbf1f7c089811912691f7e483811513d11f3679287cd02321f7a792c115022620ba78bc52d1d931c143724e5d8dfe0d643894e5b87ea17e2706c5fb0d861c22705c1a321e5150636485410bf9381e24184b69c0717742fc4e018106127a6d6c7050ac1369e87083149b471c5c23e84b49b3f0c1418f4d898b42))) (q (q (ReplayFast.packedGroup 6 0x15b43c052d38302061407580a0a55f0e3c957441d803200b420e52d18df21c82967c5710aea2bba966d2cd155546168c289db13fa15b44f75185a59e46142bc89cea59f274c2b989e6a59b15e454c401d80f6007489852cba57e0dda964c0f71ed54b1e2f481fd0c0d4b1627884f513994b0e37c871ea583068c0c0513186f20dec03e92be9def01ec03e837a9c9b02e406181d1226139267248ef70b7e3932724c5bb0b72392275bc5bd1d6d392e7258ef50b7a3be295fc30d061e00ba95ec5e903d54aee0c0818501d6074295cc4b701de148a95bc57f0e0d4ad62bd924ca567091430352b18c822cfa769cedf1da6124c69f52af8e0a20c2956c62716614aae9328312a5531a0434e52a79e362cd2952cf1b16414a8e3658312a5431b0c390529f8bb617ea94ec2c724a14a6e0408184a5331c7435152978702455a94ac6810d3d4a4e27886a4a52319fc34f528f8d024a36163869ea51709e418c52898b4245aa943c5a10e45105604b841509714a1633a90a4a5071b841bb5281860e3c5a93ed27d0bf949fe04190868bdf1c043724227844e17bc0f5527d87da154293dc30707320dda93cc52f00a2154293bc141216549d61c383aca4e71b9c18386ff0dc946c633b91b0a4e30e941bb526f860e0dfa920c2c1248149b62b683f70a8949ae0288420a4d306cc2e9526787e615b43015237845648da932c2f306ed498e2858740a4c30fe42a2525f8ade292a92ec0eb013941260b1904906f5496e28a85d2a4b30fe490c52578dfe0d5c1a252559e3624ea928c3b324a20a02929c3811ec949460b88318a49f0bb41e3524d8376171a925c5351b5949262c986e4a48f033c0e5524583e246b2921c2ed1bd949060d983b2a47f1c0421c8560a47b07c4877523b82b21c6c36a8596a4730c1c1c78378a46f1c0c418523581061272919c04d013d48c617a9224a45f08ac312522d837223ea913d227062d48ae1718290a4530b0414843b183720df41bb81410702421c1d8808105820a4a913c6cd0a9148960f68312a4470504174522189a21374360521f8a7a057c2cb521d81020a5a90dc11d243346642a451e18daa47828d5c3db235541260b19048a42f0c1c1cd83768de31bc437b8b4ea42b0df4909c3770352058a908c0990525483e67a8d030e3a3402906c07300e2425a905c4d10a45482606883a4a40f07b42ff5205882a1542901c3550685480600988aa9103004c44051ff856e06a41d151fd82820db28fdc029074147e617a83169f8b04647e251f78e5a17428fac6f923e70e1c39051f182a2060a8f7c7010c4946de39691b6a3db04747e051eb8dbe1b642b051e9868e479e0d3810302c547961f38560a3c703dc29151cf8dc6473a8f0c6d10ac1477e1c08720a3bb06e40bd51db8a5215228d1c2df2345476637e86e4a21b443463251d7937a0e1c4d351d5805e0c3c8e9c5390dc9474608e8832a39f1b742b051cd8a5236228e5c5a11eb547260738fd4a38f1b9c41d51c58e5a175a89cc5292271470e17282968a9b1b9c2a651c1819e07428dfc385152146f616f8296a377014425c4db9882e084c3034daf9b5e36ec38e8db8a373253c08e8b2ca36f143c2e851b58d023dca8d9c19f01a946c61738deca35f047418a51ad823a0c628d5c2070c0d46a60098828a34f15b42b78af4a34b1c3c37251a3840e0a5a3ecc0130fb12276009889ca34313d42e3519f85c20a5a6e3cd931b8616f46e3519d8c821cca8cdc54723331b3418a51858ada15bc4ed502381c2408a152c19505491e1e0ca87869a571bdc8c24d139a56344a8c9c3f51c0535660738d58a233016c88c4c858ce23212044c03d0111410e0cb90429e2f1bac78b5117806e445a819c0dd2065445615891149f9703947e54fcd81c63f32628c1ab18a145ee397917aa18b06c47f150b786b643123e2c0d90f8941ae33690b68b1f06ac2c74f238e5212ba415c1ab20d50bbe15a8f2284ff19ac177866d11ca20ac338881703e201c403a827f102d463e3188649087d45ce3068736916305642cc481382b2201e2cb86e306f92006039807506d91f8627184a585720352177c82b231e2004252871700ee01c4847849b1162139c1778717105612948c788010cda01c403b849d211e22c424d84e7100e19c424685d90392028c8b987df07f2044c3f0480780ee01c4252849d07da154a400c6711002167c252807300ee01c486c8813093a162c1f683f91016437440348018ce219b4400518fa31e20aa400c07100ea200424c888ca31f463c45884a50e2e01dc038849b2323139c2e8518fa11e12928b9c07700e201d4666865719b1204e338866d102522c603880750ce219b4407849911ad20e603980770a4e14bc2c688c8906b071c2eb44a58cda129433788b0894b1294338866f100920c61838344905745cc03b8071093619ac41e866f105613c441c84e710621c5c2d385d0906320d4855883100e601dc2c6917d8a4e153a8b9c66f1055459e1e8842ea0f703bc0514737a0f61cda8a7cb2b07f22c3a2c7c10b0b1d41de0ea82a70435419e07490769f8f14bc2cb4f9d8bde00ba383c6f10e0d37b639786c09bd70df41d34de98c2e44fa6edc0f31f39376608585930741314626d8c509bab040c7d94dbd8cde17c424086609a1b1cb46de4ce7835a0e92642c265052131f63a1877c91bb) (ReplayFast.packedGroup 6 0x3df29fac71705214fce8a58252a7e319dc14853ef8906166a6b4c0df1ad2019a9f6c1c706c14fae25e84faa7d3136c24553e7931e15c44cf53e58afa15dc4c353e38cde15329f0c25520594f7e1cb83c4a7bb0b7c64253db89121652424c38110914f6678d8948869f0d3c17f53d781ce13047bc53d580a231fa739c4a31ce54f4e33b90a4a7a33e9c26985609f27067c03d80f71f253fb60738fec9f07068c7c14fd380ae3f4a8aac4cb22a94f3e03e82b501a94f3626283d5085507a613781e90cc14f2e1e884450a860ff29e4c4f10b893e8674183271d8921ee06f8066905f17ac84a47fd8dc60de2385c4cd03aa3e8236dc46f0cc1032606486db0a9d032637e85c9019221043fe882e8193172406486ef0e15032606680c9220216d438286fd0dba172405d806100be230c08c857118da21ec6db8555264e07329e3c11d0a9521ee7e0887aa0cb1b8436c83488e6b00dc39a9064a78b0bf41c18328a78742541329282a12b19c484a473f83aa1cfc83b4d59854235629cec66b273941b604d906c906b1cc441a4db98cfa36e285dc6792175022606d80889c0f19bc70350278546409a7d0c60d1f4201527afc0491ebd4a2e94583b2a7830b9416b80d48a8f04542a35111856644429dfcdb7194e04bc6ef51c3811e470a0bfc04f02fd4ef603c807f096d4eee03d807f0b354ee60938567217a15929c1d3792705007603d807d01860314825801c81d303a405050a9838e42a29dbc38513694ed637086d9068d17a62f481fd276708940f553b1838e061a9d7c1b107454eb62ca859b20e606ac06a536f88324dba9d5d0a7034606a40c153a9817e47029d3c19f07414e9618583a0a74700bc0aa9130a5cb14dc1f551638e0a4b926e6c6910cc532366e6916319194e8612a814106d54e7e13983aca28b102c8a2539d8d1a198a8e9c70123a54e6e03d807d06f947ee8fd826ea73334ec2de8d08a72f0e840c14c7f80fe31fa9cac5b518a24e4e0d8837892b30e1c1c2895886d30e141b45391a6f23b228d5c59f05d140ce0ab91aa9d9314d47644eb7a002166274fc2ad0566198a72fc2ad04dd34ce74f8d3304f2397a71cceb71c71374601f90329b270c0418e4caf834e040c0954c7f87b600ba636cc7f1b2632bc6364c7f992a31fc09c8dd0992b04b40978c9494df0e34537538f87ce122a357c5e50d5d4d963918f5b26c931d663a91009f3f037c7cf50bd89be10fa77cc6f921793ae61c283ae9ca7394c77c83ab1d714e360a98596a7174df418e53758e064de43725361a6c24dd2505c38514154e26559838515054e1e1a481070dc94e1605f80bd07454e0e38291d2a703199c348826ea6ff25dc2b78974a6fb0c0c182802ea6df102c9b7537986124de29bdc97f133e15b44c746af8d5e198a9bcc30b005d2b662bb857d15b14dde5498385159d4dd6536838d14494dce76185bf1c754ba60958568a59f4b3c9748b20a6e30e14391536f9b3e0c7c181802ea6db13b424f536b8e0a14e418586e4a6d33c542a753679b5a1c143718344a59b15bc5064a9b95362a84559856d15892a6e96685730ade2a6a9b2c6f714b54d8e7628ea90756390a530ca61071a28629b0c387070a28529afc38506cd4d7606080d103a1201e0d183a28d5f1794338866709ba081c14886af100d4d6e08285668f0f07643c35359870a46d29a9c4ed26a54d5e84e80d526a3023c0c351ab8a7a165a403c2910c563cda010c5e50ce20994331802123560564403837b057e06c482551aba6a246aa9aac9e109da27629a9c3f30ada3c029a8c67104ca026c10382948043179433882650cc6199c26e807f0dd24d2c01086dd269a4d448d586e9269a09942f286710cce198c26e934b013635fc94282951e6e18a43028523097146ae13285e50ce2199c33184dd2356122a1c9c39107254d469a58159100e0dec63a8f44a69f05441bd534d8ce23cb2010c07f06fa0ddc0a8815907220354010848b20160eec6bf534b811e0b941494de386be3c8a6f0c5770afe25d263ccde318f2112c6f0534987b241562b390550ac14d1e0ac859aa68b02fc05e83a4a6870aec1295341934607c4503533f844a0d2249ac731038e0e3c49a533d86b642a299dc53707d20faa996c3f926594ce62d390a0a66f26940f88a08a323167c8c8533586b23c8a999c1ed0bf94cc61c390fca65f167c8e2532d87ee2b5a995c5110a020352994c081030d3e7638086e50bdb17b47ce532782b20de293ec52d24f94c960a08f6ca49f0d54397924ea64707c4990c3130d9649f298fc1fb041200ba98ec57d0e0d4c6e3188b50887b10f431253198cea12e23d3c4730ea31e9c3a853178cea1c6a56ac3f907ee2b5298ac097030d4c4e2cf8722a62305040c0530f86be449a986c1bb11f54c2e3628588a61313c42e353078b7a0eca982c571260704648cd5301870243f297fc11906314bf63258a98a5f70fb42fe52f98cea471a633cc670e4542ce37190b2a5ef18d44bd52f583e24bce18986cb0bf54bc60f88312a5df15b41fb8602a5db046441952eb8aca159c26f85b4a5d315ec570449b8b7a126a973c57513a53dc62378f70a5c315c497052e58a6e1b92971c14122714b860dd85c2a5bf085418f52dda5a64b6e0278184a56b13b495a52d985e6489243bc37d10ee0de296bc4f11e254b560dd83b28f03)) (q (ReplayFast.packedGroup 6 0x16c8c054878f321a2aa42cc4d048f091c6685483998652062ad8cdea8ff3754668547da59e3342a3dc23d19a1376e0d6812b002e3374224844d19b6376c6265479989a51de2268cdca59f4b3c6639005020633140ca8cd328eb0edc9a28554a59f062c6578cc4a59b015466b51bf84a233427eec60d07a213342194e338ab61dc638e8cde828f3f743b8814688b7116c6f44dd39ba632d42258f009ba7110c2238cbc95b34b3c2bf8ad89a1316f47194a7d8cee0b8ca1448219a122082534d1bf1595299e556838514f928465088a1f071a299a508c387070a2842509ca69070e0e145094dcf9b9e16e46e94a65a6c229941c28a0f070e4b32532ca610ade287650e838d14c9359609b813d027e35929f3cab3124604744e553e5a7ca4f9aa39c55f0dc93706a398dc10926336aa39c495091e3362a1ccbef00d62e529f5c04f0dd21baca1c47b1891e4fac3d887a908e550e61ed9438a7d7123c9f55133a2660a52a38c06b16ad4036027900ca8df0f6c210546d86fa06a41bb4909926e0464484546b8dc2196c6f554698dca0dbc333546785c651960f68c84941f0e141c38a0ea8c716d475b80d4a8c304240b04a0b870e282aa2fc1bb1d71517600c802d084117be29685eea8b701fc03e9034a8b3020c08e817aa8af06d40ba51a38cf6468aa2ac07d27361b846fb880ca26700540129132a8a701e403e8ffca2670b8c10b4eb7818e030c03f807b1d6d365e13b82751b2d37d633888b88fa3437c3e84df180fe01f48994d8783da0a3a682cdf51af105be6828df102de361a823c1b90765360e03e807b208d32066408d82901b031c062807f00fa2032a28c3d5098a10ca86fc07d00f6437aa27c8f320ba12d285dc677238d32462098c9121755136015853b2807166ca018594a8970a14158837d03520352898c02f02be44c223dc47b0b521652a24c5e5005609941879095206e0df426e815f0915511e03e807f206d50ee1328c85052a03b404f542984060a42a12c2fb02220c52a0fc4dd20512e065c089eea7db1b9c37586ed1412046459650778b3e42c27f9c47d0cc12ece36b871900fa01e49cd8293077d2e061fc89e296b3038406f8c1c8d7b2fb435e8be08c37056491c406b80d6150c08c861a9183128c07784d10a3d186e37486e70dda15dca148a030c6e045e7018a0680d71b9c37586ed00d6043e78d89ee80d71b9c375810f022e1b9c08785b70dd6186ca0f94210da21c5436a8131027604f42bd857d15c22cb44608bb3179e2d8c2318469047e01ac1258e4b184a15846118bf917c60f1c1e8870b1e8a30b2460c6e70dd21bac593861b021e16dca12871904a209245ad8b5d1fe607c49f38297011e026c0e88aff076e13c45b2873f8b8a1c7434e461b821e16dc37486e70dd60b0409d857b0afa2b845938637165616049f382df07662aca2c0c1f11029045e2bd857d0c922b82087c10f0dd61b9c590857f15b218dc1e08b1c821f1604a1286d70dce1bac098813b027a043c08b8f1b0c36452c5b18b5b16b223041aa817d06660de49c48b648c371b9c37693b1030a186c19193ec8c37061c0c2861b04a22d645aa823d049209346ea807116be2d745b08b6500b61cfc0fb90768c372ecc5b18b81049e092c11f8c1517c6186c5fc53ed86c232bc5d948c18dce1bb45b193ed16b51ede0e385d48b031bac32486e70c6e045c08784410dd23c6c4628b27165a160459588c10f6e50ec39c8e030bba0f44695543b8dce1ba4375943b164d511613288d8a84b511478d9424a88b1b9c376857702320454486544384760f1a61ac45308aa30d2a20c1d5287f0a7410e543d84922d8aa1dc1ef102950e62538422a86f12b483f507d81ba4f34248907ca86b03d414b543388be15822d7c5af0ba9373636987191b9950161c09404a86350c46198c23089a09445b35431888a114c612825116d150be15f8662a85b1b4c330542b9292047459053d19fe6507c36886d527a203528d3c6ed0dce1bac8c286e926f607c459391a71689403637486eb201950a637386ed0aea276a7f9c6d10daa06947f94fbb8b5a3eeaa13c57d1639509637386eb0dda27bc089893aa84724ec08c890ca8431bac376912f0fc5507e36886d500c201942b3541d8dce1bb4a0dc119140d50660768186a797010c9e540b781ce02daa0bc6f9071a1c82a0ac671282717ac3315411833e1e82a05c35f211948a61c18f11075a0954914426184c20df29c1d383005d444627191109163120c458539383564e4a7cdc29f1f3503a602380e8a73b0e3417e8366a49349241be4df78bd64e72684d40b1bee34220fbc279001e00143be87530e8602240fb85df07de17e2a07c50f096150363469078a81705c46844a6994d20e345105173899a45ca06cc0d900cd37e62d0930b0e3d342e2e880f70ba933de67b816f02d6342a67bccf702e237e26c1cd8319ad36066c0816d1b19360e6c7816d1b053426684816b19e537de0b78df6a81323ac40f81f110894486890826ea80f06a41b9816482c7160c0b14fcf9f9e0b32a02c59f1ecd500e0d58160a80301d40398cee816f0a8405b478983ae09cc3c453ff825a33427bcc075053609cc7bc53fd8ce23452794c64b2295392e07881a103a106be0d78f289c93392472552bba57606840c053fb81e207429fcd083085a4fde0058f7d801e) (ReplayFast.packedGroup 6 0x1d6c7e98609007252ba011c2e5295652a400f805b0206331403982371f4a156c66b9477291d007e07980bf0206331411b801f004602a40cb819519be334c7a291bf057633846268ccb0ab6335ca3b917281e7040c662833119ae03cc0cb948081e7008c00f94a708ba03540798cc721fe0b7467094a5199e1a6c26180d70546332c0818cc500e6062c8c040f385ba338417280f283170cc466b845d020633140398105046e00ac304843f1e96110482d845f08c6337466f8cd519b61ebc62640f3820633140c58073046e008c00f94a708ba035406b82a31996016c3b287b50662335c16e8ce1020a00ac07986090d0210fc7a5844108be337c7e58cda81e70a8c66582370046007ca53845d01aa035c1988cd701e63364083810516ea3b64666865f28e50cc616e8ce10046007ca53845d01aa035c1518ccb0206331403982370c1a13341a08cc70316420c19843a7801e10ca1a0c0d7237e43fca489173189903ce16e8ce10992008c00f94a708ba035406b80f319a60a8c665805b020633140398105046e03f41a08cd7024e3d2c1d38cdf06c6065c7c4904286830b7467082a3199618343b842dda94e03cc6698103020e04145ba82dd0dca049ca3542dd88ba187c34b869916ea529c0818105020e03cc669861519b2008c00f80d501ae331411b80fd06820e9c1d2836307520b7466782d10f221dbc821855d19bd187e5ba94a70206041408380f319a6185466c86090c3e1dc466b46158cb2197430a86e48ee3008c00f94a708ba035406b80f319a60a8c6658103198a08dc26287710316331c8df90ff29221cdc626477180e63e3c9fc83231bb518561a08dea88bb11748df8c4d01be521a22ec0f319a611746688333259d117625d82a31996016c0818cc500e608dc3b18fa50eca3dfc7d187ad0c2a338422e84d909a2335c66d860d291a12eca48842c88bb040c6628073046e12ec1518ccb00b61d943d6861501e6334c66c8ce1097601cc11b805b0eca1eb47d28fa30ec61e64835845d0b0a337c26f84d519ae336c30683d50d1610b4277847288bb12ec015801708f211d41ea83d3091a335c66a841f08ba1d863dc8c4c8c2b12ec27084e309ba335c66f8cd90b0a3f422afd05f0ef903ce30a80f30ee2040c66282a319960414083876100b62dd42ae86e50cb61dd2079c6150ee2040c6628073046e06541518ccb00b6041408387610eca1eb4079877301fa2dd466f878719b216148218365199a196c372847907aa157c66b4787998a016c32e87758f0e33323b0cb750ec2337c26584c719ae336432c94728ec32dd42ad8cd70ec2131466c47618cb2157437240f38c2a1dc40818cc5032a0a8c665805b00e608dc00f8023294e1d8425d80d50eea337c07984bf0ab6335a079c615020633140ca8073046e0a8c665805b0ee21d84011801f294e12ec07980d48eeb13040794771803e008ca5380d72962035426b8cda8c2b007c01194a719c2185406b94b101aa336c26a87708c2b33840818cc5032a0a8c665805b00e608dc1728fa51f4638cc66b860d06633df421942e5820a040c26784cd19be3d2c66b42a3866e041c0828029045a2dd438086150dc908de14c82e519c200a415182370c3208b211bc2a3046e333c14f833085cb0a8c150949e8547332c1518ccd054e334c17283730056008c00f8017257e0aa4670802916ea196c3ba8cdf0a7247542ae810c8eeb332c1518ccd0552338432e8cd9054e334c1728373198a0d8c14e8ccf00463f6400f9115198e370466d80b5016603f42de8585208646243ba42e599960a7466794a700460a647ec82a719a6007c06a82a3199a0aa4670802916ea3d3c32d82e526d60e727eccccb0546333414e8ccf054e334c1548ce10532529c5ba8fd9074e3e0c1d1830b198e0ed432d938706824ffc6614fd98552338426e8cd909c2335c1ea84e319be0a8c66682a719a602d407e836306e633142c290430eea1eb423c4dc185523384a5384d71fc91ee666e9107027e3344663833328e9169622085b9098252c43da87b909f2123479a85830b4a066c0cb819d19863314a3f8cd28f5f015c2dc84c129621eec3d78fd91b82123479a858323153ce60c88f388557130c1558fa49b8352c42738cd91b8212f427c54b181c252a2a57d05b19a952b6221903ea94f529ca5446b58d6a148aa55c0df29510cc61988cd2a95346fc62654a799ba441c09f81a1198d08de11b8cd0a94b03d435f54a3897a52861e98472a93f08ec6675487999e08861268cd0824b338434d84c301ce182414c8e33198601640cc800719960ad46669487223d001e0cc8059064e001c7d2873b0ed200341104007800e002409251c98d3647227c0cf8100cd52760958cc29e73130479c40f399b643fc0798cc729373134a4cc13f19b9525e34d82ce846333441188cc8848f091c6645495831e0a7c3dd421f9f02087a7f2c29d0546333c7f28ccca13f3fa484f507583aa0a7425f805d01ce138c26e8cdf19b201dc83a8cc703223e947d19491279941d603b84bf00ba52449e687a31f463dfc7d2821b0336065c1918cc320ea33127eecfdd0c1a1e8c7bf9152a927038403354918892337219bc33719a10cc61988cd09db301d476c5485a9165212a47c60d099a3e8c3b4842d291b003c02a548b81ce0aa42259172a91309cc3e05181853a)))) (q (q (q (ReplayFast.packedGroup 6 0x3374226833100ce332401c832f03c2427c66a400d853a46fc6268009099600340c88cc721fe52441a080fd000a3e1c3c2400d8012035c8df8c4d00ae08c411b8cdb08960032011c01f294e0cdc095400d8ebe00041a040098012334c8df876080130024079845d19ad00260838cdb033603cc66b8065290e51ec665829d237e3134a5594a7016e333403e800d19aa00e422881231fa61d1c3a6807700123e343ca8cd90436136487980d519a60ae467083871ab1003605b8ccd00fa041c66d819b01e6335c032948728f6332c14e91bf189a52ac02b94a707b200347d2807719b2136487980d519a60ae409280f319ae01dc66c84d920b5003605b8ccd00fa041c66d80f319ae0194a4394a7028a003421f90f301aa334c15c8124801b1da48df8c4d00ae521ca55819b28f6332c14e80f319ae136466c80770eba1dbc26f8cdf22361e3c0838cdb09c2338434d82d10752034c05b8ccd294e062c66983a5214e0c8c1b183730436331400680230299062e0798cd709be337c270871d19c102de0838cdb033603cc66b948728f6332c14e91bf189a52ac02b94a700ea076476c911f1f4a18243c6874b024633541ec8145227e10fc67080d3016e096c1d48385204a334a0a2d1bf189a521ca3d8ccb08820b92091c03908a2524a083c22101e6335c269806528f6332ca53810708f243cc66681450f561da40918f7a828b10cc0798cd709a60514304843f079e0e9c66c810703362dd4239848d0a3e40c435b818b19be06447998cc68317156c2e58cc0828b0e9c66c8ce101e6335c26994a700ca10cc083847921e63334a3d8ccb03b2066ca43829d003e37ec3be87851f5a1ea43cb825b0d160d8c34c851f091a11d42c18145048d041e1d38cd900ee03cc66b84d303360194a43947b19960a74a5594a703163b6419381068317521ca3d8ccb053a52ac1d38cd900ee46fc626819b01e6335c269818b0c120acc66e43278336521ca3d8ccb053a52ac00f94a71f1e0c8c193949c88f3334c22ec199033a520a219c0f308be335a1d3c0f319ae0f543048ce1074e334c0798cd70336521ca55947b19960a740038e3319850cbe00f94a702560cbc66843a781e6335c2698065237e3134a43947b1996529c8798ccd08be23cc30483a71bf633547c680390e8e21ec2298cdc87ab117c479419ba37e313488380f319ae156c66f84c1099e066c66d41238646007ca538123293908de306819a81e746fc626947701e6336ca43947b19960a748df8c4d295645cc0cdc22119c103ce213948728f6332c14e91bf189a52aca53948b01e6112c25f8ce10e6e18241ea8ccd00fa0ae406a80611986066c22d8077046d066e0cc819b19a50f56a3d8ccb237e3134a43829d097e52ac22587370c12522c670842701e607642198cd3057e11740cd8cc320ae01ec03f8cc519b20f54172878b0f56096c0a2847883372dd40cd8cdf0d4e40e222ed47b199601d425f91bf189a112ca43829d2956116e02b875e886751ec66581d900ea12fc8df8c4d0896521c14e94ab00ae1d7c25f91bf189a112ca43947b19960a74219821b0f0a3e343a3887b000a3e1a219c19919860c8ca3e43a79bee0e9a167c271059d0e9e232837f8942147a1a0c44b29250ce601b8f8085bb12fc221901a81e7335c66580f3199241d4670948b295103ce14e805d296212eca428ce109ba138c66c8cdf00ee0f54a488f8b003e529c0cd8cc3237e31349e687a30f4a3dfc3a782dd01e50cc601b80d700cd0b9614e801f294e1d2c3b480fd220e0b76191812a857b0f64a5584fd0d36116c67042b58e9e23cc2d28cdf0ab64412159c44d08a6335c22c8cd4855f179430342218442333c66882af198e0944a4d42af99ba03dca5584d705660af466687470efe0ad41578cca857b46fc62684d7003e2dd415e8067220e00c401c8037200a33546648339065e11943028f5720750af6229844d19aa335c30b905a856b007ca538f8d1ef60c8c8028cc3064e334c15f83b7204d0ace8df8c4d01ee135c03e82b90d7e441a157d4a700c64f3c11a8ccd04b23322152c3d908b50a8e3388296851f0f5421942478742331211bc65d19b108c684193f70865041e66990f3199903ce079806681fb21ec079c0030435007e8df8c4d003e441a011c4df09b2337c2c28cd8803f03cc00f8ce1057a332c01182b9199a0acc66782bf19a63dec6688323020633141b294ab020a0dfc1248cc9051e09cc4ac8788804703cc00f8ce1057a332c0818cc5057e334c15c8ccd06ca076411b855e803f03cc0118ccf055a0abc6668ccb01fa1df400f86091bf5007e07e877d01e6008c66782af19960ab466681d9259a03cc0118ccf055e332c02d801f02063314039823701fa0b943ae94b119b6034c015845f087d03f60818cc501e6008c66782b119a60ab46668365055e332c0ec823720bd008e0118ccb237e313402b8103198a03cc15d8cd3056a33341b294ab017e03f4a5382e5054a05a466e8107027e0ea40e58cc6820f52ac3c48230804752ac00f80f301a6040c66280730056008c66f84cf020e31341518cd7048e1824231843e848f52ac12342a3a9561834123c193048d041e00f805b0206331403982371f4a3e8c3b18f7f020e335c30683a700a9041e00f8103198a01cc11b80f301a6041c082802b16ea062c22086128317) (ReplayFast.packedGroup 6 0x1ca429a86fd0b4e342c2b250278336137484a50258bca3f4280dc6710be6098c3314b0984ca3ff23f0c07d0fc10dc60d4837128c12bee5698afb07ee2c22808c0bd01a2148a2b7c5730ade25da802d1b513453fb626191c89b2f365c0044feb873e4afc43b4fe5818e121c2cc859b1e8a1b7c3344fe18e620f1a7efc24b06413f6607c8522800b3b9c7338ee11dae00147414fd798ba3f849e6453386b642a2298c6e30a6214cc98f831e9fa712d446ec8dd09613f46103820e9f5f098c2f993b29f5b120c0074fa58dee4a1a7cccf9925ce279a7ccc57b0ae2273a6c3c0811b0d3e3e0448f990f793e2e9bc802f0be63c5a7c4c3ed055d3e1e26e848a98b716b42ea4135826a316a7c1c25f0cc90436093810c9a1717540d08d0a9f031a5483c491180a2181480a490f9222243a7bec1f9040a00ba488c385071a2442685cd0b039617524f7d423022a044c4f74f71870a1c8c36383689ebf0e0c8154f4f87e613b42b6854b0b8e05c424f4f4b83723ae2782c1132332151a68ec2f71a39158e29a85629df72d2c2b88b2c8ac7158c2ca4edd9eb63ef42cf92229db3197c37245638a6a0ba483785629dab05ac75c4e9d870a3ee2739c38d1eb517be37585ee88ff11fca264e3389863fb262ec4c518b907de07c81f68f6f1cc43db4deb8e5e187a6edc4bf29591d9633e9134867f0cfc3b24dd38cea503a6e0c2e727e1036601980d89adb0ac47c14d4d89a239ca670c063279d0076013801c99bf19aca064cdd80e250020b3c1a702cd336e0779436996f017c7af48678886219a64ac4db2729215e29a93ac894f3d9c9b244a58cd64e02218c3e123c90b7600b9010859f04c464a401d802a0072154c6610cce1384252419981d6215a02cc05903321d8a002c1d500aa1e143d2860d099a0aa469e8005088210c2154c1d500aa3e343a3803d0682329c0fa824f1d5100160ea80550f0a1e9430682dd1da21da43c982a903da086465b8edd094e0014754825301ce1a6c16780e8996f075402a87850f4a18347eb914b194d1f1e02783db094e107a002c60d22a63e343a387c7000a0d0465b47c78c1a454c3c287a50f8e32de1278ca686ff13441bf4cb3835243ca1ddc3bb0e3532c606d8e9d0109091e1238dd3089a11242228cb2848f091c6588453089e32da658cefb08aa32c2123c2471df9217e42f8ed48d0717047b8858685870b0c341869e99b30b048944cd78a8a1b242fc4cd585d6070c1e64cd38b421702668c67d06ea484495f46738dd219ca667c72f2125322e33f8c8a91231cc444882b4999b0d1c8f383789997050c2c44cc98cfa424a663c22b2405331621c87010a5a15823e0c6e91a991d0e9e287c11e211ad637590c0848f091c782425b8e5e096a0fbc4d70d6907d60ea805b04f200f4038877d03ee1d4c3a187390f0650940fa4cc3a75a121c06a85b327190a0604182809983199c3308c8985721a5a63bc0751f5d31d69b98ec498cb3e8c81f41eb84da07aa56ac6810c21279612982bb857608b24bdc5dd10210abe33682ae92b325644f2897b0b6e15bc9bd863715aa268a626c3ed1c0525ee31a8ad50c9625ea56ac68115aa1a725bac53521612b562dc916a93cb25644ba864b131e18dc4c58681255216e464549598b6e11042b6857909ea4dec31a92a9131524ce85187229217176c36188090cc524260c586df27dd1ee61fb854a8f5f188481a47ad8b3e1c923cccad515be0fd457e479785d60f32359cf1b24011aa635986a90e351e3626494a08f1702fc9234789939a0fe44e747879212045408989ea8eeb03ac0514771809e40ea3b7cf350ec211b23b2c1ad05760e723b0c4d109151d7e22387368ebb0d0425f91748eb701340c247379fd64f3235bc3f90a911a9e132944900424852345c6710a99187e33b90928c2b179c108820e86a70d4c17f46138e5a3c1a2d2c667052a1374870455f8cde32222aec02d04de0ae46de44fd8be6062a23cc67104ca0a5223ac4f10d3911ce346882e88bb1a4481e44338cfa0a5a217c42f022a0464485442f9272044c4f6442b885624cc08989e48857045408c8904874f26944cf84f113050cde2bb9426866301fc26d910e865f1c5c1e343278a1212e2172c30727490af69df82bd1ada04f463b42bd826e04c463242b58e6242d2159d1e72195096e17383c6848f374c2288cb8846f17ac2f2864c84631caca21925684430c1486b420f8cf6181a0ecc3ed240d066e33882650ccd062e2419052829b083c18f414581764b2407b93d509690276077809c8193032463a4125898206743dd4107857e444a07ec0e520b103ee0278c7e81e71a5c26e8666804701e401140b795b236da011c0972745007e23e800f8cde41e2006c4a7224500268df8c4d220e00248df8c4d001a03d4a4c8cc6801b33748df8c4d001a11540078cda801b003466b855b19be33748df8c4d199e008c665800901ae0b943d9800f19b613042dc84f909fa0af47ef869b19aa336467081230c2e0ad2007ccdd237e313400480f7027e331a006cccf0046332c14e800d0e8e1e747c680b7003e08dc10e800f085d007e00687470f3a02dc667802319960a748df80091f1a007c66d80fb097e10ac007821b0646401205bd1bf28f1003600f94a7025646fc6268ccf0046332c00480d7017602e400f8b7506461c140068cdf0aae)) (q (ReplayFast.packedGroup 6 0x14a439186cf0b42176c390836715de19fc12a81c70e62198c3378c4c94df15243868ad90f6e167c88a8a6f1ecd44562bb8a269123071c41288910f6d29be2bb8a6e8a9315245058f1b14bf28b453b8ae7227624aa2a4c549081a282c88e454994be282c2a49115223b3c6c4635115840644522a4cf1b15c22b9c5508529075e04ec2a45115849a41d252fca0b0e1a2b8457a8af915ce2a8429483af24c243f40d98ad7117e25fa50bc6930d2a0352505ca0b142e282c1c68a5ea2273ec453b51118dd63c1a840c2d505c2035283ec0c101a2072a76dc15121013b3601d907c9a6b3b6c7668491091e34d2766cecd092a34e276dcd3b1db6124c767406180c20612887c5eb2501336666c874095d718d45755107835a15aa882ccaf257544060d492c09fdf0bac7f747e181da028a009c0130fc105be009816ea07f004c81f5035802640d281dc01320753e2e0098f8a8a63004c2984f7d80263df27f2c0131fc93fae0098fea8553004c1544cc38026330a659c01319652246009889099a3004c66847af80261eba30ac0130c290cc600983308bdb004c2f64f9d80263e7222ec01308b9008e00980229f2b004c7ca40fb802603ea84fc013213d041e0098106a1ff004ca2550f380264dd2870c0132261179e00985e6a18b004ca3150b5802647527f7c0131fdd42760099142a107004c965508180264f027c9c0131f2541be009938aa08f004c888503d80264e8a42bc01310ad31fe0098c7e9feb004c9c8439380260e4a7e2c01326d13ee6009937c9f57004c9b74fa780264caa7afc01326f13d1600993569e2b004c95f4e0b8026382a3e1c0130f8537be00990f285b3004c16c4dd3802642026e4c013213936760098fa69aef004c7a24d6780263fd206ac01301a914160098504805f004c0174ccf80263c52630c2450d81313656b81870bb20204273903c8a930f342a448f7a1de07b4478d075248222fa473c0cb2129227657c8ad7079a227457748c795f22a8487e897e8b3b11bc2ce48c38dda3c1a455c2c7208d05960b285989143004c04d88bf0e8241b47c98184913b13c478046838c060fb4341486ba6223ee2431c67d01360a5242ac1ed1b8104160828fb2909b03bc28f48418bca1ba42af86ab202520a63708307218a198a0b8c01327de057485884830cd6374c292851302e2117413586649037004c9f7815f2162120c33583730f5e19947a285130fe7023425a47cd84ca4a0c0cd40a5814a231c02682ae8e173a7c384c0ed05e11886310837327dd1bce27190008c4319bc241818b0cca17ac81c45c9a16222c436f84830316501c2cc43cd95c24cb457a40cd802640d49ed802e8197004c31040c98e961eaa05dc08f1611019612a827c80c719c438d4061a74e061a009c0cb00260d7c837401380260934837405f87a21c2a009c013079a017c06480cb0e62071c3db94050795017e90083cd0026019406580cd0176213432486370c860d5412488f711e2218c841881b20ea14843db859f22d5004e1e680cb00c2017c00987f310820af41aa883710c5004e065806300be17240f68f5704a6004c1aa86f30e1117267ab83cd00c2017c83782490f9a31846ce81371acd0f3603280cb06b6172439891950799172603280cd01761724414864920821482414c0cb019a02ec2918855199d17262e480cb00ca139c06680bb10d620a44618523115615b499e81b30b8d21ae2e484e710d645642e0486b8afa172242ec211052d1bd627892a88de71bd4379863710b9019678d80648d673b5c741860d1dcd0196359806500be21ac23688e70c6e3134478486b8c861aca426c06300be094c321863703da239c40a88f09053190c31b88e711e2032c1ad806300be094c0f688148fb319d484940138196004c44e835506b6213441481191f8a20dc7e088a10fb221ac99c80c899331cc47d5487590ea0c7a279c4f31f09322e338866299071ba4336871a98e31cb43394c6982823d7a631cf8d0e8e21ea452c5830915220612490d490eb1b8c2a840cb8026032c63188a510ea2202631c0cb0c9618dc43a88f0910318d431b88aa90eb032c43a806500c2440488e859f191521d6440806300c244042cf8f670702457c1c2885d18d221d2065c3c121c242d432488f70c1203340658c990d2e0194030805f18e204c409e8c63190631ea638c06118e21a046bb4c7180be04dc3408c70993323dc30490ff19321a040308def025e372287fc0cd01961a5a870c64b216b0f04837801324020d741ac884d216a45bc44e50b5a5da46a2854c383273e3c4264cc06300be459464c5083a1de210283ac09b08653e867d08ddea0df018402f82bc912f1544371831c912719dc89a488f8abe1b7c8584881912622040328061220244742cf888f0c96225a447cc8b22d6223a645c06500c6322c8f748939126192444049078386241a82fc26d06f9416e13290b906f61b8418381b11fc64252682c6e506ea4482675c6610cce0ae489041718a06144ca31416b82d634120b7c07b236505ae0b7817102d633aa694d05b1a76039c694505b81b6037475350598e2a0f32821cb3b0b422d1267dc07100ee33ea172c2e506ee0e8281fc7050ace4474371903aa07b0fe424f4a6b871a29aa81dd163270510062a18043080140d629e853b005d0c9e33e8326a06303d41dc82f09a17) (ReplayFast.packedGroup 6 0x230c7dc8c8e918714dc461864c894b19ac2528660a717033c05e82f0a70f17fc5085383995a111c7785381a6320c6a9bfc6e11fae3ee29bec47f1d6e00ba3e8c26f26f10d6e1ad8211069e0c8418e87d104123eaa883c6dd0dc606c4883537b849611b2996c80d20753d262f8936f1e921a5a893c4db0cc942de2f88668866f1c341e0833693cb121c839489387f22cb2108c35b1fbe08421dfc66f26f108461a7835b077e224c4f282110641224e397889293cb1f441df835b2446080c3f682df005a00ac29b86dd13c90efe85b83be918700ac380932c877f230c1ad831d060a1b7437183bf06b6488c893937a93cb279412990550c3a19329bdd055087619328e9c481206d45e645c8c8ea18f15747ebc48120a5363e380921499771c042f686248927124c7eb4cb98cd61b0262ccc59197a32ec65c84911fad31e677a84511dd931ae6358c789ae315d42bf893a991f17ac42a4c6b9ae2323c0968c6a90ab474c42a802e9b1b23cc89f906a9ae7431c6604d71825e35c46b94c6ba2f231aa6b9cd8d088e363a6b8c139026635c42238d729bc337842ba898ea31b00ac2104875a25e21d244ec51b1139437e57c8ad709e22bba75dd153043a0a7475d4de78c32094a63dd37b192d31e663c8de718f50efe86f83be98f7463463d53579d0604dc6eb515ba2b64d5a8dec67123792796395863513c94d4e7858b11165a4d4c5a5537b9cfa112c740537981e6198a9bac2b904dd4dce9b78f3701e617c47a4536f8cc6199403f80caa6d302fc06781cca2ef00d401980089bcf11442238de693cb27941e34cbfa2120c823cbc7310f2d217e42f9177197e329243ac40710e93ea67d48ca50892328a7d4c44d1f514d960ea81f5287d4d5e9ab8ed0a6b713b45885177a2ee110c650443988721c0490a831ca6af329c2238ed6a4d30fdc66b525f8bce13ae7af8f1687af01741eb84ea9dab3a7476a8fc0a28b19fc9465133a4be28e286bc1ed192113ce2cf926887df0fbc2794feb8cee01f403c913305253f462f38fd08fab40f47f5802e829b1f54108814d21ae451420c8fb890eb21d418e533d836a083a996c43b20a93fae0aa91011fd54cae3a08c7f1edd336666c9074a63f0a7c9eb53198dba48527d5c6dd242a10d47dc461585c619dc30a4d9f822a0464481478b8f16374a298c5310aa1080610582008c2b0a4414b8f0f27e5083e49081bb128d05366cf8615041e1b840a648758dc621d2100cfab225e0802202d12f080940c6287931885630ac481853138e56502a67dc07319f516962d2866284630d5c11847b1897a1ec20a2c09102893fb61508feca1ff01e487f4cc38a6a330a3aec44b0eb91d7e01c875ea623038ca4a40fd832203f2003c2a7000d438677b90e0a5cf19c4a1d52cf81ee4f42357c6710d5d15be2b7937a88631bf421846158faa1852841cef721054b362778f128adf4dfc2b78579130d3eae8978faaa59719dc35a519f8cfa024c8cf5271a8da49c289bc7010dc244dc7dc52c19b92060263ecc7d0439085610a8550a57f3e9c2eb5137887618927ced1370a6a3e7295dc20906414a0e21d921490eb48147dc421588223f12100c8750aa208541004ddda6b61b9264fcddd026e327a92bc1a91fc5493e0aa802ea497054413580d4a48f057492085990dc64e4a920c15d0b35101644b831d082210147dc52238642082483752158dc60c1482a5211836206b42b45199a3320a42903c0eb052508061008ccea403024c25a51e9809a061a8f2c02f0bce458a8d4c5392351475633d8f2c8afb15dc2be8b1ea39708340fe802e90bb19ec42e51c9817e034c29051bf881244828d9c3c30bad46ae37485e526d526e64dc8385138546a638293b8a02f06a480b5199a4660a4a8cac5130a0603528c5c2e31909462617182651afd46061c7924ea2eb005c0505173837a0f220f4c1e90cc945be1cc839b01a91dc625887710969459628380d4a2bf0c1c1c791e9247145662d3924aa28707241aa82eb078944ee1c783c8a26316a42438594a2470e3c1aa9236a2433d7c81d502b858e3f2252fc50f20ea3dbc3a0805128dd25f691e897c90ab14dc7ce479783921e5a2f7c393210516760da88fa8a6717ac2f7436786ce3c6c5168a770a664484577859d222240aa2cec3671e362bd45168a7705d214cc495912115de2b842ce89db14be2b822cec38d23962b9c39786f90dda21544bf87230b3e404c29a8fbd265a2b5c0a0859d246921563978765265a4e7412a88550bfd44867ab892b15c229bc8e889da94df1bb4309453386ce0ba478d8a2d14ee0e3437c853315de29bc943902a94df230c53789daa23f454483a48c38e5e230a888c38d239514ce17483670e5e4444299511da47a25fa299cf1b15c20d9c53b82e90a66276c7e08f1b06ce0ba42998c698232276a174cf1b223a2bbc5508a77145a0e3437c92870e462b9c2cf8c6905d1447678d83670e5a2a8453b8a2d071a1be488ac3af03664452298d12f0a61445698985d4a0572b9c7dfc38d1eb6167c7df902a86cf3d5c1b34fc7a50e2bba7dfc1411f8d3b7616f93f3237931363988fbe86cf0d9c78d89db145a29be9768ae094bf0bf48d7436786ce3c6c5168a77071a3b722a4cfbd028246ac391436786ce3c6c5168a77071a297a1b3c54914de2b8457a8a2d14ee2b9c37c82fd071a))) (q (q (ReplayFast.packedGroup 6 0x46d44d28ad114ba2a5422dd0a9102910d65678b5314b64cc44d1440d9102000a202c08304f90c863998dc90305014e31b800306ba014c326430591e6408433043038ce250a2029c00304a20c8418182030006014c12690751eae106a181c0530642000c12490d5063e3d5c20d830506061b848978f0b09061012029c35b00060d74029820321aa0ba41cf832104e214c43048311049a08f483a8f1b26c2327c6548e6d1d123abc88b81d5053a31f2201c9a108b61032029c5eb064214c421a800306ba0d6c124823d063e1b7420180530d26134c3124053863e44bc029937f21ee3fec0c3405380a6025c4264403a25e100c2f5846923de1a543498dc9258232bc6354469a1aa0c7c89784030c2e44dc0298097073e11a49b08c9f18f23bac22a8ca888d30e7c23491330e1911a62bf8c7888073c6c201445b95960e1c52b440d96a243f456543db813200ba190c003047a0924126843506b60d747ab90d505d20e7c1ed845b0836103430b90d505d20f6c1cf841b081a37c418f83210ce241e479a84890ac50c8620d90d505d20f6c1cf8321226e3bb4654805308aa41ec775445ba1aa0c7c37086dd0dc60ba41ed839f0c121bb4337885108b60a5c04c8fb9269236f430b840c88b719bc67582e907b60e7c2348d711e36116a234ce8b1d6639bc14e81d5043a07d46a484a30f8e31e222dc575147e16745594405880a013c030443580060d741ad87a300060d7428d8f5715b2106c44e870d26a6327c78043dd91e6230c01683dc8847012c03642dd8be60b72206c423081a4e0a211cee919521134776440d88a6111465543db921e298408a87b886434adc64f431da41612da16ec0cb0c9e01f49b741fb99c640d42cb40a1a5a6028403040039b260c740fd82dd0dc22034911801b0dba1b8c00183db0642080c202c30500c24dfc96980a1814202f41d04403881a231a1f5c4030cde120428484b085bb0b7418e43dba77641a42d3922307c2158216ec2dd250637c491142dd8c2e363a001cd93000507de0699208800707ec2a081f7000607ec1ed801b005600b46de866b07ba4dbc24482dc87b718c430a42dd84de02fc050806083ef07dc0018dbc83ef0b7421a800305ba07dc21d83e520d619843268717095d0b7600185f105ba198438b84af000617c416e86610ce242dc177802d1cbe07ec835826f017e006c05083db06b600ac030853b07d61014220802719760fb42c191c908d2094c0f684230bfe437c22d442383da108a1edc64d003600ac0138cba85bb0b7431a83db0636192c7ef851b112e0d6c123832103da289a16ec1fb07b60c6c1ad82dd090a12240158d4d0a4202f407b9396800707ec00181f7094a44bc91183d915f512960fd84a50a8344bc91144a5800607dc01683e50a82337c25286158406192430a4541800607ec1f2801b03ee13841ad843b0dde1a5c66080cf0ce202840e8c1d1030d0c6e10582ae83ef01fc1f092228007000c18d81f687bf152c2a0854483ef196400181fb0fda190457d92bb10ea07dc325842083ef00b401583df08063c2c101932b03ee41d257dc66f277a41b49118a658be2431a3f6c35b00061e8e376873320250c6e33a86ab2269000e001864b0006190418d8f5508350c6e00186350cb20c6a377c0bf01821a5a18dc31b0639193e065865b0c9e03147a4431b8dc61b8418d445b8bfe4dd2211c39f18b24e1c69691771de21cdc779431b87d6203491140038fda0c6c00143dd8be2129218dc35b1eae1924356863d08360b769bd83208007196457d8637000601a4234824b06361b8c37083eb101a41ba001cafb0c860d6c7ab84410cb219fc65f83ed1a864aec21183dd08ca0f3c9c08245046a000c53290550dde1c82001c1ed073e4e1c7788ef31dea32b47598e8b053a038403b84c5279a116c3ae87a30312000c7bf82dd1f42086a65fc46d09ae485257dc35b1eae2b6428d8afb1fbe0d6c1cf8cbf227d4c66628856a8cb319643f6d3190fd91966376865900fe488c98c83e90636082c1ed835b26761c049c686ad26f74dec174824b048d4e3626e8697019e122416e8fb50ad14cee1ed933aa42b472431b869695f70e7c90a4a27944e2bec5788af3145245b454e4afb8bfe20541fc8afaa6771bf499d4a2795ba2b7c54c916d144d227620d889c997f3c6c9b047b99422298489987b8993f327c65f8b268ac7169c2b1537595222d445659359169d44ce9b0857314c329841c28387141944962ff8815229d437e8a091329e1719bc82993750cc132fe1f983f71619327e1fa83f715fd10e678590de84130abc3368c7f19d507ee6c981fb0c960c84104835b073e07ec65f8439224a092c64f8ec4a24b4d841e08a129f57142433784b8997f0c748928faa83f73f7c0fd42dd85ba04aa206cf1b15420e1c51641fb83f60d6c06180b903964e320fdc40d197e0c7436e81fb27231ca4389513f9dea32b42258ef0997f0d6c0e7913f017232fc9c6d12519194a0e36e9282a6931b8c36e830526923ee289fc40d227d31e663c8caca6ff0c047dc855d26fd48565058ec4a27f0c8410481fb063a4e3436e87170e25230e21f913f11e6034c0f441fb8642082446181fb20de17c418e8d930dba12941f09214a71b1bb418e86e30dba1b841808fb9242a0f84675489d9e362272461c321041608240fd864d0dda) (ReplayFast.packedGroup 6 0x151c56b4cd592fe151e2ba854690ab1ba433c8f2c906b1cc40e38c9919aa3d5489d82db1fde3c442d688551f4e20d27dcc3ed03da0aba7dac5e526f13ebe24194029f17465425a46838a521a0a736d0d120d5366e7368f8a94cb299401791cb082e0aba154c4d90551107620e87d09b2f31fc25a4d959d3e4dca6bccb2b023a25321b2c98f023a23fa18ec1f125fd0c6e18e851a82d701e400a807d004a01eca04881f042e05ac6ca8d791b2e0d941dc8d9a85c30c1c17186771612424485c8265011e0e6c745831a81770c1c84890b907323a2c44e82e101753a2e2f8815501963df404a847887bb18c432491810cd60f741768e8b0e62450c1e2845d1f561b0411485cb26cd050e0a189f69e032b641e6841b0872146c78043bf8cde0efc298910b04a508c6183838f04613eae33580d508ba48840f44f3986123ce27c1d2db0aa13d6623e84b0887b285c21e4f118e6232647aa8f111fdd3d561cb917288d319bc23493ef02ae0b724eec3f713b93d269028fc499bf13d49544c7d99be31f27a3c30721213cee026809c887310e45a5935b15f13ce60fc8fae822f045c70189a2822f45fc08b4f118a6a44c2279c5090cde12c47d5846f0102161c279817a9de719fc83c4881860e220276dca1721e1041e9b7866709ba041a178c2f11e76506235cc6b909693ace13180cc821b14e40864eaf8e0a20a49758537005d3a2e0e093de9d1300540138421277911ee9dd847b01a939be33784151ac639b63378407090212c26ddc5f321e136d604b91ba9b6719bc25a866120a602440094db1890200ba6d5c15526dd0916584824508f11bce6c786df0de5033681980cc8a1b14347b54ca58cde11f426b84b088d319bc23446219b6236ac6da8db31b76329434d8620994b039c06f8ca49187230c5844d9388d6452a6c7c483268d360633785b51f6a3fca379c4830abe22c40ac92470de5274e4e98c3e9ae34d2c1c94d63997640f26a1ccaf02560c3c1bc48759baa060242ac85510ea0e82696c265190a11e440d807901323c5484181f7141d344e17981ed18d533de132881b278642441bd86a91439337e2418eb70cde14d47fb8fff216206ac66f84b50126431422e8f8299bf19bc3588f832329334604c8420997f09949384cbb84da420a64fceb718f131f633e848320261b5436985950b36157c0d5869108ba46549004c798906066c3e686df0b9121ce1329091204e3fc41c9425b84ca20bc34a9270839321cc8d8825b22f61a3c0e4810683d70c340f54c6ba122494c6424c598bd643ca590c6df0b2d2bee1c0928695ab13c47a04a7d8bba2b52537d06911e645620f5c5f303d520a601591a8903717c47eb47b18e6246ca072c0e51e7118861e987b086df0dbc41440cd99c603322e4c81b0c421722513c0c11fc910ae0b4842a943b01ec6684a0f81da43fa4e9c447186d24ee3388c8508f2470c03c809511860e4c81386e10196055485c492d84ca4b9c3f680170036437449686e1242642e2496c19b204e122a463c6eb2699230e13287cd06f64f0c26e8eda913b19c4132909528da285c9bc48978d0235ba449c72f1e0d1b6e6b1852f21e5049e38281270a724baa275cd6f1e8e106633f86da8817511c15785e50832102c2754881844a07aa43ad175276121560e381808877215401786e3087615aa42ec1bd27bd214633686e91e5921361368fc487af132c1eb480d89de4b144e941658906157c0cd8cc109c603440b245a584ca16923f6d2e7009e11e23e3c70121691ee6241855f19821bbc26b8fd28f5f11bc33f906a8f472bfc041898e8e0f19c48bc46598eb64b4a327c51b1dc1189636f86608c2b020c582435196420fe4583400380060d4417f45639f4e12d22a4c2c12439150605c806c879b327c1e64531844a08a43e844a591262c42242c4f509de24b222dc6df0be2107c2a84435931e2bfc041893a882333dc6c08008881b104486e435d8cc619942f8848a86b700dc1a0431b88ba198a181c0cb218e00ba029c05328b50ba601784890f5d088610c814d8bba1842029c6df2775000e029863d000629bc029400380060d741ad840d0636014c1108a7d04aa000c1ae835b081a05341748a8f14a23c4456242e98e0e1034029800306ba0d6c2bf8302829b000c1ae840d029a014c1108a7d04aa0d6c7ac8a25273a29b20a6c00306ba0d6c206870d0af20534174422180060d741ad840d04420c6e18d8403941e287218dd31d26c10c0e32482e88443000c1ae822106b61034029863106062a3c5288ac5168a2d2422d899e86073d645128a6d0df24a1c2a48abc8443000c1ae80530e1a3d5c3248ad8841714d483b420183da0f7a0a6c64900a7014c105835b00060d7418d8643049a10d41cf814d1e362b4452e9361152a0bf475c81b5129e080411089a506060c1612a935e84433c4412a8d1321ea40da0a6c35b00060d7421a8f1b26c2014c321862b063609342428221040205342014221890a4d842f2866d060a129442e822121ea41ac66080d109c64ba2252d0fd2009100e87e89a3080623fa242d361236a2b3a234cff70906330221ac05304164352201d16d12ca080e0da919680a71034029835b00060d7420182031e3610d49b08671236a2b4452e9229152910d63388acf14b648a4549440380060d74206805306b63c6c9b08403086a)) (q (ReplayFast.packedGroup 6 0x18d43f74117856607041aa873102de045c00182b51eae3c8c8a183c705b63fbc19884dd1e3627bc6d742b386aa1cc41e4423b86aa010490193b5198e14c20b7c003004a0d54398908d288e005410b8f23056a3d5c3f18d991e36502208bc70506aa3c8c398908d228601041ee81170dc61b5c370830919d619b419783c905b6397c0e086690616285c326411786aa1cc484683dd0e0a3c8c8a1804121960d14094822b04520bbc81b830b0c9901061c7835515be010415a870520d2457a020c117008219bc91c8adf06aa448c8c088d904d60e3c1188af3078a070c0be816f096a135c27f906b0c990106020838f06aa2a7c1e24041a472045c30d816915be0d54891918111b209aca22838f0462070c0be92af02de3c6c1d487e1047608d4694823f00823b0c2a38d3a808310e41d38441086e0acc6888d391a6e002462a80410e6d0ace4a48279007a0aca4a4ce631cc23b346cc47e189ae3cac269823b065e47ac33045479cca3e6c75342b3993a3a8c39b8ea4822f3c6c1c7835505660f1491c819f2302448c08b86ef0399045e1189445060e4e6c1aa838f05660f1419785470eea46040018adf22462364135906b0cc22b942cf8d9d13ca34d41f6811713b245ac5a7454795be0d54183939b2246460446c826b288a151c3308ae51b3a12d40758aec8a8f135c3778aec856708c48c08adf06aa448ca229239071e151c78d82b30fc225248f3823b24051f8676f87e11a7e279476984911dc6119428d49e5961e45ac58842b3860e4e6c1aa9239071e4e4c15989e51fdd2bb63378fd28a8f48e4a08854692932b7c1aa912323022b940b246a386ca255a2a3c59f05d60b0456f8355060e448c8c088d904d60954a22838f04620f2438b871515ca198433f84d71fa61f8478d8547134a0e9c3514547800625249cc8aed010624342a388e10c86252a576c5a11d922c124a4c949080a2c1a572c6df0db216548af4adf95ca2bb491c830715be1cc462888d90cba197c1aa9445071e08c457983c502fa3c5c57c93e51a66350438e8e691d5609e469f4d419cd63ab413c8d4095f33b9c772871d1d892bce1aa8a9e95db0d5411a92ae95cb0c1c1aa838f21962b7c38a88d90cbe0c1c91c8ec923cd2b7e1aa838f078e2a7e11d92ae94eb070c06a4a2b98d22b824ecca0916a245fc4d2497d8dd24792439c5e51b721ba463c8265212a066c8e990831e2a507c85c887328da096c78c8c588fdb1fb478d8af88fdb1fb410889d912fa29d41188eaf145525f610889d91dba2bb47e0811915be0d7c6bd47ed9dba2bb454f81bb075e190457987ed14560e1c54f821113b225f43f68a2b070e3aa23f6c3810fda29d41ac86ff060e0d1c1188a9f0c2a2bb40dd8379034e3d5c56f85711c86073c9ae8c6f0b6a2b942d08ee48fdb0e147b18a9e8b4b19ec2f2802104ca0abc2d2818b0fd93b7676e8f229af7517c6bd8a9e9dbb0d64515800313b23abe9768f5715bd3aa61c09313153d0d5e1ab8d7a9ccf440c57b4db386b248da66ad0fd11c7238c13d4cb9934e07c44ad4541802a1502196c32d06c13186550838514ed23b6132904890bf4edc4de476b9fea04aa386c29d230d1a3638b84b88cb32ba40dd8a9c8a0f159c2b485350ed5083e10781b7267a2b0a141ce0d224909be33a850b0c7622c4207804d0971074632486590a0e19ac32381d10d5a1aac34690930c7a106c458824b0492006c6f4870c83a318f442f86590a0e19ac0ee88b1009a434c1378283017e033c66a8ded03a1217e31e88b1009a0144283866b0c7a18c4458801b10be10fc82e924326ba061a42fc63d0492092c31886590a0e191c47685530e1b000c42f870c91db18f4458801b0cb219ac35d87610cc21b4c78346598cd618f44588051009a36d470384b7009a005c8f4875b00c209ac7c945078a0e19d42878db51b65141e31e88b1009a061c32c807d038a06fc22e85068cb3077447686588a0f141c2e581bf038a1cb42d687c31971141e458804900a2006c396864700fa19ac31882350492318482e85071b9209ac8ad936706cd1c3656c870d079a2bd44bf8af718e6276a6d9c63d1163077400182168f73120c8a38f6e8de722c437941658cde05943dc4d8fa1721b840cd43058d960c1448548b18cde120c6c788b1248e1b5436f8f311b6535960ac871b0dae0df2636c1f118d931ce0f8905098db000c4d94c5f846a0aba167d35d0dde470434b413598da359409a82cf027631ca09acd65026a317a14ac25f0529370e00b918c89170fa42454cd5817e413a0fac3232296093c1258d3d1d52399c14e81f489af135c34b4207840e3b72327c4390c9d251e16f820720e907d60fa91868c434434310492789b616d2300c6e90812105c3009120890b249c242894690bb481c8cc48359e2220d22f3c6431e220b7c1038641234619ec31586e90a3610e476e82250452335442e91c3012a330c4148eaf0bce0cf481d4cd58c82335456c89ef1b853c468d18099040e190c33d86e91dba08942f291bf20493356103840a94df1c0c9174835a3461e5c83f902486173eec06a410d8616043220ec5e5083a0aba3d1caf713462d4c9668b0e8c2b1bfc9c840a58c7a20d4791862b1eae27bc42a854714de02922a3c92b129a253c44b8930814b151c05280088a8f1e8c2a385290c2a26622a3ccd50106) (q (ReplayFast.packedGroup 6 0x8246488b0e850706d4140d28b02f5082600189a303fa2b3c01d894d091a0a049a08b4f0c8618f43d1420184aa499201dc2b3152600ec0fe8acf04022d4c4d182c704122d3c0018a07268223841d681f384aa0e04955403b83e600ea134d05b102500ee01d8b0f04d20fb4141426983e609a401d8b0f050708045a98b4905662a4c47a828303363a2c6c7428388de1efa0f9c003140e0a0c0f98b2a850707f401d82010e663322134c20904d22d3a104c20116a60acc5498021134607f456786e900762d24399901325ae2c3a100c1e904020a0c4d1863b25ea2d3a100c20104110a0e1598a9311ea462c17081ed21de296a100c63d169e2bdc01d8b4905662a4c2b683f700060a0c100918a85074d041ef41f380764c145a4403b83d20c243968b5305662a4c0f9838103fa2b3c1c38a5b060e0ddc1bc814107160e241418b3d065e16242c6871d0b4600ec5a78021251a268a184c1f305062cf4184832f8a520822184c1fd159e0acc5498381070e296c183837902820ddc1c583890b1216342d1803b19062d3a01dc1fd159e095418882b3152623bc212826513464d04470849906260c64162803b0d960be417d8f8507a617f2141c38105662a4c0fe8acf18de0e1c52d41f383fa2b3c1888309161e0cbc5a783af03660a0c5a981f326820c4c36585fd07ea42fc57b428383fa2b3c184832f169e0eb416090fd13460a0c0fe8acf21fa19c44d1428385662a4c1418265190a242c999432f83fa2b3c1598a9318e22d4c87e802113450c260fe8acf06122d4c87e89a306170ebc0d988be86130c440f9872d0ce64c5c3ec8b4f16564d04a0e831886071c5c047943526a10bf67d881ed075a40b4160825527e10ace0f481fd159e0e1415982e99d7206cc435422b9f920b0488f41f383fa2b3c0f9838104560e1c16bcf4714b508ae0f981fd26ed07ce39686770d3209c49658b2b05ae08ac1718a930d82139c28a850f15ee000c5878a0707e647b468687c1169e106c7d88c3b182e07cc1508cb1093d0b5e33f87ad0d5a47da15ad2a10bf10ace4a681fd1daa2b3a115c2e30cee1ad439686c109ce14542878b2b15ee2c3c1f9849f01022c220fec22b03fa1cbc30f8b2b0006281c324863d15ee2d3c2ba83f722e1081e12e829283fb081c549822b03fa0acc848826527861f3440d837b09ba3cdc50e42b38456081c54981fd056619c413293c30f9a13743778f3723310ace0fe8207152608ac159825d05ae0dec15a817d1ff90ad65a981fd04560acc16b8c4d1692081c549825d1afe2c3c278837b02b22cf406980bf0a420ddc37086e3019e000c1e585b50e2e16846b985511b8a506c59542b383fa081c549822b0ce2424413286e126f107f61038a9304560e440fe8b4f0cf609947da41fd840e2a4c1c8822b0ce209940fe929f26f1088e0af82e8840f08ac1118a5b040e2cf40018a0722222d2446392ed1655081e1038b2b04463efc52d420783d20c44a0d822314b60bf41158317040e4e72141c3ed04d3154c8a7422b84562cac0018a0704464bb452d423b8b42473420c871e8457268c0018a070446296c11d86eb11262d4c0018a0704562c3c1118a5b0cda179487781ed055e190c1f684eb15ed08ae00189a30456281a11dd23d169d08ae1118a5b25da48f45958c9b169d088e0f4822300823f045494223869e506c104cf571655081e12a81fd83da0b7c80c41f58c7a2d3a0f4c003140d079645c8a168393245c08e8a3e82df16449f4416b8ea2021a093c22303ca49c208bcf1b14b90286050863d288e009c1aa80031e36179a050c643235602841aa9447000618f431591ab0c8217940138041003200b40fe83090bd2089492f8d8d024e09a456c80b71d0607d41df811701490286020944714ca190c320802706aa18f409391cb0c560282093c40b1e362b6432740a18c8246ac33685e5288e1ba4382802706aa000c020802d003614dc8b18127067a081c181820919d618142448551016e028419b89ee824f006c374863d288e20a4382835502d600b4093903f06860f6462f416b805e3d7c99f4127872a19b42f28355008200b48b187d10676081a08bc11705d6330c0208027024e0e8416f8355019605ac6d686d50dc64cb4112834b1ada06020b5cd810141045e16f82ed06aa0e5c7aa81290e2e08ea052cf1b13dd009e1aa8041022e0e541cb80271e4605ac17682eb1ada3fbc2d681c9014a193428285d2814b009c001816b06aa0b7c3218f1b014905ae0138117072a0d540208c991eae05ac0b785e50cda190c315883526f22154885841c83931c140f4416f804e1c1408b8397072a05bc06a81c903d317ac115843c83930d543988117072a0e5c013816b02de03547918fbb0c9905be1aa879682d7009c08b8397072a0d540b581c90f2e45920b5c355004e010408b8397072a1cc43cb8faa804f045c0018041002a009c412944702de514c0f486470c92341ca2d841f1e361b7c2a887f710fe1f8c0b541e98082045c4129447002a000c0b7807f00fa00941ca8355042e07a43378f1b056637c433486df056a192c2a79409050623aa15ac07f00fa19a400a9447018e02e40138541083e147c22d87e30c410ace06383550d2e18dc2a08de683d3031c03f807d208a07a20b7c07900f60d5400182df1ada20843f587cf0f9607c478d88150fee) (ReplayFast.packedGroup 6 0x4e45b4406d81c6035c0368b5d0ebe2faa06bc13916cd01b6071806d188a1d7c5b9406d80ba3f742668c0117f601dc03640c9975a2e845ca8ba31fba2e5a046c6d5268e166c0af80b70ef60dcc03e86750d32160c2468fd30962035c07680eb011a1b04152826d005e0f3c064820700ae04e45cd8ba5173e2e9c5d1844b053e01dc25e818f1fa9081e5b68b6116ca2dac5b48077097a017403640c997262d6c5ea8bd717a600d41a080c908ed02de33a82ab0906491c05b86730eca3fac1718207052e0a44049825d002646543604207890619d405b871b0ce61d947f5924705564be4103825d050e3e2a103c2e30dae3fac2cf867505260ddc04983811aee1b04281916f0c62129a05bc003064e1c54241872d1d6e081c9238ff705b23e5c04d809904c2057c7be872d0e2a4be433a902f0c9209242588407014a02da193c4830e5a3adc38a8207248e024c12e907301a909862cd86e304c240d2155cce318f1081e9238675096a1ae410391948547000c4d8428d942e20ba145c9ef0011045608a81131351096607481868427452c0c341ff8b263c620e9c6e923a9072e2f2819b03fe084ca248489005d06862888f6a8313050494b413b83da048e04d833d10c50486016801b042d038606f8259006e3f6a059c095052502a695280b31556191c31a864101522c6a059d2a505464a9400189e70752048458f80b301c1048632392a481c3190458d40b395564bcc0f681f1130e02cc51b935914f60c1c63540b3a5e607c40f682f50df620cc0598a7b07060ebc096832a8167261c6358c850dc20b04948909481532c7458f80b3130e02a495240b3800616044f340a9963a1a0437b91df262501b67e693110f1d01862c281488087138c06a403f871e00fc74084670aa600fc740846b008601847418da100060c9c2bf8f2313dd010e01f8e810276119c73d8e3100c2172c0e38da10aa602a41c891091cae3a0c0988dd7037e01b400b812b1e4602cc269801b0a86173c0218d1717f2463c1278ffb1cee3c8413c8de112e902ce74185431cfa4d9c2228381075e2a62054c03f08d63a02030cda1007e3a04233813b1c623a0c0988dd703a6154c7258e7b0086345c0c28103195e4abc7b1806115b2160c29a844108c236b473e8c51092639fa021cda1007e3a04741813d1b26325a01fc043055639f425f803f09ce04ec718839117f206242db8121039606840708c7b01520d3c1c88043027638c40c481210396038405480b30e620ea45fc803f03420aac73e82711e5e0a341458e771f9e0d6a090c043007e04848a590670c96410400180a51b41048609d81231c6103860c485b700860aac73e84bf007e139c09d8e3107222fe40e081a1192e31ec0708121069f1dd492e848d009e13e473d8c650f6504865fc8391027638c401f8043031207040d08c9701c21cc41d482ab1cfa12fc02e828d1e5e395c144828b0241068683390030ef5062602182ab1cfa017401f813b1c620e440e681cf0312067c0d281a3075238247428e7900e606843bd8f7504e24c7c73b41a1827638c41c88043039a048e0d08122808736840218394824339dc7bc8e74808700fc8a58441027638c46d0817d1c1203fc0398169055639f4741805d072212ac1258e7b1cae0f4402185431bb61e7c3bc87670e7210040f78120855700fc1c784632295048e9ab8c96807f00fc73d839109560e3a024c57d1df500fe68b80dd0722125401f84410886114473e8c97049601b41278e57003639dc13c80891bd21d5c74387950542525a01fcd17092a00fc1f684e700920d3c1cb812300fe39fc25983d307fa000c41681191b41048e1608c9700ae125401f80dd00e204ec71883bf0246408c3a4874f0e9616dc3a987b51ba21f1427d816904e21a643d082b1031239e4155869e872f012464b8d170f360e5a1a7c049192e39dc68b834f092a1d543d587b30f8a38cc13a8e871cea1974a518e7e8093345c1e4801b0092395c24a83c7049e39dc04487550eb23e8c3da8e331d0e37a46ed8e7c8793345c1c8806d078f118c74188bd1cf90efe26184c11d0e411c74243978e9e03621cacc97027a3a0a1c8c13b1c6203c41c7413b9d0604ec6d0438f992e3a0c09e8da086b7325c1ad8e56869f1d2c06c434b871a505c33f9149111d0cee8678c5c854718d458e42098136381c19d84830cfa157c80d86650dbe1b8436986d904be4fbc104909f05450cf60c2825523f909a60ac826504d10cee0ab853d27dd07e60fc80cc866f19c414b9019012a3aca197c097082e12da193cd9f124a044c4e742d7a3722822159c455204508267b78d670b2907f645f81fd0c7a1ba48098947233907f6a2386e92026026c33d8f330d5e368c12f8dc883eb008443941e983720ecc2a491dc807707a47ab803b1af207d44a68209165507d601d894d1eae2cac0fa81fd05662a4c5a782d70006281c6bc921907da0fdc8a78af70a120c9c040817b02f206cc0a0905b0ba50c260a0915685af2d240fe8acf007625340dc81f505662a4c7a988fb07020b5a106ce9f233107d601d894d134607d45958003140e35e49228b4f041348647dc91ac83eb07f456789a304120b1c5a981f50006281c9a083130d9649f2104c003140e268c0fe8acf007625341048b4f26824942104c209161e23d433c8413258e0c24106909c8613)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c37e91610ad6122c0688dd88863026c274809500de0554218802e89571534393871700de12ac25ec08f012a026c134815102aa0994642828d09d20b746ca44ab8a9a12ac387848902ce0f841f39318895701bc2a68c510e4e1c5c0be8095013615fc9fa84bd019a00bc79a816709563c748c144bd811e026c25e901b02a6121c0f28f368aff05f404a86e704c6197c0178f1d021246922bec8950aab436c43c454d8dce018a2a4cd1b1ac218346a84515800614522a3c07100ea314c09e8d248a631094039807100ea33bc67d82ef0cba33b4681860d08be33e2289c6470c822392076c0ed1bc6144a28ac27f1a29144e290831104fe144c79680ec8a271c6437588c50a261fd4076873100e601c484b91351085144e076806f00e601d428985310006210c9a686d30a2a150681385368a73440406a45378ce209946b84531903a03b442888e90006009c421923d10c9144e0768c4d05be20740768c4d058201c403a827c8867200429040ed886603b498788d30a2301cc03b90ac88674c3c46f40ed8a22000c28987f511be14c437988b704fe03b484788f881db0564037807300ee01c403a872f214a48ec36b8bc117862ddc26d84330cba03b40778dec8a63000c421880110f9144e28985218006210a289c07300e2148440e9097118a144c86e4521a41a231446f807700e237ac47c908b116e01cc03a8c9f0a2b0db443e451387da01dc0388075093223a491a8413116d1446001827f0a99142e13286710f9a363c92b8664897319bc25884b9012e12ca281cba717361a6c5d64105995e041227ccf1b079911ae340846a88c7118c1a044eb80fa01fc89e43838706276a173c67705ce21748bd4143828626ea274c02d097b19c42f98263095512ce03f8db08957198c7c38666894f3a8c75f83ab1c7d01269548048892b2e7438d4043834a010a249c82b0a9d10ce1c983788843106c210804f0865045608a891302322402082c37d020a0dea23bc5351e3111c629c8ddc88d72124390432b86562512233c0030801118e7e0832688c3046490c420d8bca322c7da86ef0419095e00189ea83af0a6c0eb825688b7055440d80cb0cde420c92b8662887b0ccc2aa426784ce05f483e443b8ce20da21b0c00306c10a461d68fb1058207b49f08290883f1684392441d8c8e1fb220cc57b0aea02a21cac38724ea0ebc16583948397511c0e542ab8e520aaa133c19f04cd02369cd808c81bb037487d42958ce20a52205c4d31f85101e2f9888088033c6c504401f8d26007a1f7c4e907dd0ff6380843a87bf01f442643dd83aa3aea1e9c1fd14bd0f3e37586da85bb17ac16e43c9888237821e3c60b06510e4612a8f0c860b0e14182438387060e4411843bf806e318c386439795420b1c4bf43918722190431591ab288e01042f283070dd2458c8e5863d0b4a1fb478d8aa112fe399c94643918c823c6c7ab8a7715c20bdc1888c6906290e3e76a8aa0870708c43208f1b14590d5e68682650dae373465f42318706191c1c78a9d042227541c88a291e362bd41188a7305ee0c541c78a9d042227541ab811915b50d5e1c1839114520e3c1ab8a9c87233d5c1c78a9d042227549768ada871f0e4451487ed071e0efa1c8c391072d0efe8b68af0872f2ba41df8307072e0f1c0dc892918de0de4571814122723d5c56d43c78fda0e5c1839197212225e21dfca73070a0ea432c83ae872f0e043f691b5071e2bc21cac2f523ea45748778f4d099e06440c9438f9e360e3a1c8cf1b266a2bd21c7c63515e90e0e78d8af486cf009c1b3434f949a0e1c5604341867a0d04345834e86d3396c1fa85db09d50d6e8b78f46869f3c6c4fe834f0c6a27e21a7c33d0c8e27ec4e1834f22da26b21a7c64713f646d41a083811e8e26e21a0c35b13860d044fd834f13f24a3c4aa435b86b60d044fd834f13f23c6c4fe93e313be2034954435b9e36192c4fe434f9e3618d44fe43419e36191c4fe433d9e3627f20edcf7106d2436c2d181db18ed0cee0f8929c8397072c2d2432b823a02a2193c3271e362a3a193c6350c822a2c3258a71151a380c1f683f70aa602a2155c72b080509be4ab8119131d099e0be878a84c35194189406d80da2592111d33716a1081e6c39086839b255c4c786a3243105c658c857515cd048600189da81af07244d9405592ce0e144b8405380aa014c33a86bb0961032602980550e5a3adc29a8170816f099c93d405380aa1cb475b805304da02dc02790350b9243843558dbc816f01543968eb70cea120c0299247096a0276135919480ab1bcc02a8675226a02dc2418053108222c4137812124f219d404e926b0961027633a850b24d63cec25b405580aa014a046c39306ed014e33a848300a6242427e866504460574348845d232a1fca036cc6d14ad015624186750e3601f433a8583091a1b54920859500da12d425b85030a26465467087c300260a6434c863108b202345f08c2118362fdc60c81d506760152046c08d18022dec5ff8bdd18ba1d44044408d811a02747c78b84813b075404e877d0f2201543de8b8e813b1ea43a98c5d01122e1a046cbf317d62fa4266847080db1b542cd83730b2a4d1c92080b70ef6023428785030a26027466d8ce10f86004c00d81cd231e01b45ed8bd117922f4c7ee8bca80db1a648c780c900da04e45b0406d80da) (ReplayFast.packedGroup 6 0x3872056c07300ee01d40568e0f1c46429c0d181bb1bf902b603b8075015a47fc1ac8e90815b01dc0388d4502fa06ec72340ab801a001c03b807100ea0e7c05580ad0ffe211c1c38e971a8a43b443c82c71d620ab438440ad83b602ae03988691f7a212a006c0070006029c00687ff10021fe2053c8691002209a006c4ab001a167c32380ad10f20b1c96a400d895601d405580a7001a01c4693817d1c6e02bc0dd8868815f01d405380ab1b5202bc7ab888501620e7c425838d1d3502c61a98119104d02be05380ada6e21bdc05840a78156003403a80a702fa02b406684ab015e0d4c13f91c71a9a0d6409840ad801a029c055817d01a60e7c05640d380ea0d4c13f91c71a9a12ac06981319a123a4a069c6fd1c9206a46ea8dd90ac9029e00680ab0dfa01c403a80a71a4206a46ec8d1f1baa1592053c0cd014e02ba066c3871f2102be4258385108d029e0388075014d02b603a8e3501a63a642de84aa8157003400380ab015a12ac05786570dce1c6c32f86470e1605f48ff87110a9a394c72285bf1dc502be003865d015602b432384ab001a47fc0388d4b1ac2356c06684f509e21a6c6988e5f055a4e2c00c864b0c6a37648fd8469113502b6055865f000e1974177800d00e2134406980ad0c5a10941ea8548815b01c46b0800705de02bc056851b029e148a056c0710c66117c2a484248157001c00680ab015a191c09880afa02202bc3198681084904c66ec865f0cba1b9c098855f21924762098cdd90cbe1b9c8e486fd1a0902b632380ad0156197c003800d0dce04c472f938b03ce37648ec4131895647fc03881310b7234bc6a4869b019904c6038871d1a8d02b6055865f0cae001c006817d01a6191c255870b02ae05f437380ad00de16e46c8813d0262324c6e7804701d2040c0b381a70aba1daa056ce4f015a38e20abc5bb0b7a371c09c8f29197902ae32e800d0956055c0be80d3015616f42dd8f0882af12ac32e807102ae35742dc8d5e82af003437e80710956197c32b865d02ae343c7c9819f238e47246ec855f02ce15920abc65d00e216ec6af414f817e157c8fd40ab9ca216e472a400d81561974055800700e601c432b865f001a340471780d31c5a191c3858e19015b1a6c057400d8156195c056800c820f128c87b40ad80e601c405680d319d233fc2dd84aa81a713446a684a301de191428e40ad800e1b9c41d84d11a9a478c3198530801b02ac32f8657000e01cc03880ad19fa12ac32380af0e16385c0698dff01d600346c285531c4e38ac2a18959058e2212069c0730b7638aa056c0ab0cbe001c25580ad0c8e02ba056c4f1015a436444185a10abe221a056c8050abe168440540ab80e601d466e8e15015602b46a684a309a219ac1ae8b210cc502c631a8424815701cc03a8e1519ba02ac3938d4d015b38440398075095616e470940ab8dce1942053c3591a3d001e0a780ab01a633ec038807700ea348c08380071a8a4e14659400780ee034c03880ab000e355c0fc8156800f053c05681070156034c67d816703f201dc03890171a8a15a403b807119f6059c67280751a46001c85d8c88800f029c058807700e2182431180071a31053e05681070156034c0fc867100e201dc03a8d2319f603441d0810b21921b9c0a7865b23b1053e67d81671e861982069c1f9020e02b40a780d301a213741d1828508fa122a0a7c1f9020e02b4055820919ba01bc14488631afe42040a782868513122c66e428789023df2104c6fd020e02b432e86e70412429c14290c91bb23b62142c1f9015601cc038920e841307e4083865d015601cc03893ab241e02ac0cf818683f302ac0fc81ab034a060a0fcc0ad020e02ac49386fd0dce33ec864858f0dca16d4038807709c6137c2f584251a9e346411e8d3882af1c746aa415386b234e2083c0ab020e01bc13290271d163372083c06f1612099466e8151210102b613480ad015619f485d806f00ee01c403a8483041212d469182b90c6a135a066c0cd112902b685d80ab00e601c403a854d03f202b467793ab19ea0334847857c819b0e1443c40ad815a1644037807100ee01d40558d2304be215c0a9935100124fec62b807700e204f46a940ad8a6a1bf40ab80ab0dce01bc0389071091202b4661829504be32dc2a38008815b41c424486e700c6055c0378f7d060502ae85d807300ea0a1405580ad019a222a055c0ab011e0254143808f012a01bc0398075217219c413286e1060e0c3c180936f06f6409c42c810706820afc82b8df3106604b46e5428780de01cc03a90b90ce2363c13286e1061e35349b78e1106f6041c6bb8df30b7a3852142c0ab09d215ac142889500e601d41348554850b026c039807504d21534144857f1c2238941438285056e4ebc19b457f80e601d427890db10d90a2604d828909e215f61c2886c85131b9c03980751c220a2438d87111c3d15ae6a68ffe8a9b01cc03a886906da000c41344e984d212ae44581f980e601d4066d0db064d02ae2a687170e4e07e4055815302ae023c04a82dd0cc2199c13180130199076e039807521b502ae13884ab015a02aa057c07300ea15f2056c07300ea144444390db10e102ae05380ab015a02bc039888b1192076c19344ab83f215343938717012a0554218c2dd033507e62558c51012a07e4628809b08623144245c1671e6a)) (q (ReplayFast.packedGroup 6 0x5a431e823103e2144c1b180c902b2126c10b811f0a5e052e7c18fc4823f08c44548ae1079a106c2fe92271c0a17842ef80ff023e052c3b982868a2701dc4bf85118c7a08c40f89112891743bc86b8ae085cf18f4495807712fe08c492290e915c101de09082e700ee24ac53b82f7235e2b8476a8deb15410b9e33b807714ee22b47d881ed03970b8c80c829704be122a03bc5110cee099403b8aa10e5e37046b2824905cd01de28881cb04620ea4134892b014e01dc5704511819229dc00189db05ee3d5c57091af1f6204ec49544e9a1ce31f2267c0db04f20b32260c23d185512ae03e807f20a5085e3ad821681230244964818289370c3482f448b811e330a1cac573072911a60fa800a88672a440f889ba884b19b49594421a4d610821f7d28d0d0201d21f4d35d0d7d0f5e2bc856d1631064e8fa915d099e0e1c17a83ad075e43bc7a680e30322064a19bc3e9066e18d455740e781ce130413f43379e362acc19b92fc87631bdc34085dd102a1c34308433787622ac4340833707ae0fa219bc3b1066e2ac21ebd33507ab0ec45588a1907ae2a641f78aaf07aa2acc3738425155a10cc39486811ade2a8c790896b000648f44df443387ae2a641d88ab101520fbc66f8aae884b0f543208ab287df18d41f4cf1b15650f5e3258ab307ab450450c43b18c622abc32383c115650e8e52490ef13ed0e562bc80a886a7004c5d54337917602a2000c00107290c0e00083ee85e300041eb40598002016207ec00101f90496000812481cb000407242ef80023fb2156c00127ad0a560008734832700040c9428980024462143c0010e7900460008010850b00043dd427f80021d8a13bc0010e7509d60008f76826304c461542598a36106c21c83cd1d9d08369629354841348c406941f98d02076ea09803a83531e241fa89dc834f190459c41738ada49a20b3c63513e5055e8d78b1882a718dc01d414f829e09dc13c8c0a829f2f7c13a8be0826301ac5ce410d8e2a0f2c80e410782a2060207dcba916ae04dc5c840ed87da476a069c4f1055e0fb43df87af0d3903361fc80b1a54617f2057c2650bd60a342a0934e815b0e1414840ab902a00ea053d1af1a2646b203bc52f28ce4c8203ac62b007501ce2f5818a80e309941d8406f93c624340418956808f4da46ce40019e360002006c66f08fa3294330400b83961a9a003c26503ea0832000c00300023d5c00640018016001c00080030ff10006000807300e206d40898172800f011c003807100ea436424c8512808f000c003864721b220f2000c0ed00021f5c00587c9000e436432387f0801b0004076807300e21f5c41390971109002e0068047001601bc05488390a9d01be85588c8808f4ff4003400d801600040398077001a42b43f2400da112002c076807300ee42b4443400b800e1b9c00080ed00de011c2db800d014e22540058c9f090614d47ff90b11f5e04242cf8029002e323c8b584248017003400540a781da003433880070dce1c9c8499013110a220c05386391119029e03b807121c900360239089008e0004037807700e2003463c87dd014e422c3f840a7800201bc63c87dd03961fa40038473084a464c32287da808f19c400386e701da011c453888a808f19c4003806f008e31e40e58d15115e235c03b8071093a0fb41fc90dd0151011e33880070002076c3e983270e5244d4411807300e2425c874886e801b0004076807300ea1f4c86d87d68017001c0768883001642ec44a400b81da0004003908f1a16222a003c00b00021fd4039807121d2001a005c00b11a5001e46290970a4100060008007103a03b444c807100ea426447c863d11d212642904007800e03b41348001001a234a003c001000e21f2006c001001701cc03b90851eae2312003c433000303b428a8001014e02ac00388530c6a191c212916d11a1001e055800700e201d43238511101e426446d400181621b9c00683070dfe002c1f48f57014e001c056865f24e600041b9815104da09ac00180ab00e20d641a385590c8e0bc4023817d27f6002462a813d1a79011e037802f262a4d8c0c3876104b23ea407d876f1f32228c982889e801701dc0388153015a00340008373000609fc13580ab000e01dc0be91c705e20d647608e4107563a92000c07300ee02bc0c280b10dce003418386ff07d2029c056826d00de00bc02380971e6a1d841ac800b000201cc6438e1b0eba387a058c00d02aa0432056c00d000e029c0018359060e0df40aa86ff0dce01dc03880751d22347c1f48c9502fa3a540568e590162025c0278761055e04c446b880f03e20d02058c0750dce0c1c37f80771d220fa40378407005d02b603a8da500ee3a440388d1f009a041c09883411eae046405440a7800600340568359014d02b600680070de602ac13f91c7015a203c46d933110b102b613f91c7015a20148478816815b09fc8e3807700e201d484c8861116a0e1c37c8723093623ea055c00d111602ac44386f31106000c13f91c7211e2252055c5111115029e183807300ee01c4993815907360e6470e8cf3090e374c0c0400d801a02ac1a980a6801b02ac00680ad06b201cc03b80751c3a3a448ff83851d8102b605586ff001a001c03b807100ea0c9c056838101620d6469c8e9102fa0bbc72083450756079c72f8ea4816301cc03b80af86b2) (ReplayFast.packedGroup 6 0x156c5db412180421bac1ca91a6808f011c36886e90dce1b54a19864c80fb2d9c5b48b5d00be2d7a023c6d30e32011c03e807f0ccd011e0238120829b07c44e54121824201ac5b7813917b104865c98b57027e2ea208fc0af183e01ac5cd4047815e011c5b08c1f01b304f45cd40478dd21b9c326845f0222047c01c804701b22fa2023c111023e00e437486e70c9a110409080df00ce1d243a98d9d0b964724246845f011205340238b84829b044408f803901b1048637486e70c9a117c088811f007203645b4403980722d9c0228b5c81b336742e591c9091a1b9c374864d0882047c08880d916ba2f9c5f780df00ce1d243bc93cb172903666ce85cb2392123408f859f022203640a680478242172c04d80468243172c0d9859f09ce3c6c37386e9007604842e28b4482431b9c3768120829b123437386e90c9a110408880af0e321bb414b8b8316aa0f4406f80670e921de41ff8f1b007604868b5933681b31bac37386e90c9a11040578719010209e404482970eaa1d2c06c93e516dd047e37486e708ca193208dc06b16dd0446124813081cf0a7410f887a807300e401b8be6815f093409840719852112c6124021804201c40908d1480433d5c01040ab870a16842c3841f08de3bca010c07101562bac01080ab02364c1456e402180e2000c055863513ad001e2758021000d02ae07380ab02221fb434086f7015e000c4de916d0e42269c1c08f4710bd039e088811f0fda1a0437b80af04e2205495487210e3e07bc0ce814d0d3e016c153820901ce041c7bf821a815f02bc118827b100608441008071025a191c3f681f30d021a7c8da82c305960ec41c58f7f04fd04b641983871df204b41d7427b84621604108c201000625440388647251e1fb2100c07104021cac37b835f0c8e11ac3f642098d021bdc390869d0e3e06740a6869f054e0ab2100c969015e08c40018581137907ce2ee86810dee183c265916a824301c420e800302421c5c03886e72025048609080ab137a07cc163867112a107ce338812112a202ac4de8209260204844a889cd03e6080418380710dfe1b9c1bb837904aa09ac32a81411a0a149c202890318de16244e84209815604844de82090e3a4a32104c121015643f44de4201815604844de867112a2475c87e41f38ce202ac0908003137a26d44a88385022243f43f64121823e02ac09081f30cde2a5a0f9c071083a048433881f30cde25ca0f9d28d02421a0433780710c6a2b4a090c071083a02ac1888671024207cc083820912b632e487e8f0d06260e041008a0a841301c41ac92f500e218544bb41f38ce202ac0f9412189e204820f9d2f512d1048633880710d3a1a0497a92f6823f02bc118411b8c6a01c2088c64700e102be320807081574c3c038408f811e02547a3830722de42e4813815501950276106834080ef0de41bb8e6f02a20272038cf1b024201c403b8aa10fda22b4055892b015e19c40838a2d0176046a083d16d000102be03880770fda041c118897f072e07c4057410780ee2a84083867b0222046e53b8c6105210446055892b0042041e03b8aa100e21fb41f7897e815f01c43f6807715423ec487e827b03e629da055c0ab00ee0e3a055ca77020e08c4057897f015628b41838077154222b40538f3918d62b840f68205199e4c82083c0ab062217d41c140af80ee2a8403887ed067602ac1888382815701c403b87ed154202ac1cb9274815701dc55083870df20994055807715423d4c5778717222902ae37c8077154201c43f6916d23e600ec33f941280ef01dc495821113b63d5c570811d01563f0453b40ab8422276c0208833145901de03b8231020e29dc10889db115a0104516911d04ca24ec338934b03da02bc0554077820e29dc03887ed00ee2bbc10889db014219b42f28a2d04122b5c3798ae70df208ec24541078422276c03b8107022201c43f68aef014228b41048ad722220d2c5734111823e25fa083c21113b601c43f6807715de22b416f8fb103da048c8de901915ae10e4040809504c6034c24f83ed213a0f3203bc07710a20d9a03bc21113b601dc4bf8935145a214491e823080ef01dc1c080710fda46d4456803b0a6e17ac8134077989a071c3988107115a316c7f74071850e0b9c8c0807100ee2b84375861280ef18f4118800313b601dc4bf81f118d20c6203bc0710c7a08c400189db00ee2b9c9658ae10a52044468682e307a62b5c1e6926100d64862088c07125962b8431e800313b624ac088859f243646dc1e6411185ce0a1c2398f4700760e047b0407185ce2a84143830715de0d5c49581110cee01c2088c97f15422bbc1ab892b00ee2b9c173800313b60c8c45485a1070606e40f88f530b8a0c64189838b0712046c08886cb0d8e0be41d985fd0e3e0c0c177435780ee2b9c57782e70006276c143830706ae25fc31e85a1046207c418986cd0d8e1624288d277250d0d5e1738287115a0b82173c12105ce28b437c807715ce0bd41ab8fb715c10b9e173863d04620a1c2ee847300750d5e1ab872f0c3e0b9a1abca2d15420e1c37c807715ce3f1c1738357050d0b9e516863d046225fc001923d13b50a1e00189db050e25fc33b8a7705ce3f04397909314550b9e6308aa114ee000c4ed828705fa25fa143c0030a22276a08fcd7d046101de090807712fe160c456831105ce))) (q (q (ReplayFast.packedGroup 6 0xa747c680af16b2015c37383bf28820c8c37d836117660ea41db82cd04e209cc04281c3037a0224009813d1825004e15c801301aa12ec1428721024a06545c6817d178d02265cf8b99024a0d4a042c6e70dd61c6437680a500122e6407587750cba237201ec29d00ce1d343ca87490ea61b9c01e83bf099e0c8c1d48360807b1ba437386eb0dda2e5401e81690fbe38344f7403d8102021406e803d0cba2faa03ecf1b007501c601c805f00b2008408f804700e201f431b803f015e41646148bcf016a1b9c3758ad1066e2b342bb8f6880fb01c437386ed080202bc01c805f16b2016408f804700fa0a7404483a906aa0b4408b87930e964024033803523f1022608f8039008e016402f807100fa1b9c80e8323077e022406c80b501b73c6c56840d984922f2205ac29d00ae03941d58f670dce1c540dd85d9169502261248bec80fb02bc5ac8c031796022403e80670e9a1e547e68bfb203a0ccc0998bb081132f2c01080af0e2a0ea41e5807d00ce1d343a787950f6a35647e58c09180e18dc81c407d806a2e5a038c1b3015e00e402f8b5900b2008408f804700e218dc03e803700ce35a43a6829f0f2a0ebc1694037806a00dc5ca407d8dd21b9c376827101123c6c5a8933700f9022637386ed08021ba45ee81f116a20f045a64071849201c203ec6e70dda10043748b5100fa022491e80e6811300d46ba407d8dd21b9c40a8b5080e31c5438c84951e364fb202fc11b16ad017678d8b4a80b3047c02380390dd21b9c220805916da2d7c02e8b6700be2d7432681d50c1250fc9b2878516aa1e9480693eb16d22dac25f828e80bf0164a1e405d807201645b6844f16dd016601c805900ba30d4623405d80720164220805d049230a202ec6e90dce00e4326860900ba30f40238c03023e2fb4a2093650f0a2e243d293eb28a2310202ec6e90dd6106c01c80471806047c38c83d9201a49aca278b8917da18249b240598882047c02386e90dd61144225805917fa2ffc20d900d12220a942468b7b17ba3024150869b1f1d0166225845100b2092461186eb1222309202cc11f08aa110437486e70c9a2fbc304844b08aa114422094410efa1d4c61b86e90dd6106c2468089187e40345c54049808e00e40578b6d180630745f68b5906725102023c039008e08f46144047847a08d40578039031e2d6402386e90dce193422080491e1e30545f180e11819012678d86e90dce19342208be320121d3c3da87470f3a00dc0578c15044a08a4369871900764de402c80490d3630b4644865d09c2309c9e68c2480931ba437386eb165a01245a840598dd21b4c37387190dda09c43e8804100b20b1c11140598dd21b9c376814d159501266b480b512f613ea023c18f0072187431b823d00e2008201ec0af029e2dfc5bc827316f900e636886d50072134c0f7403980ba110401e811100722fbc232845f186e036c02384c11809011e61f86d10daa017c0f98c4a807301f402e8441007a044402481b108ca00e40eb813f04220364057879d1f1a0804023805884032f746fd8bde827f110409f87470f3a3e341008441015e086c02ccc1917ee305c1e8805884371104023d441008e459c5fe41d78222017401e807d009206c423280390882075c11e8211027e1d1c3ce8c2522ce308a09fc0af027e21ec5e6421181ee382a0ebc1d701b31d1c220887b01b1075e23284410f3a08040eb8c0f22ce3042100c44117d2459c5f341d78f3a1dfc22080af03ae30648b38c1683af110436886d501be0a6c0eb827300ce0d8c3a68795059a0ea419f85668363117c02e404980ba117c0d884e70dce1bac02441b1807a017410086d30e32145c8f081b11bde198a100c6090da21b540f9d0390ac101f602e845f00fa1b4436a81ef89aa158203ec05d08be1194088803d088218dc8148b73031e01f202ec111015e1ba437380210c9a182402e8b6116de2d740f98b67088a2da426986170c3a2dcc5af944126ca1df45aa87a901de230428f81ef16d507ce5ae8b6f015e2d8401086e90dce1bac38c841b095a0a5c1088b5480bb0444a1c86e90dce0444057864d0c12017430e8617043607cc806806b04022e6a0f9c0210dd21b9c088864d0c12017430b861d0436114c3698719041207cc46086608437134c0578c1f189630141ee93650efa2e2c3d480ef1182403428f8c43186e07be246878c80bb008405786e90dd607bc10d805c831f08f45b14047815e3064a208bfe807b011c31b803c81b302bc06c40db888218240578b6f183e30fc232803701be30dc03383d10e8e1e747c6842d099a312c30c8c0500b307548a6403d80b2011c3048111015e1ba4375802103de00f45b7805d983e30fc2238c37083612b45c58c2b26ca08f4602403d8042044405786e90dd6086c5b08b6516d20a7c02e844516ce106c25084ad091a2dac5aa84c5007a036c13c8919031e06745ad8f3f16e1086e01080af0dd21b9c375871908a611346198c19083612b414b8b85042309e41e441ef96ba2fa42268bee80b30444a1c804708be187430b81ef00b108260578b6108a6305a0f7c0af03de03645b041ef808e18240f7806b04032e5c9b2800883e72ff49b28b8283df230438c942c80b302bc023845f0c2e18743048b6f183e30c46258c0501be0a7c8a993650ed23dfc5c588c11886132414480591892) (ReplayFast.packedGroup 6 0x14c0704057800627dc02b8abd1286044c0da8eb9151220dc5248f250312515a029cf5700a6000c03092b713ed018603080030856014c2208f1b02e2466c58c406180a64adc4a1405380c2015c029891f0c6a24fc791864706b225048b6891480a73d5c0578113016a15d46db83590c820c5417a8052816b02bc03087291cba20dc51a40af800602d405789aa816b4cd403040af80ae000c4e0859d12090226071827480c30184323808880c3015c0308f1b1579018695380890c7a3c6c59d80af15123d5c00189f712862c640309245133101864a1800313ee06e406c8060815f000c0578f4b120902be78d8ed51285022604480af016a2a1c02b8abb1e96250205ac0570112000c05a8a63123e270417b91af1eae0cda05ac0af0112037448d83851e36250c31a80b481bb06e406e80e5875e038427a873e81bb06e475c8f1b151102be001834100ae02241938ab51daa24f2044c08901ba2ccc02b8ab50006041c1a04089815e037404480570006039491689c081cb015c17a922d235e3d5c1ea40dd815e022406e8a4081bf0ddc1bd82f30282081c18940dd800626ac02b8a1b148e06e47a988ab0702257c84883b305e60b0413040af81122454001890500ae247c083894081133c6c04480dd12861bfc0578307199903761c0808900ae247c06f80dd21fa23f206ec01307360e641c080570fce0c1c85c88ed1e32005c0158c59016b46d449f40898026037c02b8f1b060e022405a8abd111225b4072838107320e6c85c88ed1e32005c0158c59236a2ae205acf1b060e02d459a86ff01ce004c06f80b51e3602244c888cb00ae0c1c1c08399073642e44768f19002e00ac62c91b5166102d678d80df01120c1c06e80b51b0611a2072c30706f2479c37f80e4816b26642fa80b481bb06e406e899913261bfc1d7838106b236cc418899504321bdc53e40e786f2479c072c359068d022602b800301120d0445589c08113015c07292f5011222ac94792ad165d039655e88ab1669037e00189f501be265c07292f51671039678d92b081c3192c01040df80ae2aec599894101bb06e406cd00f1e8d02d63208992815f0d644a140898c822ada035c0131e41015e9878f1b000627dc4a1805715120bdc7ab815680af01aca228056810b18f459d4075933201c60018d7d13ed01ae4cc800313ee015c03580a1167501ae0f888151f6200ec8918a8880af3d5c02b4067800627dc97a899880af3c6c987800300ae27da030d1d11491017e3218021112e01d202cc6430041015e4a18a4923a22c62029d269148501263238b38808f06cc75c40439e462cba01ec5f3005209b4186849b0316484a01cc3f90bf9004e0098251026100ce2278020802700cc3248012806700e4019855b009100ce0238033004200f422684550026010c2878c3c809300cc010803d08a61ba4375804700260124287841b026e2ed2024c0af0e2a1c6436082a51869011e01986eb0dce2b6201ed47100672dbc01c80330ab62edc09780fa8067008437486eb006600f2021c0210dd21bac01ec41b007900ce010803d187e1ba43758dc30042112c2468039002602bc36886d5188e307c28784a1095a037c6218b8b0066159c0d7858300a6500c62e816902d500e636886d50072158201ed43113a500e6021803d004204c402f803900261ba438a86eb008e143c28c85d50836015c35686d10daa312c2b2843d00c1011e009803900be00f402386ad02620164625804309a6012401586d10daa15947d980618e3a30c202cc02100af114c0358ba0809318c421f4047808e00f402f803900261a6405786e90dd61c6420d84ad07b21234744926b084250e40908b8b17523e3c09c8299259e2f62023c03d0042017c01c84e7002602bc37486eb183e11341048c1908360f6448886bd0a1e10840904043989200f4010805f0072004c37486eb08a630e420d850f083100f636a86d10ac2117c01cc03d00722dba01ec039188e004c01a80af00261c5438c86c100721b4436a8451007a30da01cc03900262db438a80af0e321b0436886d50c92008461a803d854a158201cd4710026115401ac6490041004e09880710072017c02c8021023e011c0098043049218dc01a813917ad00d60578b59006a019c3a380570dce1bac376869b02722f2c5e4829d077e0c8c08680a510ea04bc01e404382620924009813100e200e402f80590042047c0238637172e2e9c0578b5900ae0a742818b93172a40241df8747064603f40869039175500f65d78bbb01fa40e45dc40138072004c5d3811f0072011c0098c03053a04c4057805f16b2016437386eb0dda00d403387470e9a09243b6879517da01241df83230df60d8405283a9076e05a42678c2f17120c940be8bc501fe065414a81490bc614ac36740378c6e0082009c059004218dc08f80710d3604c4057803900be01640238249006e004c281806b1895004e0578b5900ce1d243a987470eda004c5cb8bdd284200f40b4878316f603ac0be8bbf01fe010c0708bf480870ae432e80431802301c0cb8060807b1b9c37586ed0111004e0578b5900ce1d343ca874700ae1b9c37586ed053a00f40098b79172a0214044c9ef07821e1a042c0eb00f23e343b6816902fa2ef407f808517be0ae432e804317d62fc40cb911a810b1b9c7bd904d06462f941db83608027)) (q (ReplayFast.packedGroup 6 0x46c56590fd1342160c82d8d8f21723cd48e741978b6e167c850904283230564132826906f6241c5138392831f000c501418b8cfa046a0c4c24708da008209dc13b1f61004e00984708307004c67b417d80263162031c01300c505c600983fc82d7004c449416780261c1a0adc0130f8d055e009877082a7004c996414f802645e20a6c0131f39052600987b0827f004c686413d802640ea09cc013077504de00986a88267004ca34413180264922097c01327a5049600990c08247004c9b541218026458a08fc0132509046e0098f2c8223004c84d410d80260f0a075c0131fd1038e00981e081c3004c799407780261c6a03ac0130dc901c63388d831e8e09941ad8d77224d017e7e4827326bd014e009934c808716ac0ad81fa807700ec038804300a6004c071802100e2010c01d805f09de13d45528ab50e52404a02fc071008601d402f8aba80eb01c4021803b255218d455c4071a61e00ea029c6471575010e001804300a601dc4f840538006014a02bc18327420a4a029c0430076191c4fa80530d02059a029c0430076059c37b82210086014c4d5803b0c8e27d41ac91b500761bfc0218381070a20c44db40538006010c02f89f500a64cc44a940538006010c02989b700be27d413886f922da1d0a029c3230752014c02b86e1212a19fc8fa405784ca19c41bb927103ee0afc1ae405380a60c3418783230752015c259850a80a7014c04d8323075232fc16a8b0880af0814696404380ea4bd4038930d008601c40dd80750076465c02b40719eae01c4021803b01c21a6431c805725da2c4a070c03b00e2010c0758633004204340708a34821b03ac03892ed0076189c58940eb80e2010c0758b17162a45b451a40eb80e200ec97686410221038608c8575233501c6070805f00ea00ec91e80710c6a01d4523928f1489038603a81f1007618d440a8b3080eb038407580531eae01dc03a8111021a02a408c846106320fe40f688f1160104460218a42821b3d5c01d805f260a2c5c32586350042337c58a40ff8af60082075c0e113224c147ab898481c303fc01d872901d6265402f899701c2004c3408d6f2026260207fc01300761ca403140fb870a0bf203ad30d00934bb405440438076190401d80490b6e0d640214049807603ec024803b01fe014c07d8075007618e44cb81fd021a4ad4581410d966618f459740ff8c7e008207dc07700a601d44c980fb150a03f61c282e881f7014c4668699017501d60388075058e01dc59780eb166e1bdc34086a1260e1c7a075c6350075038e325803a80ef190401d407580be069c01d4071a66a00ea02fc64700773c6c03b803b160a017c59d807100ea008402f8b3b1c06054a03ac0e300be2cec59f803b160a10ec03a40e383da01d433b82e3052e020401d8b0500be2cec1fa808526da2cd2042c0130c2501de07d800313ee3ec4544807511aa014c05d800313ee3ec4544807500a623541704075800627dc01d8b0500be2cec4cc81f106261b2c2fe807187da0fe42a98b18806b0fd401a405f8c7a2cfc01d805f160900ee01d8b3f010a004c01d8b3f0cea429403a8a89157a014c0388999045603aa038c07500e22a2203ac01300762cfc33a88d500a6430459a863d167646244cc800313ee07c41d1807516320c4c36586cd0bfa49b41f6802100ce1434073407580a600ec59f867511aa18f459d91891332000c4fb81f107460c1c03b839b07324654028c4151f8a00a46cd403b80a22cec32180511676179402986790d32235403a8607001a07b40718a8901b200ec39981a101ce03ee52490ef01d5039e183916f06ee492c1bc403b80a22cec42a8b350c56008466f803a81c7014459d86790bca01d430381ed01c501d6009802100a6014459d81fd133219e41f6841300ea3cb41f78abc80eb2c6459a84f507ae337c8d085450d3a1a942e081910d0a0b24178845680cf13fc7ac405180a60144033867d0e82139c34e80dd04be2282028c051151201d40288a8900a60764001812313ed038e0018fb113ed0146029805101c6039c04d899907da45fc075c00313ed039e07180e701b21c5c029869911aa12d40758da301fa09ac06a815101f60c8207ec0d90e2e014c07180e71b4612d40758479133212042fa869911aa03749468abd01f602342f780d50dc2103c32686950cc503ae24080d90e2e1a6446a8053017e03ac13685f3061a089c9bc40eb81d61ccc78f924f1ea103ae0e1818681cf139c793869d255219fc007803a81c7036438b805319b22664071826d04d6039c33f86811b7a00ec00f800f01d6139c2518f13157a03ec7ca92c9030d03ee0de91f081d7036438b88d500a61a347b5802322de2924001923d13ed039e06c871711aa014c34e928d09ce2af43468f6b0962025c240847d0726358a071c0d90e2e2354029881b01ba1a7494684e7157a1a347b584b1012e11f42f740dd8cfe07e2028c0d90e2e014c06e8019002e36d48f480970eb60144273814502a212dc34e8f950cfe1a0413581da81bb036438b80530bea235406e89991162206c6b18f1507020df48da815500764dbc33f8721251a1be455e91231491037606c871711aa014c04d82651612206c1608f150d3e42e433f8daa81b3004c80940b589de0082057c3f7006901861fb802080a73c6c0294057948618e4523405380ae) (ReplayFast.packedGroup 6 0x3eb403e40379ade00da021c007011e09c4150807d0dee177434092a90c2246d48b5869f054e06741c582ac800f18f4200862b008619ec34c800680b343d47e8404384f2010c31e81d302121002021c043051e3d5c087834102ca08047a7805882cb3d5c0b28043051e059c31e840082cf0d04278810f0ae2216c2e3859f036641c423793292115059631e8164815702ac37b807c82cb100401d8393068209e4029810984f64d6418540438c7a17946dc81fd054a10040fa804306820e4c01d8483034205949be8fff0212059a021c1fd054a07d413c85e51b7208040e9804304f600ec0a183851eae043c842846f06d6095482940438cde120c0b2847f1f02010a0a6c59f0b4206c2039c66f00e600ec2d085710d0501ce138807300fa082c8b54073890617ac0398f0b003200a40f3814c873313c414743958c56023a0cdc67104ca03740cd846f0b1a050485c837b060e0e0496882748337066c3e685eb070246d403e439184021684665839104f10e4e1ca83911eae0e4c087439583fa0a3c1ca83979eae043a1c9c529072607f4147926700b10e5693380210b4245ac314807c872709e42d08ccb04010e461c8827b0b420994338804101ba4b0c13a4391840206e42d093c9051e19f413280dd0716107a1c7d15704e90e2e1c0838523ea09e47a38274856b18ac047863700420ad41c58d6f051d0e2e0c588bb06810ad6417827904f60e147ab810f07ee0ad21c4d29306810e0e321808e86e720cc149436790660a3a1b2c4a900410d7e0f8928d0cfe0e44a09435d800608021add07900f9010e0d08043005d02b6056820886570cac1a04357815e380a1a9d19300410d461fa802084430bdc17a8220869b0a3c0f8829081933d5c064434ba46624b2064c2650cee032491542d189da0082064c0030192099409f83810c7a023c7f58df700fa1bdc2ee81ed0bfa1c8c39082d10b3e19fc7d29095007617c490f8f7c81934624064417987020c1c1be83ad0282084416181788193192406483478c7a023a064c021019200ec132813f025e37dc03e83810bba17d42fc83f70152023c97783371ea6495219fc81500f90ce620d8ed083df06e40f743258dee0c2a191c63d25ea023a0c9c3870df20d340c982f5078e1c82190d1b5061718ac03e430387e6016404742fd9e3650aa047cf1b011d037678d80dc85e33c6c21941f99e3607e2037cf1b00dd096678d825885df3c6c21a40d79e36035a0a1cf1b028501b678d806c84df3c6c137428b9e360a2a0e6cf1b0399015678d805483933c6c0e442d79e360b5a173cf1b266d0b9678d836485c33c6c78042d59e3646e2169cf1b17010b4678d8350859b3c6c21c42cb9e361292164cf1b074d0b0e78d93e685733c6c9c442a59e362112150cf1b107d0a7e78d87f685373c6c40c42999e3629b214bcf1b15890a5678d8afe85273c6c51942919e36260a147cf1b13c50a2678d8aa8850f3c6c58842859e3624c2140cf1b129d09fe78d88fe84f73c6c4e542799e3626ea13acf1b136509ce78d8a2484d33c6c51f42639e36263a130cf1b1349097678d899e848f3c6c4b842359e36207a118cf1b14a108a678d8a78844f3c6c4b342239e362a52110cf1b1429087e78d8a8284373c6c43f42199e362592108cf1b1245082678d891c840f3c6c4ab42019e3624320fdcf1b122d07ce78d8b2c83c30dcc8ff41dba06600ea0ebc52f007501d6183807481770b8405d41cb8ce2072a098c075204e066c9c7819b04ca04c20e1c5eb095602fc067825f1db506c65ba803a82fb166401d4111822205f20d7c67d096a334425841a7a1ce00ea0d0c26309f9065e40d8f7c8087005c33e8483206a010c2b1809308f5063e2ca803a82af19bc6c183070342039c280806708fa055a0b9c1730041044e1f98020814f1b0c2fe408f8006280c04781e1032e295c97681da811f063c047894b014e26840da81130501029e0f9808f1296029c0ed408f83e60ea404781a71eae06c459381af0136418403585cf03861a320d3c1f3011e02145a889a1058e0ea41d681070702295c183837903ae069a0f9c3a914d22a441748ed5129507be94591dc83c32d140018a031eae4c1459341db9eae2c9a0cbc0271595023e0478b45032e07844d0872321fa4c6c378408f83b60784475808f1eca2c220edca5700061be40f08b45250e07841d4803b22ba14d42cf81db0b2d07867ab8381075229a41c38a57060e0de40a08c6f00762d140cb8f5d164d03ae0758d6283b72d145658a030282076401d81591d3a2a420ecc5a126164a1a0ebc0d915961a64399800321fa280c0ac815102aa23ac1c0838714ae0b94135826d1f4e39bc25c8b2703870fb423041b1834e4ce401d8f57164e19f404d8acb02a205540a088eb0006280c47b830b14ae0e0484282e508de09742b141a7834e1c5c03181a70e2e4ce401d808516a22b2c0a881550282268487e82c707020e1c8cb8a5703660b9432a9281164e17647ae84e7253106be0d381af010a2d420d7cacb035e295c083818e835f2b2c38b830706f20e0487e80631341069e99c803b02362b2c0d781a707020e1c1bc830714ad06be08d812516a22b2c5869339007623ac0a0815502a23d5c59385290b12421423781af134243f41638381070e1c7452b86a105ca124403241af9d16066a0d3c12516a2)))) (q (q (q (ReplayFast.packedGroup 6 0x425402e867f083d015e34c80430ce2099485c84eb06f603743708301060e0e042a08007083e05d2021c07b02a205540e082df008619c4132893b00ae2c249a580b31efa409c333854103320f84105808d078a04148b041c18306070405d817483b316847ae81f2838305040e093c30cfe37e20e0c141070207620cdc167033600ea0c1c003000d04e605988e680870994338809b01b2060c6bf87330272010a0cec5a100b9066e0cd819d218905f60ac817c830701ac39380c9030505d614b812d046104a606880c1018e0aa2041c2911aea0a3a03cc73101b2009c0d5812900a6378c1e3807909ce41ec041817504320a4c18c8e0103da3e24036417580a606ac83d81c1010706ac0298de300060e3a03ccf5700a606ac6f18079025205d43ba802700060f1c145835110660864041829282eb1cc42eb41299bc6000c10083c702520824020829e82530f1c7e0410d86325194110407980a621440018de302520d542cf807907020a94086807985b6000c6f1808f04fa01e41e38731189a0f2c0d980a305d60504249817524aa496414242eba15e0de216dcde302520d5400183c705b6088413a838d04f10b6e6f180030b3e04a41aa83c718ce0a967ad8274853f20cc0fd412980f2378c2cf8fe1070204a400187230df20e8a094c0791fc204361c0859f078e319a051c20100de05ea03cc0270006378c7ab824d05be01e4175810d1122028c094410d821a3d5c03c82df1bc60f1c0e0829304d2118418c81130c5201b20e0c3c7106501e63988079038216ba0a4c061011d01e60a483b900f22094152407982920ed41dc8de3054a01ec03c8821053d0a9616d87311fde16b495f414985b6000c6f18149054a3e9c86142a58006378c0a483c88443088418a4149878e0a9477b8fc1043504a6037828a821b0f4416d82eb05da1cc40a486430cda04a4835810d06fe17620a4c8b309ae19b40a443d19bc60b7c17682c1000601f41e7808f0b024a5413043cfa52a10021e3cde3078d0f367ab80a4878f3d5c0d58003014906ae3db81c7030206ac1e3882506aa32641e4c5ad1fdd0f1e0e3818100a64ec4657827d01d204d21e1c401016a0a3a1e0c10f077f48f413443bba68a07dc29143b78e0a01d21d4c28f0c7a00d404743a3804e09d21a8c17704f609f4003835120f60e3e0378f5705150d460bb90c304f509f6337811a82ef001c1038177080243f4003820702ee100416383a900de09f412a8381070a0e1c13c88cf04e905de00383a900de08041a88177075e05041c08385070e0e3c13c4351800e0e8c31e808f075201bc14781b324b60d4424f84e723890ea6003820707460ea420083b703660b1c89485d2876f001c8cb8206875346dc1d1c34107460ea40d885a1227216248be810e8763059c0c743a984020d04003820724fe0a3a1d1c14107460e9e0b3803a8747001c1038201068206e41d1919708010e8e10081b921d63d0431e86490c62023c0198e0300f90e8632482d0804310a4010439b888600821cbc4f700410e4e22480208723111c010438b889600821b5c44d00410da62288020865f114c01043098aea008215ac4f500410ab6222802085431154010428d8ada0082105c5830b6907d62c183a08077165c01d41e78b3600ea0f1c4830075074e243803a82bb057401d41cb8b2600ea0d7c489007506862d4803a833b16c401d419b8b6600ea0c8c5a70075057e0af803a82b3056401d418b8a7600ea0b8c53d0075059e29a803a82cb4ea41f440ab83c602aa033c66f00cd041646c8104828737d414640bb9b0602ea097c3b921f104a62f28424824f19e419741098bda05c2055c225024d015e03d8e8a80873bdc4614037a88e07d2003c0370802015c33f800701924f0a003c007006e100433b812f04f609e40848341015600ec0218385011e0a94391814d060a3d5c16985fd03da072c7a9820081570e1494386c50155042601b813f0801015e01b840100ae04fc1a0405780ae00ec01b8401025e09ec20f8381070e0e146fc8275061209e202bc043006e10040978128808700dc2008677054a1b1432484e91eae0084092828f021e1e041a04037800e00dc04782a50ce2015c02185eb028600841b4828f021231e4241847f0d3a09e427394170a4a12d40d78275009e0f3a0a1c6370085015e01b805702121ee202bc671000e023c147805706d2008202bc28f006e0a940c882790ce2001c04780570cfe1a0406e807d04aa17ac83c939d08de122413a814305a61efc24b83410d36014c7e4827a828710341e74057806e0a940c8827900ae014c23a834080af09ec9ac80478c6e01f201bc05702ca0d0401d8671006e1a0406e807d04ca41e413c846f1eae043c842814102860804029827b008e060201bc1650682059c13d818b051e00dc021416780ae0e2c8da82b500f9015e02b8042825309ec1c5872080af19fc34986951eae17ac3388165068200ec0878529033609e4a0b8275033a167c02b820102864214237866704aa436c0b340578bd6048c13c867102ca0d0415280531b923d1413d8129070a3f241608f3900ae02540b8419d8e4a0e2c0b3c05304f5059601d82a50b4245ac03e85eb02ce19fc20f871f07020e2c36286f904f6066c1c88275024605940948cc682cf19c483c846f239a0e5a0b2ca170742241a084c67f0d02) (ReplayFast.packedGroup 6 0x139c330816f0ba5025e200808da51e01f203fd39b011e176c06591e91eae0c7c033817505a617e203bc07f00ee066403f809702360df41bc82b7273602142e981bf1b92023432d865f09ca10dc11b408d825202341bc837d056e0e9424d939b0279025e070818080ff01fc1be86550ca61c5c1bc82b7273602140c081c5038e06fc1d285d10a0a102c537864c80ff0df41bc82b7273606046e485cb09be01fc046d2db0e8a062203fc04325a501d60ac80b900ea4e6c1bc837d056e195c0be81a1258101d60ac849b027202e404280430dc60c04187803b03ce085c0d0807f0cae00bc1bd81810e8a071c6e482b10119015e001827a80a3010c06a809702aa01d41238051010a098402b8003040e08d40d2871702e20a440de812d04321c147ab826302ae0fb40d141bd8bca472c3038417005e3c54055826d257905c67ab8171016b023c315864300fa02d495441a580ee03643368291011e3d5c0b8c00304c614a40b840d5808601d41238051010a09840018207005a006c2f88235020e0864183813c812f01440428043093606941488f510cde06040df80e1012e00ac1f58dbd0972079406a4097808606941488051030a025c7a8849b010a098403a823500461f541c080e7236a007c03e41a5808601d41238057091a0694131818125ba06cc2a890b3075d069600182070a7e14a413786b70606486202bc0430006081c05c866f052219b402b808f04c60fe40d1c26f243101ee452912c80eb06ac028c04304ba01d403d85a100a23d5c13180c502823d7203dc0431eae01d433782910cd619b4047826307f2098412e89590c0501d602180b90cda023c7ab82630cde0a441fc805102d60b240ac816703ce11bc24b405782b2075c7c1815925a50146021823500ae1c5c399863d011e01ec27380750006081c0d180510086015c399807b04ba0e8414841a380ce01240ba418b882a3f141ef845b093501ee021805704ba1c5c05c85a1048e06ec2e24075808601d412340578086091c12e80d9031602e42d0805722ba086202bc04301b2015c33f807b01b2062c84980670c7a023c0ba80c680af010c06c818b2126019c148825d00ae0b24168863d0c5e023c4bd807c80af0c1c06c818b0172424c033852900860a4412381a308de1994835808f00ae05d40e8831f040d068e6c4825c8317010c14882470cd619b416480578086015c03ac219025a000c103405780860974130830700ea015c944853300f901d6021808f04c2098c1fc92a900fa1c0c2f580750a4e4f942a2417580860c4429f80b90a520c74148817184de1ada048c5db0d8608ea043c307017205a41bc837702820954048808f03e202c44708f5d07f20fec1f882c5210a126426387a7010d024605c80910c7a0c1c1bc81410172421423781550186190c23083ed02264b1c143812712f9024618382c721fa0e041bc83770282095484288e108de023c8a2906a80cf010c1318003021e05c40f9806700fa024408d8337058e05d404781f121de09a418388e3008643f413141758616019e021826302e207cc37b868100ce046c946833682e3010c1318003021e02e4092863d0152023c2d0818b264a4bc2048c5eb017202a42d0809108de198433f871f0e4a37e437c83810282455c1344091817202a42d08587215a149c3628141250e0edc13480c5070e0cda033c0a9017216848b4404980920314021804902e201dc06380c30e6618f404781a304ba02a40f8817501620c1c1f6806106f202440338538834701dc399863d011e012406393050317010c05c826325e20bcc3638afb06f1012603b80c7008602e40a080490e6618f4047818b0346098c97885a11ed9068e89c80b88317097405481f10a5202c42c683ed00c211bc7fc4049818e01040c580490461062e08f81410172076405c85a1008205040c582690df21c7c856867f0d0211bc1ad418ba5c602e2063c0030172043c1a080c700ee1ccc97180c48173056405c4047851a4a2402340c780060d0408780c70297050489c8158818f18f40478003021e02e429480c7051e000c1a0810f0ae24982063c0030682168408786830c920a32062c0c5018e060206ac4090c99031e03b80c701a248e41de83791a861b8c36e86e102523f9c33040c781a248e426c84db03020ef41bc8d4322c103160b880c302960602061d45509d502e606a807f0172030c06280c7003a05f408d90c481ab01dc06a818b03461b8c1bc837d056e4b020d1c03b033317340c0418b83420e9a06ac07702e203540e9817d03ce138c312417184d60df41bd86e1285d03560c0814b0e6603540be81a5200103560a581390936035405e80f7031640f40179345209605c432f83b683174b6c3a2918f0311035606a833103461ff401d414b837a29d209cc18b035e079a082c2470b0209ea059c25d0b020d0203dc26105921a7202bd12f02b2075c24d814a8087010c029805702a2055403d81e1017619c400e90e31fc604e203dd09100860c0400382f300ae014c09f92250ce2007425e847880af010c02b807a811b0cb49a1407b80f60c1c85c407b8086014c046807b10ee1b74187812b0ac9023602181bf030101ee37190b880bb3bfc78185851c51015e029905a8087010c0ac82651b1e018c1bd807f03a6032429b87328087010c02b826521720dec37083810192)) (q (ReplayFast.packedGroup 6 0x18dc2b7404984ba086437c82f506221c7c2cf8317036201240f6829101a6020a06ac2630a521b3c8ed831707da07b42fb80a3855e023a037c1b103c6167c736400f808e3d5c1728f57078e0bf418880d70df2003c38f859f0b4206c423a8065852a0474142404980921a72007cf570cfe1a0403e86370c56023c0f8917f0bf613e4364800f08de36240f140498c6e0ad2023c003008e18c47ab810f00fa18f41ab808e808f011c1008049036e0d02024c07900c9011e03280470e620f1c06c80a2808f011c1a0806f01aa171c0a6804881ab167c0b38f570802043c14685b9247e031e954807c80df3d5c08785710b85011e1a08f570802043c02390ea80cb3d5c13d81770b3e043c100820722ba09d4037840111560b1c87e9197067a0e040c88f5d028205b4032926e80df3d5c0bb859f021e080405281b525c205ec1a0808100de40c40768190818b4bcc04740c385be043205cc373051d02de014830d03be0774a368162816735d4047408380fa023c37a8082816335f404740738802081c039902b04f501ce1038363080209f41a08f5700e6043a053d39d282e095406e409788020d44003820721fa1edc13d4075891a0ea41a8863d00ea09e4047866b02d609ec18285f88123428c04740879266023a042c0150cda007203bc209023a087a033c5e502624b642d2404980ee0d0200ecf57003a046c024806680ff0a346694067805e007408d807f059a005405c8f5700ce03140a090851eba11bc835867f0d3a067203fc64300290076017801d1eae019c03f827300064bb413d407f81723d5c033802f003a14a403f81170326119a03fc01500a201a6315808c805f18f400a401d860e00741bc8381002a48e401783af03661794183801d0186005409181210c56472c303817f0936054a017c32101b50076017830702420072017c5e5002900760aa815102823d5c03380b90086030c00a801d201618f402087331eba42142cf846f024e00bc05b8fa70ac6401c2e9401d82aa050418380b91eae019c061801500a218f406a804125be4214237903720d6078433f801d251a021c200401d802a11bc835867f1eae019c31e804104f6036c144869d091e118200acf570006005405c807500a2023c03380e7003a02442fe81f1018d007600a806700060214047817505a500560018051011e01a4042801d00320054021866b014e023c03f8096814f14b409c401d80d2000c053866b003a0214028807f011d029e0218069000601d400e85eb010a014404780b901620bcc0b786310e66424c03380c701ce0fe40f880a7047502c604280b9018603840a7801d803a07b419f808e803b01f40428069011e000c058866b003a02e407080b300ce14a437b8d6b01ce44e4179851081cf01d40478051063a0d02070c029005a17cc06a40b380d200747e240b1816644bc18680b0816701a49cd80e10163010c034800300fa01d40428051011e02c466781050166039c40a92d70699039e99184008163000c021808f00fa177404280b105ce0b2c2fe40b180d201f403a8085011e01442c0827b051e0b1c1c4409780fa041404b82c7102a07c41e7409788020b2c639408580ea0214034807501b219bc39980c30a5a481404b86b10316366c0148f48812f48147a483df1b7501de1cc840080d301d40348f57010901a67ab800300ea010c03b8069012e0d04087814b25a5025e020800301ce0144074808e80ef01d4028808f0cd6019c18e80c680d3000c03a8041011e01441708069036618dc03e83c1012e31cc03b8341051e4c242004097811e0b4c08c80b080d301d41708069012e04d2074c2d3016204641df40e7811e45fc02840b180a2023c6ba82d2812f01046578180810b19bc0244077868215c408740758356000c03a866f010a010c028808f00ee01f403fd2f5080209ec31b812880ef023c30481050b02025a01ac035016101d6001807f00ee01d203fc003011e030c092805100fe03a4033831d08020b1c04b801f24ea09d4183870301ce43f40ab8f1f070203aa074c12500fe023c02880e901e6056c91e811682b74a341af868100f903ce0618051080209d48b691f500fa3c4c33f81f90bd6139c6de826d082a056a074c08f024a01fc028910f012e443c03e858100a101fe08d827b011e4bd40284075824a046c021807500a2023c07481f105ce09ec8cb81b300fd03a608d812500a203a4200827b058e3352074c11b024a014418986cb01d20a1c144817500ce4bec2a886df228a1982074c0b107da0fe42a9806680ef1b8403a807706ea199a03bc043023601dc1878307030206140df80e906c204ac15e40758086030c08d808500a2023c2378075093601dc37182f3060203cc0338139842a04e2079c0f302df0a3c1a6831281e70fe494d849c80eb11bc03a814101e6421403340f38006046c0a0846f010a01d4028808f0b1a162c293859f264604e413d8cc5012d0356017826d26de199c26e88a480ff046c03b815502a24e6c03a8085008601fc06a91e911624dbc1bb8667057e03cc7f184dd02220f9c45240d58006046c06a80e1815607aa06ad39b01aa006c7e280e082734c8c200827b02530f0c78940e180ea01dc0a0804300ce3d742cf85d321ee061a06ac085023601dc0aa807f00a2023c06a8f5702ea019a06ac40104f60b1c94686a50cfe) (ReplayFast.packedGroup 6 0xcec026403b800e0c4401d821e800f007c1ae80570006001c101820680770cdc00f92551daa043a00fc00300be00ec028801f044e081c02a82e8803f007c01d8051000e01a401e821e80d3001c07e805e803f017c01d8051003e0a3c07e822880bf00ec02883370532000c68e827a807709c4004803b003e0a2402f805705323ec40f880b4809b01a4047403b810a017c01d801f058e0eb41c282b9045200f6230803d022500ee02f8085205600ea00fc05f003e000c026806d04f640ac103406d803e3474026801f00be0cdc8158262809b000c00f813b000d007e001805f003e0074113801d053209e4046866f0099007e02f81fd011e007c03e8681102a07b43fd9074803f007413c821f04364c1419381c3003e372445f401d8cde007202fc02f08ce00bc06d808501fa088a026c35f072900ee0018278805f000c026806d0076017c017827928be0d0202fc341000e08040048f4b04f100ee026807500e200ec17b8fb108c2017c1314075807601d40178461043d01d603880090076020c10f407180da00ec038807b00e9020e90d820880eb005c03a832680f703ec02640758c9218f41468cd7011d01c600b8075009901b6026800300da043c0388263002e01d607d821e80e301b4001810f0c7a023c01d917e80db013401d800300da01c413c838500ea0a3c28782790c7a024403d40758c7a01d42cf808680e3001c004406d80761182026c06d0c7a023c0268299000609ec7d881f1027e091a036c337007618f404786491536335a026c017001100ee001804d04f6020c1238017053200ec0268083048e0cdc03680710511020e026800304f6022c01780830531022e001804d04f609c4033c337042247b40048298809b000c033802f009a087c08780fb04c6020e31e80b080f70e1475c945f0e4606cc997834080e30fe41a3406d87da07f4931814880cf0134033800324aa043c76a8009043d019e0018017000e013410f8ed524a9013631e80af011d0126020800a808f3ec403b8318808b0bf4231403d87f20e0a01dc2c31f8100e604784f919ad00de16b91f8806b4f7400b402b8c6e0a3200bc00b01923bdc0218265278642441878017005602f40cb867705c64662015d3c30d1e3bdc22e82d9006a2c2200bc265026e4062005c017161211e4120801716120994005927b08f2090c183867109d600ac64680f5113a08bc832402b802e11e400583072172010c08182050055005e00582651e8e19c40218081002e0bfc01b809901160d2c8cc82c102f100de021800b002e0c1c85c826524f619c4275802b0216040c088937920ca00dc1338c8c806f08e41198c8480570c1c85c826524f6485c33884eb019610c49bc81ff0221005e00583072172099493d867109d6010c01b80170056057c01c809f018201ea01cc67109d6002c01b83072172042c7a3833304ca024c8b7807108fa199427090cc806f09940218037007a206c1ed403780860c1c1328f47066a19c409880cb011609348cc400b84ca19c42758043006e07dc9a2803900161bdc03e825b0bd6505434a81430dc60c3c186837106de199c673910702120f8404c88a50075002e01c8037268a010c00582650ce213ac0478045190a46640f6804d10363c5412d833e808b00e401b81f70702099450786e11012322a01cc03708f22c2409790e3035a090c1208c8c806f010c122801b84ca0ddc186830f27861f3426e837b0ce213ac01a803702ba006c04c84b28037027c00d88a4806f09941bb830f27861f3426e837b0ce2050c0b18f3703c6466201ac26506ee0c3c1bd87cd017a022c0b181af1e29002e0c183110c7a001c01b800b0dba019a004c0851eae011c0078009006a00e433a811b008a18f4024808e808b18f40478f57043207ec92282688073002431e808f001e011c1888f570072011402480d704d201b41fc83170d9617f2024c2f5025a0c4412382c319e101161888293069a43ba01cc009006a003c0238311078e02e431e8f57007209fc13191d1043100e60478f5703e2011436582f5007209a2022c08f03e20f1c18b40358012003c0238f57008a0124041863d011e02cc066826303e200d2066c3f9019a07c4172825d0c920d92059c31100ca0d9a041c009023e0112024c1fb04d208c4024811f0525012610c81b728b101167ab80470622003c02280d703f608c413981ef0431011600480471eae0bd402282e525e20d1a022c833008d0026004800f022e3d5c02382d5106500460f184b0801f002402383111eae003c172832305ad003e7ab804700120104007826304c2466c3248308801f0024023800f05020a0c06d400f8c7a02ca004c04706220f3402383190022003c18380471eae07b40f88407011e511c2f282af027a0fb4300804f24320bbc00440119eae011c172826305360c440e683150632466c1f680450d960be417d81ed055e023c03083f10c6e004403e87a522d64554695400f808e003c0248219020e091a024c047001e012404180d31eae09a4922808e81a701a4139408386223d5c08382c3106501260fd81070421003e00780471eae0124041831903da07c404782af07da476c92a883704d1020e03c8049001e011c18c806f83e2023c192869903e2023c037862b0c860b340634049801e011c7ab826304320bd437c80d500f20124340807d2336))) (q (q (ReplayFast.packedGroup 6 0x12202bc19f01320af2017cebf07263b12010c0210312092c0138251047e07ac03d802f003a023c0038ed0804b390c1c98e3e803300b401280191ac500be0178ef11dea0e6c776402f805e3bbc1568eea805f00cc1c98ee88053121416882b5125d00367ab8009005e0034060802d001610fc014802728ba062402b80950156021c01d8091018a094c38b80d1016e038c0ef81cb0035015e006802d003232ea017c0c1005a002c21f80f903123d5c010c02728b900360068019005a00947af80870076089404b8344801b009c0048f57018200b4005843f005251740c48021001a0342010c0c1005a002c21f818901de02f405f8075002a00840148161005e02ba003c007051a0292010cf5701ee03c4060802d004e51740c4800b087d0036042808b00ae092411e81eb005a022c00580ad00ae08f412682510076009ca2e802900f6005400680a7014a0074067905502ce0c2409581f51dfa3ad47468cb51c5237940108f9e815b022c82e80ac801b022c02b803b00520944004802728ba00940c4800d1b9241542ea855702690346013800d0a4603bc8f18186801b134c26a80d1001a146c045809125d10036a2e80190019035e0078ebc801b19bc16e800c815b42f42e8401d814a01840564011803a004206ac01d0775034e00e8164819b007453540cb803a4ea2003c2ab000d032600e834e8157007405540c7803a0b3a062c615000d030e00e81f68173007420140b5803a4412059c01d100d02c600e820e815f007448740ad803a2842053c01d1425029600e8a608147007472640a19e52001a04fc01d1c95026600e93fa812f00749c24095803a4d12049c01d26b9024672e8006811f12bc003408d8e22001a045c729000d021e37f8006810b1bf40034083803a2b02040c01d066d01fe00e8aa680fb0074490407b803a0e7a03cc01d159101de00e8abe80eb00741ce4073803a073a038c01d138d01be00e89c880db00744e24069803a2b1a033c01d1599019600e8a2080bf007450f4059803a288a02bc713000d015600e896e80a700745614051806e24e2026c01d01ea0592024c01d20c5011e0308e02808b3c8c0034043800e007c7ab8f231dc2010618480ff015100de003801d008200dc19b802714720d643238f23164a02a445589890c6a2c8c8da83811e8e299a020c0370082009c00e8007066e0e1c31a91b5164501060038647000e190459240378006001c01b80a91e460d6400e8337008216744d44041803a001c19b86350c8e4bd40968115147628f46d381b50bba4aa40bd88671a5500f600e8337025a28ec1a98a2e80770d6400340378006002400e8337037200ec47d8036807716dc01c803a802f007400b403b800e00741ac8017885e005a01cc01d000e0cdc0dc80e4806f007419b81b9147a26a419d8ed5075e25741d98a0d07020b0413280de806b05348ae402f882232041c88c4e8057007c03040278c82001a00fc64b000d0076987800680374ae428d4017839e083c6c54015802a005c655832f1de1005e1568391195900567768ca906d63ba2008c47710ed003e25382ad26c5002e31a80068013191c003cf570006003c00586990022001c0048279002a023c03982d31c0601f400b827506aa009c31b8258802f003c0058699011e00440048279021e01cc1698e0300fa0e34739859f0c6e025c8c28038802b000c00782790016001c050866d014e09d2008c183001f004400a801b044e001c00b8327001e082403b801d03da46f404081b702f5006e0038041002e003c00d80a927b24744118401b801e001c004804100161a641328671003e072406e86f90e3e1c840a6838100ca006c278912b1611007e00380090082030a008c2710012004400ec015043e003c8d682088023005400b832700160c4417886430021005e03c8006802b003c18880a51f81004615a8016801f002c003800f00a6010c00a83270436087c00e81fd2346004404a857119a617040b3859f031e076c3218058803b003c0218015043e001c02983270016023c00e822900224aa403e802b0b82167c00f85a108de0ec200fc3f90f7d00760078043002a087c00382df20ea07b497f4015801e04ec8a8800f000e0b7c00580530ce2406412f91c304aa0db40a0818103663474054829515aa066a007c007001e214400a40178c56031c0054015802a003c003866d0142347400580a704d1005600a800b010a087c1138327056a01fc03792fe802b190c0074011864e13c4114400f818a005404781f1044e3474131400b801605ac003400b801e002402481170016007401a81ed000600dc200400f83e6088c0018d1d0801002e00181f3050e00f42004007805e001c233800f003e00bc00382d51f82002c111400f805e007c003846705aa3f040048222800f003c0088007003e019a008c0070622007c00782c3005e3f040058298801f007c0038011001e005c023400f803e00440038fb10076041c8d683190392003c10440118076007c00381ed002200240f68311008a47b490d822707da0abc1784045841240ac13f4011800e007c00b8671015a001c00b803b002204748d791ed24321b3411483ed0d6e028a008c0070076047433891af2432011436683ed055e023c03084f30a120042022c11d002e007c18881e9008900ee01d8007003e4954017800b04c6) (ReplayFast.packedGroup 6 0x14008800d004e005c00c928d001e47d400340199eae009c007808125da017a00ac01f00220c247ab8009002e009c0078015164a28f491e8063131900567ab80810002009c0078005002745b451c40118016004c7ab8011003e009c004830913d227b470180332551004e7ab8011003e0c2412b40118012002c013800f003a00444d7801b22da27fa008c00b001e004c0088a05003200347b940139eae005c00f80d9035100467ab8013002200540008027003a005c00f802101b2106a010ceb5196a3a3473882c7053a075488b87771f1a380c10e401d803a0d04045800900de002c03892a9232245aa00ecf57004e01b4040802b1eae02042b8802719ae01b200cc2a3070e01ba006c01f001e00643408009004e0a8c52a801d00c24c146398a4f001a258a00ecf5714790066001801d00321a04004806e803b007c00c80030d0200247ab89ed061200741a08035041a493200ecf5713da006c4bd806113c2180c0d3401b804e002450040198d0e1a043448021003a0e1c00c805b00350076011801d003e0096030830922e1008e7ab8080804348f400ec027025a1a04004807880373be41d783ad031a022200cc2f5070e1bdc194400184a2000200bc08d000100561268000802709240004011847a0002007c03b000100360458062800f01ac4b040058bba4aa470184e707da34ac21381888003007c00280c5004e002c7ab80070002003c0404001800e00140628f57004e000c00480010086146c005800d068202a45a092f500c217fc4cd921903da23c4195400d801a001c0028f57004e002c0088b2304ae00e497a893701fa262c05d8a7e801b001c7ab8005018a002c0048b4700ce0044594400780024aa40038005018a3d5c00480270002010c28d800d0006004c0088341168616044ce88bf002d004e02889ed164a16044c6822b013609145404011801a0a340dd8e42800f00140628f5700120004021851b004e003400180812552014c03c806f051a16047218055117e02c2002c001004e002c00280071eae011404092a9001f020c0b98068800f00040218009000e011406a40078002010c013800b00123d5c0229011000e11646e1812b0049001e04787170012000402180450a3640440428f57001a009c005801b001e030426884d506360ec48f5856100264b9400881f5000e005412780d6800f001c00e805c80231b8c00880190045003e0008043001a00247ec800f0041006e26988f30035009604285071e7a15a2010cebd1d420eac71e4005800a0004021800b0012011406a8f57004200940148b47051a2ca2014c0010086002402280d5001a00140108f57004a0e1c71d851b004e000c01480a913da2c942dd90ef0b023b1c0f6898d233e3cf2014c005004200240228001008603540128003051a04b41a04025870e3b12010cf570012009c0058a5514b2011c51e4005808a002402c8001008603547ab800900a60004021851b0016019c0138079000601bc00680810b020a3403093c700aa3b142a2807d004a0332000c027001600240148f57003e01140008005004202a4016804700ed00b61c380471495008600f82b505a200240058029008a00040028f57001a009c001802100fe016403c806f010203342c0828d00c24f1c2a2805500fa0096294815920c1008600f82b5001200a40008f57004e0e1c52a81731479001601880c9056a0e1c52c4001808a000c00f802909ce00340058009004a0084018800518ea2d1c0008a4c800b00240058029003e139c04a80c3006e40a4016803f049e092c0179211000a37bc1c98e8f1d465224730402f8016007c01480c300f6023c38b8085009100960478717003e0214014800b008200bc03d80c3004a0126479843f07ca0f8c09940258012002c01480c3205200dc022801f001a009c3598025072636fc5a1402f811e1c5c00f800b0012012401788f3087e0f94660404980820114273800d004e002402484e109be39244278b428093007c0174041803e01241688f57008a010404787170052139c006800b001231d4061803720520094479901f09622bf43cc828d1da1009635985bf004901267ab801f008a0104004802900060d04029812d149d010615a8047015100de03d80ab057500c603382b5010500a6013800b003e024438b84e71eae20a401483ed28ba106c01b802d00920304018804f202a01341508ed68063002c00f84e7004e00240488717105200340148f5728ba106c01b802d09760304024848d07da03140018187096a005c4798c7f056a013476b8031056500de02580a11b2d00a60068f57003e002404880c509ce000c02b80a104261a34014809d00823c1401b405780ae00cc1508ca080af3b441b48ca6801b00340228092809b3b2c2118ca280930e4c1c58ca680430d0415a8a04801b007c00580091eae0214022808f23c601cc38b80a300860084414800d047e00b60168ca706d20e2c768901f1dad00b601982a10726328480f8ca2801b032c00f8049013e034c006801f008200b2024c34906860c1c059402d80e6007c013804d013e034c1298ca7028a0da419c4021803e002402291e30086032c039800b018e3d5c0208021045a02d40244021805a10fc0104049809201cc0b48057007e3b147108ee71bbe3e8415381950202130c0a3827706c60e5c05c4049812a)) (q (ReplayFast.packedGroup 2 0x28f42ee8061102231cc518806b12c500160008009002e009c0088007000a01e491e806b00a9001e7ab801100020054004801f004e001c5928b0b0232044c2a540079eae000400485dd000a0204408807e800b00348fa4001802200040028f570102007c013800f0c1200f40094005802a4c0c00840018002) (q (ReplayFast.packedGroup 1 0x44000800925da294a004c0250021001e7ab8a3a800b002c7ab801701020004008809125da0192000cf57004e003c0088017003e0024000800514aa) (ReplayFast.packedGroup 0 0x3e000c013800b001200040028011001e04b40034009801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29520 : (runProg 6 (evenMask 217) (s29520,get4 s29520 0) p29520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h63 h64 h74 h84 h94 h107 h108 h110 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4203,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z899,Z5405,Z899,Z899⟩,⟨Z1736,Z6426,Z1736,Z1736⟩,⟨(R u116 Z2589 116),Z7308,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z247,Z4422,Z247,Z247⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5548,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1903 117),Z6761,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u63 Z2830 63),(R Z7592 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4937,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5725,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,Z6929,Z2058,Z2058⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7808 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5260,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1553,(R Z6062 u28 28),Z1553,Z1553⟩,⟨(R Z2263 u43 43),(R Z7060 u74 74),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4256,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,Z5438,Z943,Z943⟩,⟨Z1762,Z6530,Z1762,Z1762⟩,⟨Z2656,(R (R Z7358 u28 28) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z296,Z4482,Z296,Z296⟩,⟨(R u7 Z1139 7),Z5596,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,(R Z6840 u28 28),Z1951,Z1951⟩,⟨(R (R (R Z2901 u52 52) u54 54) u184 184),(R Z7689 u28 28),(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R (R Z2901 u52 52) u54 54) u184 184)⟩⟩,⟨⟨Z465,Z4988,Z465,Z465⟩,⟨(R (R Z1340 u74 74) u94 94),Z5772,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2080,Z6973,Z2080,Z2080⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1602 u127 127),(R Z6138 u74 74),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u63 Z2404 63),(R (R Z7097 u28 28) u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4306,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),Z5481,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1818,Z6654,Z1818,Z1818⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7447 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4581,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,Z5633,Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z6882,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2928,(R Z7735 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z599,Z5033,Z599,Z599⟩,⟨Z1386,Z5838,Z1386,Z1386⟩,⟨Z2145,(R Z7000 u28 28),Z2145,Z2145⟩,Z3326⟩,⟨⟨Z794,Z5344,Z794,Z794⟩,⟨Z1651,Z6246,Z1651,Z1651⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7158 u74 74),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4359,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5511,Z1054,Z1054⟩,⟨Z1851,(R Z6734 u74 74),Z1851,Z1851⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7524 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4668,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z5670,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2022 71),(R Z6900 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z646,Z5216,Z646,Z646⟩,⟨(R Z1443 u76 76),Z5986,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R u107 Z2236 107) u108 108),Z7035,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3386⟩,⟨⟨(R u65 Z847 65),Z5370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z6358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),Z7265,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4216,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),Z5415,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,Z6446,Z1744,Z1744⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z270,Z4440,Z270,Z270⟩,⟨Z1112,Z5564,Z1112,Z1112⟩,⟨(R u117 Z1914 117),(R Z6775 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u63 Z2843 63),Z7597,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4947,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5738,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z6936 u28 28),Z2067,Z2067⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7845 u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨(R u63 Z1562 63),Z6082,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7070 u74 74),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4266,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z5448,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1771,(R Z6550 u28 28),Z1771,Z1771⟩,⟨(R u116 Z2695 116),(R Z7373 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4505,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),Z5606,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1960,Z6848,Z1960,Z1960⟩,⟨Z2908,(R (R Z7693 u28 28) u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u107 Z538 107),Z4996,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5780,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u57 Z2089 57),(R Z6982 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z745 71),Z5317,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z6154 u74 74) u108 108),Z1606,Z1606⟩,⟨Z2429,(R Z7115 u74 74),Z2429,Z2429⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5486,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,(R Z6690 u108 108),Z1823,Z1823⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7456,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4623,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1198,Z5640,Z1198,Z1198⟩,⟨(R u7 Z1993 7),(R Z6887 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z7740 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨Z1391,Z5845,Z1391,Z1391⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7005 u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3352⟩,⟨⟨Z804,Z5349,Z804,Z804⟩,⟨(R Z1655 u94 94),Z6294,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2488,(R (R Z7169 u74 74) u108 108),Z2488,Z2488⟩,Z4055⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4371,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u117 Z1062 117),Z5516,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u116 Z1860 116),(R Z6741 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7528 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4687,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z5687,Z1224,Z1224⟩,⟨Z2032,Z6917,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7769,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,Z5235,Z652,Z652⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6002,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7040 u74 74),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3425⟩,⟨⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),(R Z7274 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4228,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,Z5425,Z908,Z908⟩,⟨Z1753,Z6466,Z1753,Z1753⟩,⟨(R (R Z2635 u52 52) u179 179),Z7338,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨Z288,Z4451,Z288,Z288⟩,⟨(R Z1124 u94 94),Z5575,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1928,Z6786,Z1928,Z1928⟩,⟨(R u117 Z2855 117),(R Z7646 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z446,Z4953,Z446,Z446⟩,⟨Z1288,Z5750,Z1288,Z1288⟩,⟨Z2071,(R Z6949 u28 28),Z2071,Z2071⟩,(R u116 Z3115 116)⟩,⟨⟨(R u7 Z714 7),Z5285,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,(R Z6102 u74 74),Z1581,Z1581⟩,⟨Z2336,(R Z7077 u74 74),Z2336,Z2336⟩,Z3546⟩⟩,⟨⟨⟨Z35,Z4275,Z35,Z35⟩,⟨(R u84 Z998 84),Z5461,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1790 u43 43),(R Z6586 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7413 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4531,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u110 110),Z6856,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2912,Z7699,Z2912,Z2912⟩⟩,⟨⟨(R u12 Z550 12),Z5010,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1372,Z5818,Z1372,Z1372⟩,⟨(R u121 Z2117 121),Z6989,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z751 71),Z5324,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6182,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2438 107),(R (R Z7129 u28 28) u74 74),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5492,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,Z6716,Z1831,Z1831⟩,⟨(R u117 Z2748 117),Z7482,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4639,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u20 20),Z5650,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z6891 u28 28) u74 74),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R (R Z7744 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z628,Z5196,Z628,Z628⟩,⟨(R u84 Z1422 84),Z5860,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7019,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3372⟩,⟨⟨(R Z809 u76 76),Z5355,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1663 1),Z6318,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7198 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4391,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5525,Z1076,Z1076⟩,⟨Z1893,(R Z6747 u74 74),Z1893,Z1893⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7542 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4702,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z5693,Z1232,Z1232⟩,⟨Z2044,Z6921,Z2044,Z2044⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7778 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z663,Z5245,Z663,Z663⟩,⟨Z1485,Z6018,Z1485,Z1485⟩,⟨(R u12 Z2255 12),(R Z7045 u74 74),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3445⟩,⟨⟨Z882,Z5391,Z882,Z882⟩,⟨Z1720,Z6390,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7293,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5433,Z917,Z917⟩,⟨Z1758,Z6506,Z1758,Z1758⟩,⟨(R u116 Z2646 116),Z7350,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z292,Z4463,Z292,Z292⟩,⟨Z1129,Z5588,Z1129,Z1129⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z6814 u108 108),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,⟨Z2878,Z7655,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z456 12),Z4966,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2076,Z6965,Z2076,Z2076⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,(R Z6122 u74 74),Z1590,Z1590⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7085 u28 28) u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4287,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5467,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 Z1799 107),Z6618,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2703 116),(R Z7440 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4548,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u110 110),(R Z6865 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2920,(R Z7727 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u12 Z557 12),Z5018,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1377,Z5825,Z1377,Z1377⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6995 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3319⟩,⟨⟨Z774,Z5333,Z774,Z774⟩,⟨Z1640,Z6222,Z1640,Z1640⟩,⟨Z2459,(R (R Z7134 u28 28) u74 74),Z2459,Z2459⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4343,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),Z5500,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1845,(R Z6727 u108 108),Z1845,Z1845⟩,⟨(R u117 Z2757 117),(R Z7502 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z5665,Z1212,Z1212⟩,⟨(R u71 Z2016 71),(R Z6895 u74 74),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z635,Z5208,Z635,Z635⟩,⟨(R u84 Z1429 84),Z5962,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2230 107),(R Z7027 u108 108),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3380⟩,⟨⟨(R u1 Z823 1),Z5360,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z6334 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7223 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z4074⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4411,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5540,Z1088,Z1088⟩,⟨(R Z1897 u53 53),Z6756,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2815 126),(R Z7588 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4723,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),Z5705,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,Z6925,Z2052,Z2052⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7791 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5252,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6046,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2259,(R Z7054 u74 74),Z2259,Z2259⟩,Z3489⟩,⟨⟨(R u84 Z891 84),Z5398,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1729,(R Z6410 u28 28),Z1729,Z1729⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7299,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4205,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5406,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1739,Z6430,Z1739,Z1739⟩,⟨(R u116 Z2598 116),Z7309,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z267,Z4427,Z267,Z267⟩,⟨Z1103,Z5549,Z1103,Z1103⟩,⟨(R u117 Z1905 117),Z6763,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2832,(R (R Z7593 u28 28) u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z424 65),Z4940,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5729,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,Z6931,Z2059,Z2059⟩,⟨(R u121 Z3059 121),(R Z7812 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5266,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1554,Z6070,Z1554,Z1554⟩,⟨Z2295,(R Z7061 u74 74),Z2295,Z2295⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4259,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z944 84),Z5440,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1763,(R Z6538 u28 28),Z1763,Z1763⟩,⟨Z2658,Z7364,Z2658,Z2658⟩⟩,⟨⟨Z297,Z4487,Z297,Z297⟩,⟨(R u7 Z1141 7),Z5598,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1954,(R Z6841 u28 28),Z1954,Z1954⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7690 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u12 Z499 12),Z4989,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨Z2081,Z6976,Z2081,Z2081⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z739 71),Z5305,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1603 u127 127),(R Z6142 u74 74),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u63 Z2415 63),(R Z7107 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4307,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z5482,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1819,(R Z6658 u108 108),Z1819,Z1819⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7449 u28 28) u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4582,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1191,Z5635,Z1191,Z1191⟩,⟨(R u7 Z1987 7),(R Z6884 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z7736 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z609,Z5034,Z609,Z609⟩,⟨Z1388,Z5840,Z1388,Z1388⟩,⟨Z2151,Z7001,Z2151,Z2151⟩,Z3327⟩,⟨⟨Z798,Z5345,Z798,Z798⟩,⟨Z1652,Z6270,Z1652,Z1652⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7163 u74 74) u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4362,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),Z5513,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 Z1854 116),(R Z6735 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7525 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4675,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z5681,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2023 71),Z6901,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7760 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z647,Z5219,Z647,Z647⟩,⟨Z1447,(R Z5990 u28 28),Z1447,Z1447⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z7037 u74 74),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3388⟩,⟨⟨(R u65 Z849 65),Z5371,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),(R Z6362 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2521 57),Z7267,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4223,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z5419,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1746,Z6450,Z1746,Z1746⟩,⟨Z2626,Z7332,Z2626,Z2626⟩⟩,⟨⟨Z285,Z4443,Z285,Z285⟩,⟨Z1118,Z5566,Z1118,Z1118⟩,⟨Z1919,Z6776,Z1919,Z1919⟩,⟨(R Z2848 u53 53),(R Z7601 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4949,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5740,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,Z6938,Z2068,Z2068⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1563 63),(R Z6086 u108 108),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7072 u28 28) u74 74),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4271,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z5451,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1787 u43 43),(R (R Z6554 u28 28) u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7388 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z307 7),Z4506,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1149 7),Z5610,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1962,Z6849,Z1962,Z1962⟩,⟨(R u116 Z2909 116),(R Z7694 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R Z540 u76 76),Z5000,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5781,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2100 57),Z6983,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z746 71),Z5319,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1614,(R Z6158 u74 74),Z1614,Z1614⟩,⟨Z2431,(R (R Z7118 u28 28) u74 74),Z2431,Z2431⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5488,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,(R Z6698 u108 108),Z1825,Z1825⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7457 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4624,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1202,Z5641,Z1202,Z1202⟩,⟨(R u7 Z1995 7),(R Z6888 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7741 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z624,Z5045,Z624,Z624⟩,⟨Z1392,Z5850,Z1392,Z1392⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7006,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3353⟩,⟨⟨(R Z805 u76 76),Z5350,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1656 u94 94),Z6298,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2489,Z7176,Z2489,Z2489⟩,Z4056⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4374,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1064 117),Z5518,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u116 Z1863 116),(R Z6743 u74 74),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7530 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4688,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5688,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,Z6918,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7771,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,Z5237,Z653,Z653⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6006,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2241 107),(R Z7041 u74 74),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3427⟩,⟨⟨Z859,Z5377,Z859,Z859⟩,⟨Z1706,Z6378,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7283 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4231,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5426,Z909,Z909⟩,⟨Z1755,(R Z6478 u108 108),Z1755,Z1755⟩,⟨(R u116 Z2642 116),(R Z7339 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,Z4458,Z289,Z289⟩,⟨(R Z1126 u94 94),Z5579,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,Z6788,Z1931,Z1931⟩,⟨(R u117 Z2863 117),(R Z7647 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z452 12),Z4956,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2072,Z6950,Z2072,Z2072⟩,(R Z3120 u108 108)⟩,⟨⟨(R u7 Z716 7),Z5286,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R Z6110 u74 74),Z1582,Z1582⟩,⟨Z2339,(R (R Z7078 u74 74) u108 108),Z2339,Z2339⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5462,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1791 u43 43),Z6602,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2700 116),(R Z7424 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4535,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1972 u110 110),Z6858,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2913,(R Z7701 u108 108),Z2913,Z2913⟩⟩,⟨⟨(R u12 Z551 12),Z5013,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1373,Z5820,Z1373,Z1373⟩,⟨(R u121 Z2119 121),(R Z6992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3315 u127 127)⟩,⟨⟨Z758,Z5325,Z758,Z758⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6194 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2440 107),(R (R Z7131 u28 28) u74 74),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3691⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4339,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u84 Z1017 84),Z5494,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z6719,Z1833,Z1833⟩,⟨(R u117 Z2749 117),(R Z7483 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4643,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1208 u20 20),Z5658,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2010 71),(R Z6892 u74 74),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R Z7745 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z629,Z5200,Z629,Z629⟩,⟨Z1424,Z5866,Z1424,Z1424⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7023 u108 108),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,Z3373⟩,⟨⟨(R Z810 u76 76),Z5356,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1666 1),Z6322,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2502 u108 108) u110 110),Z7199,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4396,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5526,Z1077,Z1077⟩,⟨(R Z1894 u53 53),Z6749,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2809 126),(R Z7553 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4703,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5695,Z1235,Z1235⟩,⟨Z2045,(R Z6922 u28 28),Z2045,Z2045⟩,⟨(R u57 Z3020 57),(R Z7783 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5247,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1487,Z6026,Z1487,Z1487⟩,⟨Z2256,(R Z7046 u74 74),Z2256,Z2256⟩,Z3446⟩,⟨⟨Z884,Z5392,Z884,Z884⟩,⟨Z1723,Z6398,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7295,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5435,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1759,Z6510,Z1759,Z1759⟩,⟨(R u116 Z2647 116),(R Z7355 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z293,Z4471,Z293,Z293⟩,⟨(R u7 Z1132 7),Z5591,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6815,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2888,Z7657,Z2888,Z2888⟩⟩,⟨⟨Z457,Z4971,Z457,Z457⟩,⟨(R Z1336 u94 94),Z5768,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2077,Z6968,Z2077,Z2077⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z723 7),Z5293,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,(R Z6126 u74 74),Z1591,Z1591⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7086 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4295,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5468,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u107 Z1805 107),Z6626,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2704 116),(R Z7444 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4560,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5629,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z6870 u108 108),Z1977,Z1977⟩,⟨(R u116 Z2921 116),(R Z7729 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u12 Z559 12),Z5019,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1378,Z5826,Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z6996 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u12 Z777 12),Z5338,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1641,Z6230,Z1641,Z1641⟩,⟨Z2461,(R (R Z7136 u28 28) u74 74),Z2461,Z2461⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4344,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),Z5501,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u116 Z1847 116),(R Z6731 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2758 117),Z7503,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5666,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2018 71),(R Z6896 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z7754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z638,Z5210,Z638,Z638⟩,⟨(R u84 Z1431 84),Z5970,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2233 107),Z7028,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨(R u1 Z828 1),Z5361,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),Z6346,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z7244 u108 108),Z2507,Z2507⟩,Z4075⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4414,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5544,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1899,Z6757,Z1899,Z1899⟩,⟨(R u126 Z2816 126),(R Z7589 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z386,Z4724,Z386,Z386⟩,⟨(R u57 Z1245 57),Z5712,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,Z6926,Z2053,Z2053⟩,⟨(R u57 Z3033 57),Z7798,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5253,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6050,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u12 Z2260 12),(R Z7056 u74 74),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3498⟩,⟨⟨(R u84 Z892 84),Z5400,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1732,Z6414,Z1732,Z1732⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7300,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5409,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1740,(R Z6434 u108 108),Z1740,Z1740⟩,⟨(R u116 Z2602 116),Z7312,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z268,Z4431,Z268,Z268⟩,⟨Z1105,Z5560,Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z6764,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u63 Z2834 63),(R Z7594 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4944,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5730,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,Z6932,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7823 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5269,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u63 Z1557 63),Z6074,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2310,(R Z7063 u74 74),Z2310,Z2310⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4260,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),Z5441,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1764,(R Z6542 u28 28),Z1764,Z1764⟩,⟨Z2665,Z7365,Z2665,Z2665⟩⟩,⟨⟨Z298,Z4494,Z298,Z298⟩,⟨(R u7 Z1143 7),Z5600,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1956,(R Z6843 u28 28),Z1956,Z1956⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7691 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z519 u43 43),Z4992,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1352,Z5776,Z1352,Z1352⟩,⟨Z2082,(R Z6978 u108 108),Z2082,Z2082⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z740 71),Z5310,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),(R Z6146 u74 74),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2423 u43 43),(R (R Z7108 u28 28) u74 74),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4308,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5483,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,Z6670,Z1820,Z1820⟩,⟨(R u116 Z2709 116),(R Z7450 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4583,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,Z5636,Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R Z6885 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z615,Z5037,Z615,Z615⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7003,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3328⟩,⟨⟨Z799,Z5346,Z799,Z799⟩,⟨(R Z1653 u94 94),Z6274,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7164 u74 74),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4363,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),Z5514,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u116 Z1856 116),(R (R Z6738 u28 28) u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7526 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4683,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z5684,Z1222,Z1222⟩,⟨Z2024,Z6911,Z2024,Z2024⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7763 u28 28) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z649,Z5220,Z649,Z649⟩,⟨Z1461,Z5994,Z1461,Z1461⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7038 u74 74),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3390⟩,⟨⟨(R u65 Z851 65),Z5374,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6366,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7268 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z5421,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1749,(R Z6454 u28 28),Z1749,Z1749⟩,⟨Z2632,Z7334,Z2632,Z2632⟩⟩,⟨⟨Z286,Z4447,Z286,Z286⟩,⟨Z1121,Z5567,Z1121,Z1121⟩,⟨Z1924,(R Z6783 u28 28),Z1924,Z1924⟩,⟨(R u117 Z2852 117),(R Z7608 u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z436 u74 74),Z4950,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1279 121),Z5741,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,Z6939,Z2069,Z2069⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z710 7),Z5274,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1566 63),Z6090,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7074 u74 74),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z5452,Z969,Z969⟩,⟨Z1788,(R Z6566 u28 28),Z1788,Z1788⟩,⟨(R u116 Z2697 116),Z7389,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4508,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),Z5611,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,(R Z6852 u108 108),Z1963,Z1963⟩,⟨(R u116 Z2910 116),(R Z7696 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u12 Z547 12),Z5005,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1368,Z5786,Z1368,Z1368⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6987,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z748 71),Z5320,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6166 u74 74),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2432 107),(R Z7119 u74 74),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5489,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1827,(R Z6713 u74 74),Z1827,Z1827⟩,⟨(R u116 Z2713 116),Z7458,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4628,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1203 u20 20),Z5644,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6889 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7742 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z5049,Z625,Z625⟩,⟨Z1393,Z5854,Z1393,Z1393⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7012 u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3357⟩,⟨⟨(R Z806 u76 76),Z5352,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1658 u94 94),Z6306,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2490,(R Z7192 u28 28),Z2490,Z2490⟩,Z4058⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4379,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u117 Z1067 117),Z5519,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1866 u108 108),(R (R Z6744 u74 74) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7531,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4699,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z5690,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2041,Z6919,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7772 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6010,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2253,(R (R Z7043 u28 28) u74 74),Z2253,Z2253⟩,Z3441⟩,⟨⟨Z864,Z5379,Z864,Z864⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨(R u121 Z2547 121),(R Z7287 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4235,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,Z5429,Z910,Z910⟩,⟨Z1756,(R Z6494 u28 28),Z1756,Z1756⟩,⟨(R u116 Z2643 116),Z7340,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z290,Z4459,Z290,Z290⟩,⟨(R Z1127 u94 94),Z5584,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1937,(R Z6789 u108 108),Z1937,Z1937⟩,⟨(R u117 Z2864 117),(R Z7649 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z453 12),Z4958,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5763,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2073,(R Z6955 u108 108),Z2073,Z2073⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z719 7),Z5287,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1584,(R Z6114 u74 74),Z1584,Z1584⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7083 u74 74),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4283,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5465,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u107 Z1793 107),Z6610,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7425,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4543,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z5625,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u110 110),(R Z6859 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2914,(R Z7708 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u12 Z553 12),Z5015,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1374,Z5821,Z1374,Z1374⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3317⟩,⟨⟨(R u12 Z770 12),Z5328,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1637,Z6202,Z1637,Z1637⟩,⟨(R Z2451 u127 127),(R (R Z7132 u28 28) u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩⟩,⟨⟨⟨Z88,Z4340,Z88,Z88⟩,⟨Z1023,Z5496,Z1023,Z1023⟩,⟨Z1836,(R Z6721 u28 28),Z1836,Z1836⟩,⟨(R u117 Z2752 117),(R Z7485 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1209 84),Z5660,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2012 71),(R Z6893 u74 74),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7749 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z631,Z5201,Z631,Z631⟩,⟨(R u84 Z1425 84),Z5954,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2226 107),Z7024,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3375⟩,⟨⟨(R u1 Z814 1),Z5357,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z6326,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7211 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z4068⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4402,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5529,Z1079,Z1079⟩,⟨(R Z1895 u53 53),Z6751,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u126 Z2812 126),(R Z7568 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4704,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5696,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,Z6923,Z2047,Z2047⟩,⟨(R u57 Z3022 57),(R Z7787 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5248,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1490,(R Z6030 u74 74),Z1490,Z1490⟩,⟨(R u12 Z2257 12),(R (R Z7049 u74 74) u108 108),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3449⟩,⟨⟨(R Z885 u20 20),Z5394,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1724,Z6402,Z1724,Z1724⟩,⟨Z2560,Z7296,Z2560,Z2560⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4247,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z5436,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1760,Z6514,Z1760,Z1760⟩,⟨(R u116 Z2649 116),(R Z7356 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z294,Z4474,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5592,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6829 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7663 u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,Z4977,Z459,Z459⟩,⟨(R (R Z1337 u74 74) u94 94),Z5769,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2078,Z6971,Z2078,Z2078⟩,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z725 7),Z5295,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,(R (R Z6130 u28 28) u74 74),Z1600,Z1600⟩,⟨(R Z2347 u125 125),(R (R Z7091 u74 74) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4303,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5470,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u107 Z1808 107),Z6634,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7445 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4562,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5630,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R Z6874 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2923 116),(R Z7733 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u12 Z561 12),Z5029,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1381,Z5830,Z1381,Z1381⟩,⟨(R u121 Z2128 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3323⟩,⟨⟨Z787,Z5340,Z787,Z787⟩,⟨Z1642,Z6238,Z1642,Z1642⟩,⟨Z2463,(R (R Z7148 u74 74) u108 108),Z2463,Z2463⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z5506,Z1051,Z1051⟩,⟨Z1848,(R Z6732 u74 74),Z1848,Z1848⟩,⟨(R u117 Z2761 117),Z7513,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z5667,Z1217,Z1217⟩,⟨(R u71 Z2019 71),(R (R Z6897 u74 74) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z641,Z5212,Z641,Z641⟩,⟨(R u84 Z1435 84),Z5974,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2234 107),Z7030,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3384⟩,⟨⟨(R u65 Z843 65),Z5363,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6350,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z7248 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4415,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5545,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u117 Z1900 117),Z6759,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2818 126),(R Z7590 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z387,Z4929,Z387,Z387⟩,⟨(R u57 Z1248 57),Z5714,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z6927,Z2055,Z2055⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7799 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z680,Z5255,Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z6054,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u12 Z2261 12),(R Z7057 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3500⟩,⟨⟨(R u84 Z894 84),Z5401,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1734,Z6418,Z1734,Z1734⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7301,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4215,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),Z5410,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1743,Z6438,Z1743,Z1743⟩,⟨Z2611,Z7320,Z2611,Z2611⟩⟩,⟨⟨Z269,Z4439,Z269,Z269⟩,⟨Z1108,Z5563,Z1108,Z1108⟩,⟨(R u117 Z1911 117),(R Z6769 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u63 Z2842 63),(R Z7596 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5736,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,Z6934,Z2064,Z2064⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7833 u108 108),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5270,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u63 Z1560 63),Z6078,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7068 u74 74),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4263,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z947 84),Z5444,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,(R Z6546 u28 28),Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z7372,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4495,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),Z5605,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R (R Z6844 u28 28) u108 108),Z1957,Z1957⟩,⟨(R u116 Z2905 116),(R Z7692 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u107 Z535 107),Z4995,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1358,Z5777,Z1358,Z1358⟩,⟨Z2083,Z6979,Z2083,Z2083⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z742 71),Z5315,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1605 u127 127),(R Z6150 u74 74),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u107 Z2428 107),(R Z7109 u74 74),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4315,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),Z5485,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,(R Z6674 u108 108),Z1822,Z1822⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7455,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5638,Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R Z6886 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R Z7738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z5039,Z620,Z620⟩,⟨Z1390,Z5844,Z1390,Z1390⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7004,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3351⟩,⟨⟨Z800,Z5347,Z800,Z800⟩,⟨(R Z1654 u94 94),Z6282,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z7167 u74 74) u108 108),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4364,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1060,Z5515,Z1060,Z1060⟩,⟨Z1857,(R Z6740 u74 74),Z1857,Z1857⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7527 u28 28) u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4686,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1223,Z5685,Z1223,Z1223⟩,⟨Z2030,(R Z6913 u108 108),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7765 u28 28) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z651,Z5233,Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5998,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7039 u74 74),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3413⟩,⟨⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z6370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z7273,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4227,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z5424,Z907,Z907⟩,⟨Z1751,Z6462,Z1751,Z1751⟩,⟨(R (R Z2634 u52 52) u179 179),Z7337,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨Z287,Z4450,Z287,Z287⟩,⟨(R Z1123 u94 94),Z5570,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1925,Z6785,Z1925,Z1925⟩,⟨(R u117 Z2854 117),(R Z7645 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u12 Z443 12),Z4952,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 Z1280 121),Z5745,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,Z6945,Z2070,Z2070⟩,(R u116 Z3102 116)⟩,⟨⟨(R u7 Z713 7),Z5275,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,Z6098,Z1580,Z1580⟩,⟨Z2334,(R Z7075 u74 74),Z2334,Z2334⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4274,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),Z5454,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1789 u43 43),Z6582,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2698 116),Z7396,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4527,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5612,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z6853,Z1969,Z1969⟩,⟨(R u116 Z2911 116),Z7697,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u12 Z548 12),Z5009,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1370,Z5817,Z1370,Z1370⟩,⟨(R u121 Z2115 121),(R Z6988 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z749 71),Z5321,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6174,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u107 Z2434 107),(R (R Z7128 u28 28) u74 74),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4328,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5491,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1829,Z6715,Z1829,Z1829⟩,⟨(R u117 Z2746 117),(R Z7479 u108 108),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4631,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u20 20),Z5645,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6890 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7743 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z626,Z5054,Z626,Z626⟩,⟨Z1421,Z5855,Z1421,Z1421⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z7016,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,Z3359⟩,⟨⟨(R Z807 u76 76),Z5353,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1659,(R Z6310 u28 28),Z1659,Z1659⟩,⟨Z2500,Z7197,Z2500,Z2500⟩,Z4060⟩⟩,⟨⟨⟨Z194,Z4383,Z194,Z194⟩,⟨Z1070,Z5522,Z1070,Z1070⟩,⟨Z1871,(R Z6745 u74 74),Z1871,Z1871⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7535 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4701,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,Z5691,Z1228,Z1228⟩,⟨Z2042,Z6920,Z2042,Z2042⟩,⟨Z3018,Z7777,Z3018,Z3018⟩⟩,⟨⟨Z657,Z5244,Z657,Z657⟩,⟨Z1484,(R Z6014 u108 108),Z1484,Z1484⟩,⟨Z2254,(R Z7044 u74 74),Z2254,Z2254⟩,Z3443⟩,⟨⟨Z873,Z5380,Z873,Z873⟩,⟨Z1718,(R Z6386 u108 108),Z1718,Z1718⟩,⟨(R u121 Z2548 121),(R Z7289 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4243,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5431,Z915,Z915⟩,⟨Z1757,Z6502,Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z7348,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z291,Z4462,Z291,Z291⟩,⟨(R Z1128 u94 94),Z5587,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6808 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2876 u127 127),Z7654,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u12 Z454 12),Z4964,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5765,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2074,(R Z6961 u28 28),Z2074,Z2074⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z720 7),Z5289,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1585,(R Z6118 u74 74),Z1585,Z1585⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7084 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4284,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5466,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z1796 107),(R Z6614 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7431,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4547,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z5626,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u110 110),Z6864,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2916 116),(R Z7723 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u12 Z555 12),Z5016,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1375,Z5823,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6994 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3318⟩,⟨⟨(R u12 Z771 12),Z5332,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1638,(R Z6218 u108 108),Z1638,Z1638⟩,⟨Z2454,(R (R (R Z7133 u28 28) u74 74) u108 108),Z2454,Z2454⟩,Z3726⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4342,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5497,Z1044,Z1044⟩,⟨(R (R Z1839 u52 52) u164 164),Z6725,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u117 Z2755 117),(R Z7491 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z334,Z4651,Z334,Z334⟩,⟨Z1210,Z5661,Z1210,Z1210⟩,⟨(R u71 Z2013 71),(R Z6894 u74 74),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z632,Z5206,Z632,Z632⟩,⟨Z1427,(R Z5958 u74 74),Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z7026,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3378⟩,⟨⟨(R u1 Z817 1),Z5358,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z6330,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2504 u110 110),(R Z7217 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4403,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z5530,Z1082,Z1082⟩,⟨(R Z1896 u53 53),(R Z6754 u28 28),(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u126 Z2813 126),(R Z7578 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4722,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5700,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2048,Z6924,Z2048,Z2048⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7788,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5251,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6038,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R Z7052 u74 74),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3488⟩,⟨⟨(R Z887 u20 20),Z5395,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1726,Z6406,Z1726,Z1726⟩,⟨Z2570,(R Z7297 u28 28),Z2570,Z2570⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z5437,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1761,(R Z6518 u108 108),Z1761,Z1761⟩,⟨Z2651,(R Z7357 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z295,Z4475,Z295,Z295⟩,⟨(R u7 Z1137 7),Z5595,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6839 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7688 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,Z4983,Z460,Z460⟩,⟨(R (R Z1339 u74 74) u94 94),Z5771,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2079,(R Z6972 u28 28),Z2079,Z2079⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z733 71),Z5296,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1601 u127 127),(R Z6134 u74 74),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2401,(R Z7095 u74 74),Z2401,Z2401⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4305,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5471,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1814,(R Z6638 u108 108),Z1814,Z1814⟩,⟨(R u116 Z2706 116),(R Z7446 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4571,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5632,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z6880 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2924,(R Z7734 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u12 Z564 12),Z5031,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1384,Z5835,Z1384,Z1384⟩,⟨Z2136,(R Z6998 u28 28),Z2136,Z2136⟩,Z3325⟩,⟨⟨Z788,Z5342,Z788,Z788⟩,⟨Z1649,Z6242,Z1649,Z1649⟩,⟨Z2472,(R (R Z7154 u74 74) u108 108),Z2472,Z2472⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4358,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),Z5509,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u116 Z1850 116),(R Z6733 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u117 Z2764 117),(R Z7522 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4667,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5669,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),(R Z6898 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7756 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z644,Z5214,Z644,Z644⟩,⟨(R u84 Z1438 84),Z5978,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2235 107),(R Z7033 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3385⟩,⟨⟨(R u65 Z845 65),Z5366,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z6354,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4416,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5546,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1902,(R Z6760 u108 108),Z1902,Z1902⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4935,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5715,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,(R Z6928 u108 108),Z2057,Z2057⟩,⟨(R u121 Z3048 121),(R Z7804 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5256,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1499 u125 125),Z6058,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2262 12),(R (R Z7058 u28 28) u74 74),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3501⟩,⟨⟨Z897,Z5403,Z897,Z897⟩,⟨Z1735,Z6422,Z1735,Z1735⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7302,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29520 ok29520)
