import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34349 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 6494019608349008805910) (lf 90117)) (node (lf 11476983971) (lf 136348770959472) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 100060658876470) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 1026943867859796064) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1269899) (lf 98959939239947) (lf 891813892027105312) (lf 1269899)) (node (lf 11745452195) (lf 8043681221830785957916) (lf 11745452195) (lf 11745452195)) (node (lf 42336231399437) (lf 1008911876090232890) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 855774098280972296) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 7516667915) (lf 104465954111536) (lf 10134659219)) (node (lf 3959857203) (lf 94563100737580) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 105561572606016) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 5903633720499123699724) (lf 3244321) (lf 3244321))) (node (node (lf 2214830093) (lf 9060728908) (lf 936857580050448454) (lf 2214830093)) (node (lf 12953559197) (lf 900818886352912436) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 119852807929932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3539273) (lf 675621313871790100) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1597575) (lf 85771235803164) (lf 104463671820310) (lf 1597575)) (node (lf 99517413499043) (lf 8412490002516081475612) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 900819986133090358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757540335786) (lf 126452293828710) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 253969) (lf 1035926879402246196) (lf 828753601907441700) (lf 253969)) (node (lf 130303739125901) (lf 1026906483659030556) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 119852807847994) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 936849886690279432) (lf 2105533) (lf 2105533))) (node (node (lf 12147925139) (lf 1008911878707740736) (lf 114361961480272) (lf 12147925139)) (node (lf 101716973740181) (lf 8265042159511796252716) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 9150593972437638709312) (lf 6376087579) (lf 6376087579)) (node (lf 3375405) (lf 7453178237092054122508) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 136348770959446) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 9150449850652492824628) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 123153758814284) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 855771900062990356) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 85771236130844) (lf 828750302701420570) (lf 4630814725)) (node (lf 11745419427) (lf 819740897981153308) (lf 11745419427) (lf 11745419427)) (node (lf 57729796874309) (lf 981884780365398070) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407076245678) (lf 855765302187819016) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 100064886964278) (lf 90166933520420) (lf 1433735)) (node (lf 7449468971) (lf 1026906484464451612) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1117012562409111610) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 882780300735184904) (lf 3318163) (lf 3318163))) (node (node (lf 2214780949) (lf 109960223178824) (lf 12348883032) (lf 2214780949)) (node (lf 11437512780695877238806) (lf 1026915279752052780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745549) (lf 1035937872303718472) (lf 745549) (lf 745549)) (node (lf 3522869) (lf 828753600296828940) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 119855223881735) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 98963563315252) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 129757741859012) (lf 119855223881814) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342697) (lf 999900282278887444) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122439) (lf 981879282806915083) (lf 999900282681540634) (lf 1122439)) (node (lf 12416491657) (lf 1026906483658801180) (lf 12416491657) (lf 12416491657)) (node (lf 114362699792580) (lf 9150593966940080570422) (lf 114362699792580) (lf 114362699792580)) (node (lf 2023603) (lf 675614717875765256) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 100064887291958) (lf 104464745431078) (lf 5436219409)) (node (lf 35737416605713) (lf 8412526040109193527340) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107619411) (lf 900825483691229248) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 5903624713299868942348) (lf 3162383) (lf 3162383))) (node (node (lf 87421711769747) (lf 5771984907) (lf 114361960693840) (lf 87421711769747)) (node (lf 12416639157) (lf 9150620983040286703660) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 981894678385999944) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522881) (lf 101164465717260) (lf 3522881) (lf 3522881))) (node (node (lf 123708011454621) (lf 125351842578439) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 8412724202890844700724) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 8412724223781565628506) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539315) (lf 828750302432985110) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286731) (lf 774704900767711243) (lf 792716004769005590) (lf 286731)) (node (lf 15235113123) (lf 136348502573176) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1035927976698921014) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 9150621011627589025888) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 900818890580885556) (lf 891817190561988640) (lf 42334217805837)) (node (lf 26941055131661) (lf 900805694897848348) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448781) (lf 1116998268757737530) (lf 5436448781) (lf 5436448781)) (node (lf 2039929) (lf 855775197792616456) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 8456192011) (lf 101166881767472) (lf 10403111059)) (node (lf 12282405043) (lf 1035922479140782124) (lf 12282405043) (lf 12282405043)) (node (lf 103367511405016791359471638) (lf 1035933474257289280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3309861) (lf 828744804203675660) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397517) (lf 119856096297046) (lf 1071965570348023878) (lf 88521223397517)) (node (lf 864795044384964764) (lf 1026919677798334516) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345375905) (lf 7516897356) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342667) (lf 6272586620770541846548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335443) (lf 1008892084880637963) (lf 891795195497594902) (lf 1335443)) (node (lf 15369347237) (lf 6715425576528734748700) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 8412616117599299239990) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 5682227753418909384712) (lf 15906676909) (lf 15906676909))) (node (node (lf 647199) (lf 1116991672695062580) (lf 765702102512386084) (lf 647199)) (node (lf 130303739076749) (lf 8265123215508996046876) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 7516815418) (lf 14966989007) (lf 14966989007)) (node (lf 210015244697710) (lf 882809989696618504) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 810733704834072708) (lf 1026926277485690944) (lf 130854635896942) (lf 810733704834072708)) (node (lf 101716973625493) (lf 9150485875051465343020) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909840411) (lf 9150611986836148224064) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 8781343810401557757964) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 1008926169741606919) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421857) (lf 8043681235024925491252) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859779) (lf 125352782102604) (lf 1859779) (lf 1859779)) (node (lf 3277151) (lf 720657310145576980) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 819749693805658119) (lf 720660608680460314) (lf 13221568645)) (node (lf 15503581351) (lf 8264961085922410414108) (lf 15503581351) (lf 15503581351)) (node (lf 57729259970569) (lf 100063075024950) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454063665) (lf 8191020976244990836744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695919) (lf 1008906381418037302) (lf 828759099599880230) (lf 1695919)) (node (lf 12819243183) (lf 9150620974244193681436) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 123152819290170) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3514795) (lf 891787499989942280) (lf 3514795) (lf 3514795))) (node (node (lf 5972959255) (lf 1026930675532202056) (lf 130854232637544) (lf 5972959255)) (node (lf 105015777091735) (lf 8265123224305089069100) (lf 105015777091735) (lf 105015777091735)) (node (lf 630813) (lf 981894675970048072) (lf 630813) (lf 630813)) (node (lf 3522871) (lf 7305676342096147333132) (lf 3522871) (lf 3522871))) (node (node (lf 2214830097) (lf 1035951068658057312) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933327044768) (lf 1008905279020646452) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 129757741613220) (lf 1117015860944044118) (lf 129757741613220) (lf 129757741613220)) (node (lf 3309935) (lf 999903580813770772) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 1008900883859898412) (lf 891797395594592282) (lf 1122313)) (node (lf 96768164659336) (lf 85770363158556) (lf 96768164659336) (lf 96768164659336)) (node (lf 114362699776136) (lf 9150611981338590085174) (lf 114362699776136) (lf 114362699776136)) (node (lf 135255098540210) (lf 7305604282303086018568) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14026940557) (lf 5100748811) (lf 91266445148198) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 810742499382820908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 8412616123096857378880) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 6493920523659648335884) (lf 3293455) (lf 3293455))) (node (node (lf 8043492070650799079562) (lf 123151745384459) (lf 12751536216) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 1116987274044571692) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373598) (lf 9150593976835685220424) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293509) (lf 909831587729326092) (lf 3293509) (lf 3293509))) (node (node (lf 1008911880453079196) (lf 1117018059967332363) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161633475) (lf 1008905281033994292) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 1008926171754922074) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424633) (lf 8191075027137100775446) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 810733704162213916) (lf 936849887629803542) (lf 1106053)) (node (lf 55528894341157) (lf 6715389547731715719196) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 864791189114060854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906463915) (lf 1117015861346893920) (lf 15906463915) (lf 15906463915))) (node (node (lf 95118293082253) (lf 98965106901044) (lf 104464342908960) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 1008892084881031196) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 981894675969933370) (lf 5436465227) (lf 5436465227)) (node (lf 206716307046488) (lf 6494019600652427411464) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161240211) (lf 105558217064455) (lf 104465416650800) (lf 14161240211)) (node (lf 12282388627) (lf 7379562415175108132908) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 8265123235300205346880) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309863) (lf 5903651734897633214476) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638229) (lf 125353386082390) (lf 999913472794493008) (lf 103914654638229)) (node (lf 105565935550638) (lf 7379562419573154644020) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153045214564843680) (lf 1026940568519524428) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244369) (lf 7305604288900155785236) (lf 3244369) (lf 3244369)))) (node (node (node (lf 872488965) (lf 1035913683047514123) (lf 936831192845123606) (lf 872488965)) (node (lf 99517413499013) (lf 810733699934355484) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 900819989488533558) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574799) (lf 6493884492663606050824) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 98965375664180) (lf 792723700276658212) (lf 1187975)) (node (lf 8707709976289488486540) (lf 9150566931048665137180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 125351037157434) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 104462732165128) (lf 17249018049) (lf 17249018049))) (node (node (lf 5838725143) (lf 1116998269764829248) (lf 936857586492899398) (lf 5838725143)) (node (lf 828761849185206420) (lf 1008900880974053420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610245001371) (lf 1035933475868033088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 7305631306099873546252) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 1026940571136852058) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 900818889037381684) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 136347495825484) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375461) (lf 6494019607249497178132) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 94567328596012) (lf 855775199000576026) (lf 11074183301)) (node (lf 11879637157) (lf 9150404801462079504412) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745161) (lf 8412697182392592056374) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792259289136) (lf 6124994647185017716744) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 909828290939273254) (lf 2214731789)) (node (lf 16040452267) (lf 1116978477951549468) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 125351842578490) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211529) (lf 8191291192222633558024) (lf 3211529) (lf 3211529))) (node (node (lf 5972860937) (lf 109960223391816) (lf 107764891058244) (lf 5972860937)) (node (lf 135802505322647) (lf 981879285223211052) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 109958679674952) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 855780695619272716) (lf 3473723) (lf 3473723))) (node (node (lf 4362346513) (lf 123154631360608) (lf 4362346513) (lf 4362346513)) (node (lf 5033730115) (lf 1116991671688151092) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616103) (lf 1117018059967332438) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441009) (lf 909808495569223700) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13490069641) (lf 1116987274648551468) (lf 855775199403229216) (lf 13490069641)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 1035927978309894198) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 828750301493461000) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 123151745236999) (lf 792726998811541546) (lf 11879587985)) (node (lf 11879702701) (lf 819749695282135084) (lf 11879702701) (lf 11879702701)) (node (lf 14161584277) (lf 900825487046672448) (lf 14161584277) (lf 14161584277)) (node (lf 3522841) (lf 7305577262904345001996) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 126450682920971) (lf 7674737355146901635140) (lf 1286173)) (node (lf 1116998273120780468) (lf 8043600170231632674868) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1843297) (lf 9150611991234194735176) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 909804096448970764) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 126452897808486) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 1026919679543509044) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720617126) (lf 1026940570264436826) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539321) (lf 6493992586751244533782) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 864776894657298443) (lf 1071957876451164182) (lf 1597573)) (node (lf 10773348923200854310916) (lf 774704902915325980) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113812943986883) (lf 8412580088802280210486) (lf 113812943986883) (lf 113812943986883)) (node (lf 15235375275) (lf 1117018059967430756) (lf 15235375275) (lf 15235375275))) (node (node (lf 774698310208405636) (lf 1008905281637974068) (lf 999887084515426336) (lf 774698310208405636)) (node (lf 97318390292621) (lf 1116978477548535836) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 109958679560250) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477880) (lf 792708307113869320) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3557007381) (lf 105562176667712) (lf 96764003287088) (lf 3557007381)) (node (lf 169328347856932) (lf 8265006130714777223212) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288969) (lf 9150566950839874437184) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 6493947545257412608012) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228692) (lf 126453166162006) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 105015575691422) (lf 8265006135112823734324) (lf 105015575691422) (lf 105015575691422)) (node (lf 6778806339) (lf 119855223881804) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 6051252713483388846100) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 1116978478555529244) (lf 1071939182069088278) (lf 2483134469)) (node (lf 56628540137507) (lf 8486313007608072929308) (lf 56628540137507) (lf 56628540137507)) (node (lf 57730333745223) (lf 1035927976699068470) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503521126143398363182) (lf 5534689829625983565832) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302667) (lf 864791188308672523) (lf 999900283352629284) (lf 1302667)) (node (lf 3288719403) (lf 1008892085954936860) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1008926169741606970) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075))) (node (node (lf 86871553228934) (lf 105561572507659) (lf 111063023288394) (lf 86871553228934)) (node (lf 30239992635415) (lf 1116987273641558060) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489179290) (lf 109956934762568) (lf 122060489179290) (lf 122060489179290)) (node (lf 3391797) (lf 855774098549407756) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 119856096477274) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 981883680853688372) (lf 106115557105825) (lf 106115557105825)) (node (lf 1603336999258325028) (lf 1026940568519524438) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 891813891221798932) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 900814492802809900) (lf 7674611231267590848538) (lf 73735)) (node (lf 11879637129) (lf 85767007715356) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 981884782781349942) (lf 114912455614661) (lf 114912455614661)) (node (lf 679987) (lf 855766401699463176) (lf 679987) (lf 679987))) (node (node (lf 3288473609) (lf 1116992771199516683) (lf 101166210678822) (lf 3288473609)) (node (lf 1450033) (lf 7379508371979579588652) (lf 1450033) (lf 1450033)) (node (lf 123159329751184) (lf 1117019159478976570) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195149) (lf 1071931485487562760) (lf 3195149) (lf 3195149))) (node (node (lf 1261056276323008520) (lf 1117002668079775816) (lf 108864402686022) (lf 1261056276323008520)) (node (lf 9076626847213796245654) (lf 1008900882987483180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 8412697192288196706376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375425) (lf 792710507210866700) (lf 3375425) (lf 3375425))) (node (node (lf 123705863954589) (lf 123154363039840) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 8486484157588052852788) (lf 6644359235) (lf 6644359235)) (node (lf 108203214782563847118798886) (lf 126452293746774) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539313) (lf 828747003898052630) (lf 3539313) (lf 3539313)))) (node (node (node (lf 221195) (lf 94566456066059) (lf 792721501253402656) (lf 221195)) (node (lf 10994466657705893576714) (lf 9150449837458353291292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982089117834) (lf 900825483422728250) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800631) (lf 720650714149552136) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 125351036928011) (lf 101166478983210) (lf 1204243)) (node (lf 12953460881) (lf 819749697698054188) (lf 12953460881) (lf 12953460881)) (node (lf 1605780) (lf 1026926274868248640) (lf 1605780) (lf 1605780)) (node (lf 3326235) (lf 8191020978444014092300) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 136347495530503) (lf 8191291225207982391364) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 819754095744565300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018337) (lf 1035937873914544200) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 6272568606372032331796) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 126453166358630) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1116991671688364084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 1117012562409291866) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359103) (lf 855775198732140566) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 765694407004733462) (lf 286725)) (node (lf 12013854883) (lf 9060728944) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 981884780365168694) (lf 13490495621) (lf 13490495621)) (node (lf 62129454227529) (lf 9150612004428334268512) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1400971) (lf 98965375107124) (lf 936849888300892192) (lf 1400971)) (node (lf 783720904639398026) (lf 8265042150715703230492) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5167996941) (lf 1026926274868150330) (lf 5167996941) (lf 5167996941)) (node (lf 16712130743) (lf 738665111585325064) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 9329049658) (lf 891813893100847152) (lf 10403094675)) (node (lf 3557187619) (lf 981879282807029804) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 981890277923536960) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 6051207673089068548108) (lf 3277089) (lf 3277089))) (node (node (lf 1946329101) (lf 8456339467) (lf 936857581124190278) (lf 1946329101)) (node (lf 12685058221) (lf 98961147248692) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 123151745466444) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162443) (lf 8191029990041315360788) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 981870486713761803) (lf 1071961174986047510) (lf 1204363)) (node (lf 125905692565667) (lf 774704905331245084) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035937878814244998) (lf 900819986804178998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857051963562) (lf 1117019159881777254) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 385035) (lf 1035926877187244043) (lf 855775199671664676) (lf 385035)) (node (lf 130304007577765) (lf 1035913683047989276) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 123151745384506) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 101164197281800) (lf 1941693) (lf 1941693))) (node (node (lf 10537312389) (lf 1008911876090232843) (lf 12752191576) (lf 10537312389)) (node (lf 103915996995733) (lf 8412616112101741101100) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107586587) (lf 1008911878103760960) (lf 6107586587) (lf 6107586587)) (node (lf 3391789) (lf 7674539165976971395084) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 9060728918) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 864790092957876276) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892579) (lf 1035953265466703948) (lf 1892579) (lf 1892579)) (node (lf 3178845) (lf 7305631310497920057364) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9463472261) (lf 810742494416699399) (lf 855771900465643546) (lf 9463472261)) (node (lf 12282290339) (lf 7379517370382741323804) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 1008906378532274230) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 7305577260705321746440) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695879) (lf 981884783653765174) (lf 828755801064947750) (lf 1695879)) (node (lf 7449468967) (lf 9150611967044938924060) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 119855223881786) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326211) (lf 7674737322161552801800) (lf 3326211) (lf 3326211))) (node (node (lf 1543675913) (lf 109960491614280) (lf 130854232637528) (lf 1543675913)) (node (lf 1396180759362191382) (lf 1035922479141011500) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 745501) (lf 109958679593032) (lf 745501) (lf 745501)) (node (lf 3359031) (lf 855775198061051916) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627843104918) (lf 119855828156506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545776) (lf 1116991671688069172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 129757741858980) (lf 1026943867054456918) (lf 129757741858980) (lf 129757741858980)) (node (lf 3162479) (lf 101165002719252) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1237127) (lf 981879286095626284) (lf 101165405372442) (lf 1237127)) (node (lf 12416589961) (lf 1035913683047759900) (lf 12416589961) (lf 12416589961)) (node (lf 936859236700815496) (lf 1008906380545622070) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859795) (lf 8781325793804024987656) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 105557411708939) (lf 104464745562150) (lf 9731940489)) (node (lf 62126769446957) (lf 8486313016404165951532) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 900825484362317888) (lf 5839151171) (lf 5839151171)) (node (lf 3211535) (lf 6051198665889813790732) (lf 3211535) (lf 3211535))) (node (node (lf 120407194837147) (lf 9328836684) (lf 999913479236993104) (lf 120407194837147)) (node (lf 12953526455) (lf 1035922480751755308) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 8412724213885960978504) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 999900281742016524) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454609) (lf 125353386180708) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 8486511179185817124916) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 8486511200076538052698) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 855771900197208086) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 774704907143184412) (lf 104465953898518) (lf 548875)) (node (lf 8338730055520019054755) (lf 136347898544139) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 100063074795574) (lf 47833655337027) (lf 47833655337027)) (node (lf 13282196226605860044872) (lf 1035951068054077536) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 80999653353768227677749252) (lf 900818886352863243) (lf 936853186835775520) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 9150485866255372320796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167947789) (lf 105561572507706) (lf 5167947789) (lf 5167947789)) (node (lf 1693419988264484952) (lf 7305658325498614562824) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12013723795) (lf 9329164346) (lf 891817191635730480) (lf 12013723795)) (node (lf 12148170915) (lf 94565516656684) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 105560633163840) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162407) (lf 855766401967898636) (lf 3162407) (lf 3162407))) (node (node (lf 103914654638235) (lf 123154362794070) (lf 999907975907491910) (lf 103914654638235)) (node (lf 106115691372719) (lf 98963563167796) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668560) (lf 136347495612492) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391821) (lf 6493947549655459119124) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 1008892087766876188) (lf 891795196571336726) (lf 1597587)) (node (lf 12148056197) (lf 810733698726395932) (lf 12148056197) (lf 12148056197)) (node (lf 44535120453701) (lf 8486403093894271664182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 5903588682303826657288) (lf 1957999) (lf 1957999))) (node (node (lf 647215) (lf 1116991671687872523) (lf 765702103586127908) (lf 647215)) (node (lf 6936768500368374268044) (lf 8412697168098940895260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 136347495530554) (lf 16040730831) (lf 16040730831)) (node (lf 210015244697694) (lf 891817188951375880) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1237015) (lf 1035933476472012864) (lf 891820490707484740) (lf 1237015)) (node (lf 103915996881045) (lf 900814491930394668) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765570287405265141786) (lf 1026926276613275712) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178801) (lf 6272613637970259607564) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 1008926169741606923) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 8265042163909842763828) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 126451354222668) (lf 1859747) (lf 1859747)) (node (lf 3318163) (lf 6272631656766815633428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 819749693805658123) (lf 6272631660065350516762) (lf 10000375941)) (node (lf 15503646887) (lf 8412535038512355262492) (lf 15503646887) (lf 15503646887)) (node (lf 57730333810761) (lf 1116992771199778870) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657386792662138960) (lf 5682272789415183171592) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7600842271574581133446) (lf 1026920779659116598) (lf 104465954029606) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1035913684658733084) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 1117015860944044090) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3547567) (lf 8781541966586139164680) (lf 3547567) (lf 3547567))) (node (node (lf 5972877321) (lf 1035937874518523976) (lf 891820491110137924) (lf 5972877321)) (node (lf 101717107859607) (lf 8412697176895033917484) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567305452923486236) (lf 1008916274136924232) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3359035) (lf 7453250294686092181516) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 1035951068926492768) (lf 4362346525) (lf 4362346525)) (node (lf 9445602263833815416992) (lf 1026919677798563892) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 123153758814294) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 104463537602580) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205138888510980100) (lf 1026915282369413164) (lf 84669375381530) (lf 9740205138888510980100)) (node (lf 101166211170440) (lf 864776895462899740) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 1026920779055136822) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 693629115311538184) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 9060401210) (lf 1071947978161979430) (lf 10805715081)) (node (lf 11216124826914795126800) (lf 819749694074175532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 8486403099391829803072) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 828743704692031500) (lf 3326223) (lf 3326223))) (node (node (lf 981871590655615114) (lf 123154631229516) (lf 130854635290712) (lf 981871590655615114)) (node (lf 136902151184565) (lf 7084369478396991160372) (lf 136902151184565) (lf 136902151184565)) (node (lf 1008928926708908190) (lf 1008916276150272072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342661) (lf 104463000600588) (lf 3342661) (lf 3342661))) (node (node (lf 1008911880453079184) (lf 1117018061242564708) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 8486529193584326639668) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 8486529214475047567450) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3449251) (lf 720658410730946582) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 819740903416971292) (lf 101165136805910) (lf 1138821)) (node (lf 55528357404677) (lf 774704901707366428) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217785703672605851654) (lf 864791189785149494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878283) (lf 1035953266137808996) (lf 16040878283) (lf 16040878283))) (node (node (lf 95118293049477) (lf 98965375336500) (lf 891800694129475616) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 1026906483658948636) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1008916274136809530) (lf 5436465223) (lf 5436465223)) (node (lf 141303956299961) (lf 855777396815904776) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7748434236364146507923) (lf 105562176585792) (lf 909823887658270768) (lf 7748434236364146507923)) (node (lf 819754100241744018) (lf 864785691555921964) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973401673) (lf 8412697187890150195264) (lf 5973401673) (lf 5973401673)) (node (lf 3326247) (lf 6051225687487578062860) (lf 3326247) (lf 3326247))) (node (node (lf 103914654638221) (lf 125351037157387) (lf 114356189331536) (lf 103914654638221)) (node (lf 105565935550622) (lf 864790089602433076) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589553824) (lf 1035947767908483148) (lf 140752589553824) (lf 140752589553824)) (node (lf 3293521) (lf 7674539170375017906196) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483101701) (lf 1035913685531148316) (lf 999881586957287446) (lf 2483101701)) (node (lf 125905692565637) (lf 8043591149838238384156) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 981884780365316150) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574767) (lf 855760904141242376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 100064618299446) (lf 792723701350400036) (lf 1302673)) (node (lf 8707709974640019669132) (lf 981870489130188828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 126450683002938) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 999903580008464392) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838921751) (lf 1116998268757737483) (lf 108863999901766) (lf 5838921751)) (node (lf 846776247694688404) (lf 1026915279751970860) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 120410684874907) (lf 1116998268758130752) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 7453205258689818394636) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 1035947767908483083) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744817) (lf 9150485879449511854132) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 8456634444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391845) (lf 855777397621211156) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 864785690750451723) (lf 6494019610548032061466) (lf 13221666949)) (node (lf 12416508069) (lf 819740902544556060) (lf 12416508069) (lf 12416508069)) (node (lf 99135754527527676485877828) (lf 8486484158687564480566) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974947) (lf 6272568599774962565128) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 100064618741814) (lf 936849888703545382) (lf 3288473613)) (node (lf 12819226791) (lf 6715425585324827770924) (lf 12819226791) (lf 12819226791)) (node (lf 123159329751240) (lf 1117018059967332410) (lf 123159329751240) (lf 123159329751240)) (node (lf 3227913) (lf 936823496263729160) (lf 3227913) (lf 3227913))) (node (node (lf 5972959241) (lf 109958679560203) (lf 936857586895552582) (lf 5972959241)) (node (lf 7010591510958326464662) (lf 8486511174787770613804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 1117002666804428872) (lf 69825498701911) (lf 69825498701911)) (node (lf 3506491) (lf 7231916387398939181068) (lf 3506491) (lf 3506491))) (node (node (lf 6510092321) (lf 1117015861950873696) (lf 6510092321) (lf 6510092321)) (node (lf 5570601027) (lf 98964502921268) (lf 5570601027) (lf 5570601027)) (node (lf 57731273252903) (lf 125352782102614) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457393) (lf 81370840498196) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900799099506311300) (lf 1116987273641295883) (lf 765699904562872352) (lf 900799099506311300)) (node (lf 32438747504683) (lf 8412580074508629049372) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198019) (lf 1116992771199991862) (lf 13893198019) (lf 13893198019)) (node (lf 8121147447) (lf 855771899257683976) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 123151745237003) (lf 792726999885283370) (lf 14027071633)) (node (lf 12953460911) (lf 8043600165833586163756) (lf 12953460911) (lf 12953460911)) (node (lf 1720516) (lf 105558888251456) (lf 1720516) (lf 1720516)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 126453166161996) (lf 891820484265033796) (lf 18143888236565)) (node (lf 172627285393450) (lf 8264961099116549947444) (lf 172627285393450) (lf 172627285393450)) (node (lf 6510338137) (lf 1026930674659786824) (lf 6510338137) (lf 6510338137)) (node (lf 3293511) (lf 76972793987084) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 1117019160485757030) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 1035926877858742324) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 1035947768579670106) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 738672808166719510) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 85767007469579) (lf 891817189890899990) (lf 1138823)) (node (lf 11611185315) (lf 774704903586414620) (lf 11611185315) (lf 11611185315)) (node (lf 127007083520195) (lf 8486367065097252634678) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857723248842) (lf 125352782200932) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 774704907479523466) (lf 1008905279020367883) (lf 87967910264864) (lf 774704907479523466)) (node (lf 103915460059301) (lf 85770363306012) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989323) (lf 1117002666804314170) (lf 6375989323) (lf 6375989323)) (node (lf 16712122552) (lf 792708308187611144) (lf 16712122552) (lf 16712122552))) (node (node (lf 3556941829) (lf 105562445103168) (lf 107764891713604) (lf 3556941829)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120967257) (lf 8412724209487914467392) (lf 8120967257) (lf 8120967257)) (node (lf 3260715) (lf 828747003226963980) (lf 3260715) (lf 3260715))) (node (node (lf 846764701413228684) (lf 9060614230) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 8412580087702768582708) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1026943867054456908) (lf 15504023779) (lf 15504023779)) (node (lf 3408215) (lf 6272613642368306118676) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630618117) (lf 1116978477548142603) (lf 6051252716781923729434) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 810733702350274588) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 100063074943030) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 5682263782215928414216) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 864791193341919286) (lf 101166076461092) (lf 1433739)) (node (lf 3288719399) (lf 9150593952646429409308) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434573) (lf 1026940568519524410) (lf 62127843434573) (lf 62127843434573)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))) (node (node (lf 100065692762246) (lf 105562445430848) (lf 114361558040656) (lf 100065692762246)) (node (lf 1396146124410372118) (lf 94566456328236) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 120410617757850) (lf 981894675969966152) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424565) (lf 7305649320498383061004) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 1117012563415990362) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 1008905279020564532) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727093284) (lf 1035947767908483158) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359079) (lf 909828289731313684) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 94563771711499) (lf 855780696558796826) (lf 188423)) (node (lf 12416508041) (lf 85767678803996) (lf 12416508041) (lf 12416508041)) (node (lf 110514274869385) (lf 8412724203990356328502) (lf 110514274869385) (lf 110514274869385)) (node (lf 1666396739890462770) (lf 7305586267904576503816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957257) (lf 1116992772475125814) (lf 1071957877524906022) (lf 5435957257)) (node (lf 35737416622125) (lf 810742496027377708) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322158224) (lf 136347495825466) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3244301) (lf 999873891047030792) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 109960223506504) (lf 1071965575716913222) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1026915280557473836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364418639) (lf 8486484168583169130568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408193) (lf 104465953816588) (lf 3408193) (lf 3408193))) (node (node (lf 123708011454623) (lf 123153758814219) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 981883682330198068) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 136347495825494) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359091) (lf 693636811892932630) (lf 3359091) (lf 3359091)))) (node (node (node (lf 352267) (lf 819754097288069172) (lf 792721502327144480) (lf 352267)) (node (lf 10994520702000933650442) (lf 864776898818342940) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 105558217064506) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798679) (lf 8781370829800298774536) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570207763) (lf 125353654517818) (lf 999900283755282474) (lf 5570207763)) (node (lf 864788446912544912) (lf 819749698637578284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587207) (lf 1035933474257207360) (lf 48934106587207) (lf 48934106587207)) (node (lf 3440925) (lf 666609717644263436) (lf 3440925) (lf 3440925))) (node (node (lf 1946378261) (lf 136348502523980) (lf 936856481612562500) (lf 1946378261)) (node (lf 1414162721943142426) (lf 9150404814656219037748) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 1117002666804641864) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424585) (lf 828744804740546580) (lf 3424585) (lf 3424585))) (node (node (lf 11476967587) (lf 136347495825415) (lf 11476967587) (lf 11476967587)) (node (lf 11953940561512800755716) (lf 98964503134260) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642343) (lf 119855224062042) (lf 66528037642343) (lf 66528037642343)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 855780696290361366) (lf 548869)) (node (lf 15235080355) (lf 8456634379) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 1008906378532044854) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738633) (lf 1026943868799320160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 864790088797028363) (lf 101165807894560) (lf 1663115)) (node (lf 1417261) (lf 8412616103305648078876) (lf 1417261) (lf 1417261)) (node (lf 5436448837) (lf 1035933474257109050) (lf 5436448837) (lf 5436448837)) (node (lf 16577781943) (lf 738665112659066888) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 136347495383051) (lf 101166881636400) (lf 12013707411)) (node (lf 3557187603) (lf 1008900880973905964) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151174) (lf 1008911876090413120) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195173) (lf 6272568601973985820684) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 119855827861590) (lf 999907975236354118) (lf 10477894764999764770828)) (node (lf 12685058205) (lf 981883680853540916) (lf 12685058205) (lf 12685058205)) (node (lf 123710025113761) (lf 125351037157452) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195211) (lf 5903651739295679725588) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 981870490002604060) (lf 882787996242837526) (lf 1335435)) (node (lf 12148121765) (lf 9150359765465805717532) (lf 12148121765) (lf 12148121765)) (node (lf 1035941177416278150) (lf 8043681236124437119030) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941733) (lf 136347898544240) (lf 1941733) (lf 1941733))) (node (node (lf 647179) (lf 98965107114036) (lf 855777398694952996) (lf 647179)) (node (lf 130304007577741) (lf 85769423863836) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 125351037075514) (lf 14027448523) (lf 14027448523)) (node (lf 17181802684) (lf 999900281473581064) (lf 17181802684) (lf 17181802684))) (node (node (lf 12147990677) (lf 1026926277217255488) (lf 122058542874718) (lf 12147990677)) (node (lf 99517816152213) (lf 8486403088396713525292) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107521051) (lf 8486529200181396406336) (lf 6107521051) (lf 6107521051)) (node (lf 3440941) (lf 693631314334793740) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 8456421387) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421881) (lf 900818886621462580) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 125351842578508) (lf 15504007363) (lf 15504007363)) (node (lf 3342685) (lf 7453205263087864905748) (lf 3342685) (lf 3342685)))) (node (node (node (lf 10000343173) (lf 810742494416699403) (lf 7305631313796454940698) (lf 10000343173)) (node (lf 15503515811) (lf 819740899189112860) (lf 15503515811) (lf 15503515811)) (node (lf 57730333745221) (lf 1026920777310191670) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856913457) (lf 7453151213295266594824) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433759) (lf 1008906381149601846) (lf 855777398829170726) (lf 1433759)) (node (lf 11879702699) (lf 1026906485403975708) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 1026943867054456890) (lf 62128917192777) (lf 62128917192777)) (node (lf 3449251) (lf 891787498916200456) (lf 3449251) (lf 3449251))) (node (node (lf 5972877333) (lf 981894678989979720) (lf 122058139566174) (lf 5972877333)) (node (lf 105015777091763) (lf 1116987273641639980) (lf 105015777091763) (lf 105015777091763)) (node (lf 794701) (lf 1117002666804346952) (lf 794701) (lf 794701)) (node (lf 3408183) (lf 828755799320117260) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 119856096591962) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 98964502839348) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909249589412) (lf 1035951066443415638) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244399) (lf 891817189756682260) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1368199) (lf 1008900880973791239) (lf 936853186433122330) (lf 1368199)) (node (lf 828759099600830600) (lf 85769423634460) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514207752328) (lf 8486529194683838267446) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 5903651732698609958920) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 105562444922938) (lf 1071961176059789350) (lf 10805715085)) (node (lf 62125695672337) (lf 810742498443296812) (lf 62125695672337) (lf 62125695672337)) (node (lf 12470404365078690807826) (lf 8043681241621995257920) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3244303) (lf 6124985642184786214924) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 119852807847947) (lf 114361960824912) (lf 120407060603027)) (node (lf 136902151184567) (lf 1116987273641852972) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269373646) (lf 8486511190180933402696) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178821) (lf 101164465848332) (lf 3178821) (lf 3178821))) (node (node (lf 864779649745649808) (lf 125351842578443) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161600707) (lf 1008905280094470196) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1008926170815397978) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 7305631311597431685142) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 810733698323546119) (lf 891813891356016662) (lf 548899)) (node (lf 1351717) (lf 136348771008632) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1116992771199549494) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960227) (lf 1117015860944175200) (lf 16040960227) (lf 16040960227))) (node (node (lf 81000833945388945089052676) (lf 98961147199499) (lf 104464342777888) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 900805695837372444) (lf 26941055082509) (lf 26941055082509)) (node (lf 12248998395249496195084) (lf 109956263641146) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 206716307161192) (lf 747672310840082440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161207443) (lf 900825487650652224) (lf 909831590145245232) (lf 14161207443)) (node (lf 12148170899) (lf 1116987273641410604) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 1116998268757917760) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 675616915825278988) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 123151745466379) (lf 8781650087062056714310) (lf 86322065875085)) (node (lf 106115691372703) (lf 1116991671687921716) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709957996704) (lf 8456421452) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178833) (lf 828747003763834900) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 1026906486276390940) (lf 8781541974282720559126) (lf 1597603)) (node (lf 15369412773) (lf 7084360458003596869660) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 900819988549009462) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826572574823) (lf 6051162634893771505672) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 855780697229885476) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 8486484144393913319452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 8456339514) (lf 13893198023) (lf 13893198023)) (node (lf 210015244632158) (lf 909831587460890632) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 3691175955) (lf 105562176880704) (lf 107764488273988) (lf 3691175955)) (node (lf 846777897163571364) (lf 94563771973676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245066955) (lf 1035933474928508992) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 828750301761896460) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 1008926172627337306) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 8412616116499787612212) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1117019159478976588) (lf 1876069) (lf 1876069)) (node (lf 3342687) (lf 6493992585651732906004) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 6493992588950267789338) (lf 11074117765)) (node (lf 127005875298467) (lf 8486322014807327686684) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 100064014549046) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662138928) (lf 5903633718300100444168) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 882806693175001126) (lf 1187857)) (node (lf 11745452199) (lf 1116978477548830748) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 123153758814266) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3383707) (lf 909801898499457032) (lf 3383707) (lf 3383707))) (node (node (lf 2214764553) (lf 1035937874786959432) (lf 936856487383924804) (lf 2214764553)) (node (lf 105015642742935) (lf 981879284283686956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1026930672914841672) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 765688908372852748) (lf 3391803) (lf 3391803))) (node (node (lf 6509830173) (lf 123154362925152) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 1035926877187522612) (lf 1597507) (lf 1597507)) (node (lf 57731273482279) (lf 1035953265466703958) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375473) (lf 891794095985967124) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9731907717) (lf 94565516541963) (lf 738678306798600224) (lf 9731907717)) (node (lf 101166882275464) (lf 864776896133988380) (lf 101166882275464) (lf 101166882275464)) (node (lf 99739700883462732043010058) (lf 1035927977370370102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 693629116385280008) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 9328836666) (lf 855780697632538666) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 7084369473998944649260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 900825486107148352) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 855765302456254476) (lf 3326231) (lf 3326231))) (node (node (lf 981870491076804746) (lf 125351037075467) (lf 122058542219358) (lf 981870491076804746)) (node (lf 16711622837) (lf 7379517383576880857140) (lf 16711622837) (lf 16711622837)) (node (lf 123160269275294) (lf 8486529204579442917448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162439) (lf 999903580276899852) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880453062800) (lf 125353386295396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8338874188302428700867) (lf 1026919678603984948) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 1026940569324912730) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473785) (lf 8781370837496880168982) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 85765799510027) (lf 999900282413105174) (lf 1204357)) (node (lf 55528894275589) (lf 7084324429206577840156) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768226848774) (lf 8043645207327418089526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040878251) (lf 9150621013826612281444) (lf 16040878251) (lf 16040878251))) (node (node (lf 6346382602072256233604) (lf 981883684142137396) (lf 936836690403262496) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 1035913683047907356) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1026930672914726970) (lf 6376005711) (lf 6376005711)) (node (lf 17181909238) (lf 765686710423339016) (lf 17181909238) (lf 17181909238))) (node (node (lf 1220629) (lf 105558217064459) (lf 936845485422542896) (lf 1220629)) (node (lf 1482805) (lf 864785692227010604) (lf 1482805) (lf 1482805)) (node (lf 8120901719) (lf 8486484164185122619456) (lf 8120901719) (lf 8120901719)) (node (lf 3162411) (lf 6125012663782550487052) (lf 3162411) (lf 3162411))) (node (node (lf 103914386137229) (lf 125353654517846) (lf 122052770775128) (lf 103914386137229)) (node (lf 105565935485086) (lf 864790090273521716) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 119854284357708) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 693635712381304852) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 85769423388683) (lf 82470352125974) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8264952078723155656732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 1008906378532192310) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438291535) (lf 7453115184498247565320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 100059450884107) (lf 104465954013220) (lf 1433745)) (node (lf 8707709976289488437388) (lf 8412724189696705167388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 7516897338) (lf 16040714439) (lf 16040714439)) (node (lf 141303889002688) (lf 104462732296200) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 84023517546408279781031942) (lf 1116998270033264704) (lf 108864000032838) (lf 84023517546408279781031942)) (node (lf 846777897163456660) (lf 1035922479140929580) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122060489244874) (lf 105561572900928) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326257) (lf 7674566187574735667212) (lf 3326257) (lf 3326257))) (node (node (lf 14966595743) (lf 1035947770391609434) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171377) (lf 900818889976905780) (lf 106115557171377) (lf 106115557171377)) (node (lf 1603338648727339076) (lf 136347898544204) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3424613) (lf 855780696156143636) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 900814488306286599) (lf 828755800259641370) (lf 13221798021)) (node (lf 11208532105) (lf 864776894657544220) (lf 11208532105) (lf 11208532105)) (node (lf 99135754491495030974873608) (lf 981884781841825846) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 974899) (lf 6493929528659879837704) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 100063074762763) (lf 101166210547750) (lf 5435957261)) (node (lf 16040452263) (lf 810742494819418156) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 125352782102586) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326217) (lf 999873890375893000) (lf 3326217) (lf 3326217))) (node (node (lf 1261056275651919880) (lf 109960491827272) (lf 108864402554950) (lf 1261056275651919880)) (node (lf 9076653869361651925158) (lf 1008900882047959084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 109959619199048) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522875) (lf 7305703363693911605260) (lf 3522875) (lf 3522875))) (node (node (lf 87046201075363972919820304) (lf 1117015860944044043) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 8265123228703135580212) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 126451354222678) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 999880488116797460) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 855780696961450016) (lf 1138699)) (node (lf 32438613270563) (lf 8486367050803601473564) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698537163) (lf 100064014762038) (lf 14698537163) (lf 14698537163)) (node (lf 8523800679) (lf 720650713075810312) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 123154631229498) (lf 104465954062378) (lf 14027202705)) (node (lf 12953460909) (lf 8264961094718503436332) (lf 12953460909) (lf 12953460909)) (node (lf 1720468) (lf 981890277923455040) (lf 1720468) (lf 1720468)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 7516815371) (lf 891820485338775620) (lf 18143888236557)) (node (lf 172627285393434) (lf 8412535051706494795828) (lf 172627285393434) (lf 172627285393434)) (node (lf 6510338081) (lf 1035937872975020104) (lf 6510338081) (lf 6510338081)) (node (lf 3342663) (lf 5682272796012252938260) (lf 3342663) (lf 3342663))) (node (node (lf 3422855203) (lf 1117019160754192486) (lf 3422855203) (lf 3422855203)) (node (lf 55530505183301) (lf 9150620987438333214772) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 9150621008329054142554) (lf 62129454243941) (lf 62129454243941)) (node (lf 3219847) (lf 738672809240461334) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 85771235721244) (lf 104463671689238) (lf 1204359)) (node (lf 12148056227) (lf 8043555121041219354652) (lf 12148056227) (lf 12148056227)) (node (lf 127007486189767) (lf 864791191529979958) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857723248810) (lf 1117018060370149476) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 774704907278172292) (lf 1008905281906409524) (lf 1071944679627096096) (lf 774704907278172292)) (node (lf 95119232770189) (lf 981870486714236956) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 109959619084346) (lf 7449731147) (lf 7449731147)) (node (lf 17181909176) (lf 104465953783816) (lf 17181909176) (lf 17181909176))) (node (node (lf 99516339626131) (lf 981890280943468608) (lf 108864403341382) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 900814488574951468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901705) (lf 8486511185782886891584) (lf 8120901705) (lf 8120901705)) (node (lf 3309867) (lf 855768600991186956) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 136348502523990) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 21475369008) (lf 8486367063997741006900) (lf 21475369008) (lf 21475369008)) (node (lf 1876195) (lf 123152819290188) (lf 1876195) (lf 1876195)) (node (lf 3424599) (lf 6493974571253223391252) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483200005) (lf 1116978478823964700) (lf 6272613645666841002010) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 9150395794262824747036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 1116992771199696950) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 5903624711100845686792) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 900819990092513334) (lf 104464611213348) (lf 1695883)) (node (lf 7449485359) (lf 1008892086894460956) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 1035947767908483130) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227907) (lf 882780299661443080) (lf 3227907) (lf 3227907))) (node (node (lf 100066162565254) (lf 109960223096904) (lf 114361558171728) (lf 100066162565254)) (node (lf 1396180759362289702) (lf 981879282807259180) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 999919527894007962) (lf 1008916274136842312) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473717) (lf 738667310608580620) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 1117012562409111563) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 1026919677798481972) (lf 141300197695665) (lf 141300197695665)) (node (lf 125909316706469) (lf 119854284357718) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424615) (lf 936849887495585812) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 94567328825388) (lf 891813891624452122) (lf 319495)) (node (lf 12416589989) (lf 981870486714007580) (lf 12416589989) (lf 12416589989)) (node (lf 114912455614601) (lf 8486511180285328752694) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023651) (lf 675614716802023432) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 100064618856502) (lf 891817190964641830) (lf 3288604689)) (node (lf 62125695688749) (lf 8043591158634331406380) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159329702032) (lf 8456634426) (lf 123159329702032) (lf 123159329702032)) (node (lf 3260685) (lf 5534689831825006821388) (lf 3260685) (lf 3260685))) (node (node (lf 50031738724379) (lf 109960491941960) (lf 111063425810506) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 9150611975841031946284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364418591) (lf 981894677446475848) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440961) (lf 891813890684928012) (lf 3440961) (lf 3440961))) (node (node (lf 106113677893777) (lf 123154631475296) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 9150566944242804670516) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 8456634454) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 6051252714582900473878) (lf 3391859) (lf 3391859)))) (node (node (node (lf 614411) (lf 819754091852234763) (lf 8781442900588476366880) (lf 614411)) (node (lf 11745468587) (lf 900805692481929244) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 105558888153146) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 6272631650169745866760) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 126450682773515) (lf 101166479114282) (lf 1812127763)) (node (lf 1466419) (lf 864785690750566444) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 105560633081920) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178785) (lf 8781316788803793485836) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 136347495530507) (lf 107759119564868) (lf 18143888187405)) (node (lf 12953559221) (lf 819754096684089396) (lf 12953559221) (lf 12953559221)) (node (lf 6510288929) (lf 109959619412040) (lf 6510288929) (lf 6510288929)) (node (lf 3457353) (lf 855766402504769556) (lf 3457353) (lf 3457353))) (node (node (lf 12013838499) (lf 136348502524016) (lf 12013838499) (lf 12013838499)) (node (lf 13490495683) (lf 1116991672091082804) (lf 13490495683) (lf 13490495683)) (node (lf 62129454243913) (lf 1117012562812010586) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408255) (lf 747680007421476886) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548871) (lf 774704906874748956) (lf 792716003695263766) (lf 548871)) (node (lf 12013887651) (lf 136347898544135) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 1026920777309962294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 1035951067114553440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 864790093830291508) (lf 101165808025632) (lf 1155085)) (node (lf 26941055131685) (lf 8486403079600620503068) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 105560632983610) (lf 44535388872717) (lf 44535388872717)) (node (lf 136356019617974) (lf 828753600028393480) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14161191059) (lf 136348770959418) (lf 999900284157935664) (lf 14161191059)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1026926274868330560) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227941) (lf 6493929530858903093260) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397525) (lf 119852807929867) (lf 108858631192646) (lf 88521223397525)) (node (lf 12684992669) (lf 1008905279020417076) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490593) (lf 126450683002956) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244363) (lf 6051225691885624573972) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 1008892087498440732) (lf 882787997316579350) (lf 1597579)) (node (lf 11611185285) (lf 774704906270769180) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 8265042165009354391606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941677) (lf 5460866824533992112136) (lf 1941677) (lf 1941677))) (node (node (lf 385055) (lf 98963563118603) (lf 7305676355290286866468) (lf 385055)) (node (lf 103915460010125) (lf 1116978477548617756) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 126450682921018) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563640414) (lf 101164197412872) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147925125) (lf 1026926274868150283) (lf 12752191592) (lf 12147925125)) (node (lf 103916265447573) (lf 900814490990870572) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909905947) (lf 1026926275673751616) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457325) (lf 693631315408535564) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 9329164374) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421873) (lf 900818887292551220) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 1117018059967332428) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 7674566191972782178324) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074084997) (lf 810742500255236140) (lf 7674566195271317061658) (lf 11074084997)) (node (lf 12282355879) (lf 8043600157037493141532) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1035927976699150390) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856716849) (lf 666607517547266056) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695903) (lf 1008906378532012043) (lf 765703203097755686) (lf 1695903)) (node (lf 11879702695) (lf 1035913683719208988) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1035951066443415610) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3482023) (lf 8191246156226359771144) (lf 3482023) (lf 3482023))) (node (node (lf 2214780937) (lf 981894679258415176) (lf 1071978769453793374) (lf 2214780937)) (node (lf 105015777091751) (lf 94566456410156) (lf 105015777091751) (lf 105015777091751)) (node (lf 794653) (lf 109959619117128) (lf 794653) (lf 794653)) (node (lf 3424567) (lf 855777397084340236) (lf 3424567) (lf 3424567))) (node (node (lf 4362346527) (lf 1026943867054456843) (lf 4362346527) (lf 4362346527)) (node (lf 9445602264933595480224) (lf 981883680853770292) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1062975421309026468) (lf 123152819290198) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3285391) (lf 104463537471508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 1008900880973791243) (lf 104463940255770) (lf 1630343)) (node (lf 101166882275492) (lf 1116978477548388380) (lf 101166882275492) (lf 101166882275492)) (node (lf 114362699792520) (lf 1026920778115612726) (lf 114362699792520) (lf 114362699792520)) (node (lf 1728691) (lf 855768600722751496) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 109955995090955) (lf 891803991590617126) (lf 11879456909)) (node (lf 62126769446929) (lf 9150395803058917769260) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794259) (lf 8265042170506912530496) (lf 1794259) (lf 1794259)) (node (lf 3260687) (lf 6272559594774731063308) (lf 3260687) (lf 3260687))) (node (node (lf 711654513434574986) (lf 119856096297036) (lf 122058542137432) (lf 711654513434574986)) (node (lf 16711622839) (lf 94566456623148) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 1008916275210747976) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 891817189219811340) (lf 3227973) (lf 3227973))) (node (node (lf 1008894837821505680) (lf 1117018060974129252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235342531) (lf 9150593965840568942644) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 9150593986731289870426) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 720658409657204758) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733698323546123) (lf 909828289865531414) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 6641602571436743295004) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 7379562420672666271798) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906660555) (lf 123153758945376) (lf 15906660555) (lf 15906660555))) (node (node (lf 81000834017446539126980612) (lf 98965375254580) (lf 999903581619077152) (lf 81000834017446539126980612)) (node (lf 1351106279510458404) (lf 981870486714155036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695823) (lf 109956934729786) (lf 1695823) (lf 1695823)) (node (lf 206716307161176) (lf 8781397851398063046664) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013756563) (lf 900825487919087680) (lf 104465416519728) (lf 12013756563)) (node (lf 12282388643) (lf 94566456180780) (lf 12282388643) (lf 12282388643)) (node (lf 6510288983) (lf 105561572687936) (lf 6510288983) (lf 6510288983)) (node (lf 3227943) (lf 675616916899020812) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 123154631229526) (lf 111057654448202) (lf 88521223348365)) (node (lf 864796144030826654) (lf 98964502691892) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668512) (lf 1008926169741606988) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211601) (lf 855768601528057876) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 1035913685262712860) (lf 936831191771381782) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 7379508363183486566428) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856897103) (lf 6272523563778688778248) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 98964502642699) (lf 7305703376888051138596) (lf 1187979)) (node (lf 8707655931444491223180) (lf 981870488190664732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 123151745466426) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 936853185225162760) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838659603) (lf 105560632983563) (lf 107764488405060) (lf 5838659603)) (node (lf 846777897163571348) (lf 981879282807177260) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610245066907) (lf 9150620994035402981440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 855771899526119436) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 1026940568519524363) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744825) (lf 8486403092794760036404) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139264549) (lf 126452293746764) (lf 57731139264549) (lf 57731139264549)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 94561892663307) (lf 828753601236353050) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 819740901605031964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 8265123229802647207990) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792661942320) (lf 6051207670890045292552) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1140957193) (lf 1035927978913873974) (lf 891813892429758502) (lf 1140957193)) (node (lf 12819226795) (lf 85770363600924) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 1035953265466703930) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178761) (lf 936823495189987336) (lf 3178761) (lf 3178761))) (node (node (lf 5972959253) (lf 109958679560199) (lf 107764890927172) (lf 5972959253)) (node (lf 135802505322663) (lf 9150566939844758159404) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 1035937872303800392) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440955) (lf 765688909446594572) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 123152819290123) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 98963563397172) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616135) (lf 125351842578518) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408241) (lf 891794097059708948) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13490004101) (lf 94567329038380) (lf 828753601639006240) (lf 13490004101)) (node (lf 101166882259080) (lf 8043645193033766928412) (lf 101166882259080) (lf 101166882259080)) (node (lf 12175202411205714526218) (lf 9150620988537844842550) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 6493974564656153624584) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 119856096297018) (lf 7305703380186586021930) (lf 14026940553)) (node (lf 11216124835161333661712) (lf 7379517379178834346028) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14698569875) (lf 9150485886046581620800) (lf 14698569875) (lf 14698569875)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073))) (node (node (lf 981871590588432522) (lf 125353654517836) (lf 130854635290728) (lf 981871590588432522)) (node (lf 16711688377) (lf 819754093328646196) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 1026930673720262728) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211591) (lf 104463000731660) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 125352782102539) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9150611980239078457396) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 9150612001129799385178) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506553) (lf 6272631657866327261206) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 85771235573788) (lf 101165136936982) (lf 1335429)) (node (lf 10773132750418740527108) (lf 7379472334386467536924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 8265006136212335362102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040681643) (lf 1035953267077333092) (lf 16040681643) (lf 16040681643))) (node (node (lf 702640716170477700) (lf 1008905279020367879) (lf 8781587015776552484896) (lf 702640716170477700)) (node (lf 97318390292645) (lf 85769423781916) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1035937872303685690) (lf 7449747535) (lf 7449747535)) (node (lf 140754200477880) (lf 855780695350837256) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3556941843) (lf 105562445021248) (lf 936845486496284720) (lf 3556941843)) (node (lf 29140480991253) (lf 8043645201829859950636) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769417) (lf 981890279399964736) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 6272586616372495335436) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 126452897726550) (lf 130849266532440) (lf 720662262378037388)) (node (lf 864796144030826654) (lf 8043645206227906461748) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 1117012562409111628) (lf 6913040483) (lf 6913040483)) (node (lf 3162451) (lf 8191048004439824875540) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1409392645) (lf 85771236016156) (lf 1071939182068957206) (lf 1409392645)) (node (lf 1368103) (lf 8412526031313100505116) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 1026920777310109750) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 630578720528236552) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 100064886734902) (lf 101166076330020) (lf 1695889)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 136347495612474) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 1071961174046523400) (lf 3162371) (lf 3162371))) (node (node (lf 819742003734659206) (lf 105562176995392) (lf 111063023157322) (lf 819742003734659206)) (node (lf 1499191) (lf 94565516804140) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 1116998269160849472) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375413) (lf 720652912099065868) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 119854284357639) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 98961818484788) (lf 106115557171361) (lf 106115557171361)) (node (lf 1603338648727339044) (lf 1008926169741606998) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3457381) (lf 104465953882132) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7231862348606289805445) (lf 900814488306286603) (lf 855777398023864346) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 900805692213379100) (lf 12416589991) (lf 12416589991)) (node (lf 99135754527527676485861384) (lf 9150566945342316298294) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059))) (node (node (lf 2214731785) (lf 1116992772206690358) (lf 999900283486847014) (lf 2214731785)) (node (lf 16040583343) (lf 7084360466799689891884) (lf 16040583343) (lf 16040583343)) (node (lf 114912791167120) (lf 126451354222650) (lf 114912791167120) (lf 114912791167120)) (node (lf 3178765) (lf 74773770731528) (lf 3178765) (lf 3178765))) (node (node (lf 1261056276323024904) (lf 1117002667811340360) (lf 999907981678854214) (lf 1261056276323024904)) (node (lf 9076653869361651925142) (lf 9150593961442522431532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 8265123239698251857992) (lf 69825498701855) (lf 69825498701855)) (node (lf 3350935) (lf 792710506137124876) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910173) (lf 1117015862219309152) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570617411) (lf 8412697181293080428596) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 1117019159478976598) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506545) (lf 5903651740395191353366) (lf 3506545) (lf 3506545)))) (node (node (node (lf 106507) (lf 94566456066055) (lf 7674638256163890004000) (lf 106507)) (node (lf 90067113590792198824411146) (lf 864776897878818844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 1116992771602710582) (lf 14698504387) (lf 14698504387)) (node (lf 8523800663) (lf 8191075019440519381000) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252833928) (lf 125353386082362) (lf 891813892698193962) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 8486322023603420708908) (lf 11879686289) (lf 11879686289)) (node (lf 14094467220) (lf 1008911876090331200) (lf 14094467220) (lf 14094467220)) (node (lf 3277083) (lf 666609716570521612) (lf 3277083) (lf 3277083))) (node (node (lf 2214830107) (lf 9329049676) (lf 936856480538820676) (lf 2214830107)) (node (lf 172627285327898) (lf 8486322028001467220020) (lf 172627285327898) (lf 172627285327898)) (node (lf 53332690018385) (lf 9150620998433449492552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375433) (lf 5903633724897170210836) (lf 3375433) (lf 3375433))) (node (node (lf 2886000675) (lf 126452897923174) (lf 2886000675) (lf 2886000675)) (node (lf 11953832472922519257092) (lf 1035926878798266420) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 1035947769519194202) (lf 66527500755045) (lf 66527500755045)) (node (lf 3416479) (lf 828753600967917590) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335431) (lf 85770967367708) (lf 999903580947988502) (lf 1335431)) (node (lf 15369281699) (lf 8264916049926136627228) (lf 15369281699) (lf 15369281699)) (node (lf 927851487757353094) (lf 9150449851752004452406) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857723052202) (lf 1117019159479058534) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 139275) (lf 1026919677798285323) (lf 1071944679627227168) (lf 139275)) (node (lf 130303739125925) (lf 1008892084881113116) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 5771984954) (lf 6375989319) (lf 6375989319)) (node (lf 2105581) (lf 891813890416492552) (lf 2105581) (lf 2105581))) (node (node (lf 10537312403) (lf 981890281211904064) (lf 111063426596938) (lf 10537312403)) (node (lf 169328347742228) (lf 900814489246040108) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 1008911877164236864) (lf 1794139) (lf 1794139)) (node (lf 3326251) (lf 7305604284502109274124) (lf 3326251) (lf 3326251))) (node (node (lf 846764701413179532) (lf 136347495612427) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 21475368992) (lf 864790092018352180) (lf 21475368992) (lf 21475368992)) (node (lf 15369789635) (lf 1117015860944044108) (lf 15369789635) (lf 15369789635)) (node (lf 3490135) (lf 828750302298767380) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630683653) (lf 85770362912779) (lf 6493974574551758274586) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 810733703289798684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 100064014467126) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 828743704423596040) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 100064618528822) (lf 104464611344420) (lf 1302663)) (node (lf 3154468903) (lf 8486529180390187106332) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 119854284357690) (lf 53331750395977) (lf 53331750395977)) (node (lf 3252619) (lf 8191237149027105013768) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 109960491532360) (lf 122058139484248) (lf 819742003734659206)) (node (lf 1396180759362289686) (lf 1008900880974135340) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 794715) (lf 1026930672914759752) (lf 794715) (lf 794715)) (node (lf 3506485) (lf 738667311682322444) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 1117012563684425818) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 1035926877187440692) (lf 141300197630113) (lf 141300197630113)) (node (lf 130307497435301) (lf 1117012562409111638) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457383) (lf 101165002588180) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 981879282806915079) (lf 909828290133966874) (lf 581639)) (node (lf 11879620745) (lf 1008892084880883740) (lf 11879620745) (lf 11879620745)) (node (lf 114912455598217) (lf 1008906379606097974) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023635) (lf 8191029983444245594120) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 100064014286859) (lf 909831589474156582) (lf 5436088337)) (node (lf 62126769446959) (lf 8264952087519248678956) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 136347898544186) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 5682263784414951669772) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 9060401228) (lf 111063425941578) (lf 85232590831888008332066826)) (node (lf 106115288719541) (lf 1026915281496997932) (lf 106115288719541) (lf 106115288719541)) (node (lf 105784551419033653416149022) (lf 9150566955237920948296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473729) (lf 909828289194442764) (lf 3473729) (lf 3473729))) (node (node (lf 123705863938193) (lf 1035953267681312868) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 981883683269722164) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 136347898544214) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424627) (lf 6493974572352735019030) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1155211) (lf 819754097556504628) (lf 104465953980448) (lf 1155211)) (node (lf 11611234467) (lf 900805693153017884) (lf 11611234467) (lf 11611234467)) (node (lf 5167996997) (lf 981890277923356730) (lf 5167996997) (lf 5167996997)) (node (lf 7986667575) (lf 6493992579054663139336) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 9060614202) (lf 104465013997610) (lf 5570256915)) (node (lf 3691421747) (lf 900814488306401324) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1116998268757835840) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 5682272791614206427148) (lf 3211553) (lf 3211553))) (node (node (lf 2214830101) (lf 136348770959436) (lf 909835983359918150) (lf 2214830101)) (node (lf 12953559213) (lf 864790088797077556) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 1117002667207360584) (lf 6510223393) (lf 6510223393)) (node (lf 3490121) (lf 7453160227091591118868) (lf 3490121) (lf 3490121))) (node (node (lf 15235063971) (lf 136347495825419) (lf 15235063971) (lf 15235063971)) (node (lf 15369543875) (lf 900819985864540214) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755017) (lf 8486529217773582450784) (lf 66527500755017) (lf 66527500755017)) (node (lf 3441023) (lf 747680008495218710) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p34349 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ea09cc063027146a604091a882d302040b441678102059a0b6c08102d9108e0338422884b019c21251db87c6476a8cfc065233d025e0c780968e2b1c5413c413d80c604f292dc06324b54b962d4802ea5c71ad435252e185261cf4393c7d50e4d04de03181b1026e4b7e080810d09e93e967d2817502e63bca7d2cf3302f23e9296ec04301c6499204bc07f01ca025a213c067084d4a8e0da856e8def4a8c37b43c981e6135a1e0c3c90d420f0296dc55316791e263ab87888de71fcc37952d980ee034c146803901154b5e081802ea5ab06c406551c980924722969c28d25a3034c92546e798a631542fa8c50847b017411e40ad8dce02b2967c04301c649b2966c0f5094e032a965c0f5259312a406552c785e6032a962c64709911db63b686cea5871f643b1876107454b061ea84708ee31dc4056524d857e493295fc76f0f0b1fd43c246e180b202b437087f30d9e01ac0019252a57b03c40f3434d869a0e6295dc065058e032a95cc33707314ade018808ea56b036424c92b48dd71bac05651cf8af6473a95ac43d0d7f016435f52b38dc202b2929d25304791f763fb87dd0cb54ac6369872e8ee31dc411f5261801e02b493086ba8e3b1eac38e47678fc61d9a957c1fb05611dd63ab87748dc71b8c05651cf815a132c8e786e0a55b48641d152ab8a9e3812954c2c9072909de03d8276a54f06b491d8375254b1ff43a6c7f70e994a8e3e3871aa4331fa43ae48038cda1a323a5d2190e951fa63f587e88dd31ba4056479f8f3e1ebc40152a182820c6a8f3c30106351c5638a91e705d14a7e08a84f4a4430e74910874aa53b48cc18c529b8cee154c355529986020c6294bc5f723754a561838374a4d7039493547f98ff61fe491d529386020dd43a587fb0fca1a32948c39903660f2a947c4ab01951b0607186c0a48f02cc05c9246a51b018c0de8349026d4a2e180928a8e2f09e405692610e2d1c3e3f1870e8da71f8c369528b863208141ba52898ff61d2a943c0c707314a16919868ca4eb1c5c93a82eaa3bf01148ef5235a46a1a3236cc7f50db11cae39582ea813301fc04c46cd8d9a1fe43555283a35a1ec2940c3ef09e549ee03d805d03ee49ec13c92718e1a49be3fa87168ee349c4387471183c20f2a04cc0e901311c2e02e927a8d8301fc02180948d731c2c38886b90d821b3c3b9926e8dcb1b9405646bf815a1b8437286b90d7e1b3c3b8926fa4de01aa93fc7e30ee149f638887ab0ee549ee0fb823ca4f3022c17492778db249d63fa872ca4e7021425280caa4e31f8c37247338d821cca937c005082549b603f8098a4d701fc0c79246a4d31f1c37b526788b2101a932c07f012d496692c870aa4c71fcc38546f58fea1bd23b6c7f30ed949863fa86e2a4bf06cc16483b1072905ae040816aa4bb0e6416483caa4b7040409b52598fe61b3a92bc6c10e2149560f08590a4a71c4405686c10dd149461a4924f875a0e420b7c08102dd49360fb823a82df04240b7524b85d21cae056872b0fe61b82924c3dd0b81491e0258094a48b02cc921c0b507311f4e1b386968d8f1b1c3e952418cda1aa48d7868aa423100427951b3810205ba3a4c66d23650e4e259858a87230e4c06283908d971b2c3a44205a4221d2a101c203040a19a291fc4090b2a17ca91ed21f245f48bc3fc523b8cda1aaa906d20d0e9548e618092378d1e48d618d92338fce1ce63fb87388d8b1fa436292318eba0e72917c6cd0fca1a3a916c2d9073948ae184832ea45303242b65227822a0c6a1b2c6830d620d9434c52258cda1a3a911c1fd005d48863668758a43f19e4355521d83a60e7a90dc12509e948663668759073d485e1cf833f242b1d643a1c7fb0e851cee39d839f0d8a1d72909c7f924231fec39b520f85fe0c6a3efc133067d1bbe3ef865a8d931b24377520d8ff61f92905c1e10b2548263628747067d1e663fd8798a40f1fac39d52058266141a901c2cf0505074617381d10745480632e91ff8d5e1a523b2c3f7001e1d943f986b6a3fb1a9c32584dd8ff21fec3e644d389a602dc26e51fb8cf20cf28fcc1fb05360a0a8fbc325020a04a28e3c3e3238d47d61b491f386fa0cb28f8c101025136ae8f88dab0bea18046d64dab9b6217dc6d551f19b4e36942fd8da2a3df32946558601195147ae8f58ecf086a3b128f6c6af0d3947ae8f08ed308723b0a8f4c2eb0e16479e3f9872aa3cb0dfc35251e3816e031c0f351e1889610cc764441f80ce107a8efc06101d601ca8eec0bd018600ba0fec1fd03fe19a28edc067095a107a8ecc0670d2a1a0421351d7896e032a8eac6b10d3907b6340869a83d307b405981e8a3a703c417d51d1898e1db48e7c7f30f1947361658640a38f021425684788b13162435245838b061a922b4c08507ba471a210c4a700ce11641ed84208acb15a40638564a39706d42c284a90ad5472603080ef08be01ca8e3c4a508f14716253845d083d470e339851b0d1d47061c386a4a37f0e0435251bd84020a0a8ddc68d0b6e46e63f387b38fee1eca8dbc6670cbe06dc0dc8356a36b133c26880caa3671a348d8c6a9235f1f948d6c7fb0ff146ae33885150d1d46a60888168a34f19cc34751a589d213ac01751a385c619428d0c30706e5467e10082cd049d46768ce8c230a2e310a8cec50d0a22309a8cdc2e3051d466626084c51b3d) (ReplayFast.packedGroup 6 0x3cbe7978f8ea41319cca034f2fa7ea3e840bc8f2ea08748243ff4f8f9f1e410aa04d405067d501e19f868f280b1b2c3f85403a626187aa00c673060e4ffe18d93fda3c20cfa9fdc07f0102066a9fcc023017204fa791c17d02e63c8a9cfc37f273d4fde35886989f1f3e3c0be8f1ca7eb05cc0ba8eeca7e705e479b4207840e082433453f18ada02cc26c53ef89320f5420b93eda57e11c29f5c0f509b14fa606980dd1c554f9e073829924d94f9633a86a8a7c706cc06553e181e24f7e0da80caa7bb12d42124297858a0a5c9edc1fb05054f6616483b1071d4f5e8d293b8a7ab011c03953d38c0a18046ba53d18bf617fc2fb8d6ea79f18b46bd47f98ff21f92874d19721d217548c353cd8c0216ec8dc868ca79719349e4c6c70fd94f1e9b091a6a78b3bdc0a58edca05b11e4311502b81e6039477a4343a05640b42e88ffa86770cec32a8342a78714a42365025889a110c812471f8f5a1c7a9e0c5e5049d4efe04182cf01954ef635d86d0a777015401753b98b4a4ede3428668a76b0ae40f9828704f14ece25085cf082549de93b82eaa76306dc084813ea75f12cc21253ad86120e1419753ab854a039c93653a9a40e1d729d2d3a507954e9e25b91cca74b4c542c953a38b2e16da9d0c5d90eae1ec29cfc2f507954e761b791d4a737089419653998d621a929cbc10302cd4e5633185c0a727139c279539185a247e29c7c4b70c814e3607484d8a717197c27953898e461f3a9c3c6950cba170a9c2c74106314e0e0e2858e92e3195c2da452b8ab214aa418c83112e126ce27384f6906320c42a089b32703139c27a537f880213e29bec6b30b154dee17f833ea6f30df435248fd86120cc2451c37d065d20c64188115024a228c47e9371a6e24dde3a7920723cd4dd62a68536a6e7167430d537180f201ec1bb536f83c20f129b6c2cf07294dae1f785b4a6d3048c27b53678b42167c017536589ce14d29b1d35f0b214d8690c839ea6bf077c0ec80ca906320c42a48970a6bb0494199535b85c60a429acc22d06594d5e2ce85c2a6ab0c041bc535385ea0f0a9a8c7e90d1d0dee183837aa69f01743b9927f24ae1b94004823ca69b03a40279264a6970f5421e934988261db63b6806aa68f00d406c844900d54d162d1861aa68706dc0848166a68314bc8d4533f8c86173c31c533d820606bc0c38166a60b0f6c98253098c4a4c2293ac28703e649d299dc04f24d94ce60d883b103d54cde0d981eaa5cb16ac97245db8bb61784334533587ce0f943345259870a0cb21dfd25904790ee61df83b90d490ece1d383b30d494cce1d8933183660e52997c65d0d2d4cb6184832ca65712cc2135329892a1eba993c04b24d94c962c281eaa6470ed43525321837e04fa98fd21507394c762ce85c0a6370bd436052d580c64b5298cc0c503c94c5e2cb85b8a62b0b240e092caa3af07048eb47fb83e609e43fd8218a6271904988c5a30c414c3e2c084c6a61b1eb4389530b857617443228638a3af0b5c8eb53098b3a1882983c5a30bdd4c16259841ea6070c041b95301890e023297fc4a7083d4bf618c92fb8e721d6c1ce52f98a7615ba154c0b501660e52153c2a9054e1a921d7c3af0d494bde0168406a3d347a411e52f5a39213e2979c02904694bc608e821d005d4bbe1ed8426a5db14fc0af41fd83fa08d2975c6d300d54ba616b8640a5a70f4c2da52cd879e104a157c2d7096a032a155c2af0d460aaa960c627055949d615c927504f14ade16b8394a56b1e3426352b381ca49b2953c3db080d196e365865a8e2b0a2415c807b0fd6000c38a52938c4e0ac293ec0f303cd49ee3b0839e87bf0f841ef8668a4f306ac3d7525385ae0e5a8f0c7430e6d1fee38387188fef034c01c828d0fd51fd62a0815e86b7040497440978096025a1a9c3530cc20d6a3f9d27d08251c5615c87148fd701dc93c47e380ee4b4a3f0c05d24a51dc602e87708fb719cc94947d580fa4ad23e5c1a9254d1ae602f86b88f9301f496047c780ce4b323e1c077256d1f0615f927a8f7f11348f0406b80b201aa11dc05d0475023e03b808e84f301ec13c415f80f2057a209c05f0825022e03b808a88df01f4237441180be104220bc05f082d105602f8414847f017411f413580b604d2236c07d08d9023603b808c84f701ec13d447180fa11c2377c7eb0ddd1ef63f587bc8f3b1fac3ce477b8fd61dea3a3c7eb0e8d1ed63f587b48f171fdc3c547238fee1c8a35ec7e30d791c1e3f1870689cb1fcc27247af8fe64aca35bc7f30d6d1e0e3f987c28ec71fcc3c147618ec61d823aac7630ea91d063b187408e531d8c39446f18ec61bc23d0c7af0f411dfe3d7877e8f771f543df477d8faa1df23dbc7d50f6d1e5e3fd87968eaf1fec3dd46c38eae1b0a3d6c7570f951eae3ab87c08f531d5c3d647958eae1e523b5c7570ed51e963d587c88e131eac38447a38f8e1ea2381c7c70e051aee3fa86ba8e0b1fd4382465b8fc2196a3cbc7db0cb5152e3d1854a8d871e942a544e58f2e1392007c6c3001d1af635e800e8d771aec00746b78d6e003a926c05d24994ba6194805102514b9e3408694a407020c90151f780a247da8fcc08323f1471603391c488f3021423c409d80fe0272127c065049d0a0e0418282a37b020c8de413f80c604fa039c06100e5025603f8094813701fc04d413b80c6)) (q (ReplayFast.packedGroup 6 0x15b2752c0c3017e018c7529467029651a62b69014a8cf030c05f856d227d3a9606180bf00c215b475254659d46052472b54638282395a7cfcf9f028e05347bd4f9f9f3e050c7f0546180c23aca9fbc0c1017e019403183530d064fdc1ca545fa43e51761ce945b8ec22012a2cc7390635515e16c8268a103019c0318061201a3a7c0a39080a8ab0194031830906b1420e031806120223a840a39082a8a7166c2f746198c2e18642f4545185761f8235cc6b90479485e0d49216a89f48541cf544d8cc6199c105544b821e04140cc5449879e10b4208544783e25116161823ca887131c97587908087010c0718072804300640108027005a51068d284f6a87f168c311543d8c7a168c2f4434d85a60d32a1dc3dd08f114be29791b2a873016c0d686e8a86f0fac33454358a62471aa19c05308ce101aa18c18d272d50be20280510b8d50b60e9942ba6c21a42a14c0630272008c06554278fce1ecc2da54258cde1a2aa11c6011005479635991e48fa71a0c3e9431d8cae0c72a10c3f50c0a16d2a0fc601283e1edc2db86530cae1a34919831ca83f1cf43f6831d0caa1a32a0ec4e70b0a14dc99e9380a83706cc9df54198cda1a2a993c6a303364c9c0cc53918b3a4c249c8861aa82f166c2e05411861a0484199540d809e0272988c08501064c429c2c2d90c99470e3da87d0a20f1a049fb47b9a70a1ee2856c07f01065032830c82100fe020c17a8225055540fe11283349f6710042324821904240fc47a8f11102e150c7d943bf877e01aa81fc53f1f6741344774effa1fa3d941449108908f1e6428348219022208435988470d32220e05e80bb010a020c32e86811ef1211e4108f11108e204443a883d00fe02044bf8089209a26fc0ae8f1a90bb275c826853f137d20864088eff1f6620841c080bd017201fc0418081209a066c42e85671ec643ec14491250762441a410cfb31dfe20448268821017a02e404089890ace220a7d9c0850102153429c8eff1f6540ee260864a9f6726244c78551134d3bfe7d9854d1dfe3ed604280810a713ece40880bd017602e41cc856d22493e6634086969dff3bfc4d6855313893bfe2a7855913b9220e0ae9060908f211c4418825209a3c4a412d04d103b20942a0881c93a346b435448839e2223243398f110702021403f80830102067408a8125113a479c3a087f12612220c4e848478a8e3bfc82688470a7e2092423d04d00fe02041c0819d022a049429f8895108e470a7c4c62b0c453de6320862290a318ac354484d9f3e3e340ba8eea908f1f9c39c91e690234fe440888511f1221348268863108e3c4429f8868908f41344318369108e02044058f79023205747ba813310b93e2e3f8868e9f130bd44814f138a92150c4b3490386fe01fc041929291f71edc39e48838d1a18048d5899490a320441b78f8900fe020c45b88510ce6240c44187e70d1a180417a88fb04520aaa441c81110a20dbc7c488b71e26205c39c836911063e1e17f811906353de6011801306d204a2789cf11282223d41068f13022a0ca444182ff063a1d043f891c29e270dfc409c07f01020672408c36f1f124fe44088813116d3c461c0807f01025062409c673010a008c009808306d2220c17f88130252205c08c831b0e6e1e6482688ef11da145409984e10a0e3de47bf85291f0d204e44182ff00fe02041c093fb03c223d48e187e70e72505c18d48119026204277fd04d0a7e230a409c36907024fec1dd83ad10263bfc03f808321da0a347a34eff86d20e049fd83bb075a204c04190a5010a020c1428013004a3bfa409c285010a01fc0098083004a40f477f8f3890230da414280850026020c012881307760eb44088f8b1e22008c009812900fe05747898eed05123ed27c5c3ad0046004c09480830102415c0ae8fb31e27413408c88949e233c647898effa61208d2408c08501064c24408828500fe004c0418025046a20b41088f392149204e1b4836f1f1202140418eff102620443398307261220b410892990e6e1d0c19f813310413bfe011801306d204a49fc807f01023cac7cc8f871f163bfc0a08f109f330da40ae904d112a0574011801302520a14042807f010600949848119046a26c41088f9902ea3b8a7c5c289051605f481f825d20753e1e03f80811dbe0a241458f8b04ba3e1a468c6730cde234281ec28b050e3d427cdc7e70e724a6278cc07f01020a2c1438f189e733ce414490ac9e57020c81e8f2b02ea05e47cd4f2ba07a01fc0418ee702e63caaa0cc1e10335505e08a819ca82b3dd476e81751eed503e720814b1f8d412e33f87de9f13241c7c4904b107a05744df904d810a0204a09504b8702021404093fb03c2275c29f94149f1301fc0408f89107a0e041b488ad282e504443a940f010a020c7898211261227aa789c07f01060204789904b05124132a0bc369115a08349455415937e504e273853aa8230e0403f808301020aaca07c3bb03353e26a07941102e201fc0118013010602041b48129115a046476f8f8705163e22a08c17100fe008c0098083010209741b48129115a046476f8f8b05123e22a07c87500fe020ca06887506fe01fc041825d2525503617a82aa9f1f0e0c7c7540b8d3e500aa03c6c70c9540f603f808301023c5c81e817d1f115016018934b89324d2a9fac33f280a1a327c7c2250565) (ReplayFast.packedGroup 6 0x4f1c3f285752a215646ac885450a8e2a4aacac1152701564eac98cf70a9229c2ac9c5450a8e29aaac8cd9b0a922ad2ac7d58f1b42152455e558f8a8a151c54d558d9c0a562e2a28da8ab0f561cac4cbbb0a9228d2ac3c5450a8e28c2ac2cbbd0a9228daac1c4e72b030154abfc05109ed1b16362868caafb08447f445f18fce04642f8557b881e17fc288868f0fda1eec2eb557984224a5e2cb866f252d55de17f867d0f2d23ee47d831eaaeb1a141ac55618d0a5582ab9c211253b4a748d355598cde5562ab8c04d013955be108956d85fe0c62a1bc3e9286d55ae106947aaad3084418f556789461caaab2c2d90559558e252858aaac3092c2f7555f8b6a46e4a0c555d8ce2343a919d2330d15556e13792dd056955662fb868caaaf49ec40255558cda19d470a529d85fe4a72aa9c21b0559554634085f2aa9f479c18d82ff180d541e1bf9506aa9b0574542554ba3d61a3aaa4c085234a13cc27a83dd023e00baaa3d2330d21551630086051761550e3008605151153de042802f025253daaa0c51b0a3a358aa9fc0c7072d4b5e04284f309ea0f7496b553d8aa636e2a9dc74f26a319b49a8553986c60d4a9ccc37f273154de0818128aa6b522c4ab490da9162432a99c1b9072954c635786a4aa5f19e4354552d849617b2102c205260554ae401920d260549268f3923310050fae1f59248aa5308240fd85c2aa0354043ff55278bf65092a92d2130d51548e303868aa48318b42fd9240aa4303cc26d551fa53a1a42a8ec73b241d546e300864caa33166ca8a55178cea18b435355158d0217a28f5c5f10fcd1efe8f587beaa2715646e25511a35a487aa87d2190d19543606281eaaa174d541029298aa131fe4347550785ea0ad2a82d1ad2951520ea4191a6aa0719b433b8bd0846708cc2e355018fd2200a444d48b1111172611485c8a9ff08a42e154fd88b609a2a7dd295298f4a9435454ab8cda19cc5be4ed58bea3b52a21c0db288550b628d942ca47b19e491e52f184564bc23f5c0d30fd54e862fa93a0a94317dca63503d8cea52aa79cd03d1e714fc625493f0a67f128499f471581a61c5299cc0f126714c8e01c93228d77017435d5495a92a52829c8c6a327214f4e2fb93d2a6030354980452b89c214aa23dc49108f515ae0dd856aa96b00dca5a54f9836204e21a6c1bd06994fa606c93e8a78317d49d1537385aa4f023e1c0cf0f854d063129372822306ec08851f9859e47e28dec1bb26810b3616691bc92cb14fc2a28964905320a42a48968a9ef0f7427b54f5a9e223e2a79c5d50d7153c603c807b26a953be25b94ed85a2032aa75c211052553a61bb8880a9cf226c2a2888ca9cb13cca71c65f0d29538633285eea9bf167431285c2a7e719449e48690a5fb199c1ac504981d2026a35cd2fd0d713c9679293f32091537633d86710cee388aa4bc0f501e21632a40c6030bfa181c70a51eba90247aa3dfd4811da61efc76b5481a92e52029e8c5f50c0618046bb452f9ae24f446b64111822214baa6dc27f056553662738536a9af06ec9cb54d58b4e00baa69c3db25fd11ee1e8847b08d914ce0888533236515ae25785310ad55346084928ca99f07e412754cd8c5a1aa43ff87470f7a0cf432b85d8a743165c9d1862d2741532e03c80fd03524982a64c1e723ca0792a63c66f0b2e509ea13868ca88b1754a2254c58db61c1c10c522fa45e1a9aa61c70d0479530636286908acf147c2b354bf8a6205a2792c17d02e63c92a5ec66309e952ee08a84f8a9730b8c1d154b784ba170a0c9c1930d4952d60be94b48d7701ec0fb86baa96b034404654b387de26caa58c65f09e952be9e4864aa6470a3404743bd877a4c8aa56c1f1047552ae31685d6a95318b49f25479a8f2114aa53c1471f45524e338868ea917522ca4954a58872111475c54a38d661a941db858ea94352848b9845122e952862238449230d5256218843d087645f2a49c06700c252543df94a129263b0aa50c43908763b4aa4ad4a1292a524aa50c06700c247ac76b549f83ee1f82a4ec1472069526e108831f293323ec2dd54978876525621e843723251c2e15f870aa927019ca4054918ff2200aa47c7050e595236764842d1d81522e05884290186135aa44c38f1d55521e3399485a50a483aa41c7e70e72483aa40d481089a113c8c35481a30211448c1547f8a6250eaa3ec7970fc951ee2cd85c2a8f31dfc3f745f18e720c7a2f6c5f10cba17b2822c43b22693cc6a3c904502f23cc2a3cc17d02e63c7aa3bc1471f0151d633686a6a8e707c4a28547187aa11b2a37c871115208444f354678e720c62732c5970b6938a67148e3d1c4e05d471d4e299c5238ac0bc8e649c5305f40b98e28a8c308442dd53f78e76479a9a4c36727ed4bf6006800326913fa617f92fc9dab1ee49d14ea580ce018476c85d51d8939dea338ea506de39dc75280c1017e0d9c1cb91669cef39dc76a94611cbe018c05f80b103d6054c7f4546186de3a9276acea506de39dc2808ea506ce019c05f80c1072e455a72fc06700c6018476a8e5f0a023b1a73bcea500c2262ca378ed528c2246405f80b100c2074c0f58e76a8c3018c0308e5f029251841d68e76a8df3a941b7898b123251bc05f80b100c6074c0f58fe8a8df24644c580bf016207ac0e9814b213151b633a946b8c5a47f2a33c0c3017e))) (q (q (ReplayFast.packedGroup 6 0x3cf679e8287051a3d3279ecf3d051242a2b8fc539095215b2b8ec65f2bc95c6e8ed85ecad870594b615719858a0b2c30e5717858a0a0ab23c0b32c8d5c560db8138ae2701542e0530180764c02b88c1b923655c3e1ee802eae1b0324141570bae123ea4a3b8e46ae1339d472e814d1fcd39d60a081431ce95c1e1f48478ad4f0d641aa81bd02711cee39d8318ad0f02ccb4345278e9a1f742938374ac3b5374b534161ac3a14ea089c161033206c408957058cf24deab81c13906a55c062178ec4adff55b48f0937aadfb058c29b56dda0263a8c0a39084a81319b4a0492249f8f5b747e356fb8d0a5bbc33447d585721f52b7cc3db2de1580628d9600adef0d64b7ac10d0cd15bce21a844f1d3d5bc6185830d005d5bbe18796eead8b019406096c4addf0c4401744d5895213528d8c66d236148be336922eaddb0b5412756eb89ce14ec0c69380add3154c6df56e78d564a941bb56e5a8220ccc185802eadc727644e1854f13455b868d2802f023e13d2b6fc66706a9531ea638376adbb40740a18eb0adb71a1c33456d982c614eab6bc7470ffd5b5663f855918f9041608281070cd1312e3368c4aada702dc06381eaada30c441aa56cf836a15b2b66c20525315b2e18082ff18095b262ce94ff8c4e53fab63cf9b10055b1603180bf072a0d4ab61c4ef0a6d587e3378dd8aa031a34401961ea8eb5404a3a56c18c4e4792b5fc4b308cd5af63008748ad77199c27956b98d3e163aa4cd49906315ade5d4854117495ad633686711bb95ace336867318e95ac62fb860117e5574610895d0ad5f15045e056ad97be15045e256ab81d24ceab54c6af0fa55a9e33a8dd6ad4b02d40598396ad4715046fc56a1a67613dab4fc07304c95a761ed8422ad372fe43018bb2ad3309b49ea82669c3f17e470f49458a822512b3ec6772cf948162ac9204ad2f04cc80956958a9a487aae9c2112ba55a4eb3b832ca40b1384902569187de5282b47cb6504222fe2625c6770cf2312ab46d45b0d515a2eaab952ead131a048ff5687816e15ba366c54d0d995a1628a8dc2ad0715145de56658a7e5992b40c545186559fe936819a8f731ee42db54d58cc613a4af245a58b4a5352b17c5a72c5d59f68d685590d5559ee2a08da08f3f19dc099921f0a0f1e7c28355098cda54229a8d29b26a21ffa423c8470fc9598617191a30afe0e8a3dac7b5240e0c7c18c81150cae598427b567987de13e2b12c2ff2c4959de10e822b005d59d6342824b0b4a106c2f751bba37608348fa56738e461d6ab13c6012c4d59c60708647057a1caab37c39f243246aab36c6790cfe372a4e8c9d10f991e6e18d879b0a0d1e8e05687a30abd59ae6c185591b4159a60998513081e40a2b33c15b0331441e1b79106accb1514597566386da1a6ab30c3ef0b71597e2a885531b79597629f8dfaa5b7154496d565ba43e484cab6562584225892961d2c30ca1596617191a32caf59241ce53a9a43a4ea418d565585f609a2b29c41907d95946092819eac9f151469f564da66a109ab25c0b70ad946c68d8868eac931b1c3af5647818e1352b22c10d0275590e07981eb2c83031c26c563fa56658f6027819cac771a7c34a563986ce1a6ab1bc6751a9d58d6171864cac6718b43265631834e565a356c7fd0d59549eaf393c92a4d58be12285eeac5b18ac2a69474ac57074c1d152b383324acc0ce5629809209a29dbc59b276d589e17186c4ac4b4b8418c54cd8cf25332b11c2372c430bfc339833cac3f19bc5fb561d895e15b2b0dc66d0ce619bc6385619898613145d256178a3a2eaab0ac22d0665584e30385fd17e958462a28bc4ac1f049427c539589e61a7c9ca560dac1a2f7c2a78bd2ac1b154c2a88bc6ac170f1412e83c6ab7b5814ade56098c0e2ebab03d26d033d58162a2853f1771580e05780b903d64feab00c5150a3a352aaffd5ff22c6160484755ff8af215dc84555fda11a45842bd916698271a3c3398671182557ee2a2853f186557e6171839cabef15046f255f58ce219cc62155f38a8a36d2af8c5451b6157be3369236abdb094c34b4d818a8a3602af5c6850496166c2f5522789be1964913545da8ba1aa2a03c7ed0982181ca0355e98ab251d29e5d3cb1005579e31685fb0c9557962f785eb2bc712d420f54af898a181ca578802abc35174a9755df850e1932913d22709ed57765a485411661576e627854118694fce30393f2abb351848e191a2abaf103c81e55d584221804ae9c66d2ba11e6e39c879aaafb0b8cabe5547aa8e0c7aae8c80328cf46ec3f3865728cd1ee632a87b8ab9f012c04a55cd84360acaa9ec5512a79572e2a2853f1b21572608c81cb2a39571e5ee85411785367eae385410a7e367aae3cde70a8a365aae2c2590bd9570e34285a70cd157062ac85511b9156feadf8de70a862aeaadfc53f0a8e2ac2adecbbb0a822f52adbd5b70a7e56ee2a28d98ab730bfc91b55b79b4215046f455b5ab6a33dc2a08d10ab6b14fc2a28cf4ab67366c2a08de0ab63469427955af8896111421c9170ab5b15646e155aba3721a2aad4c3dd2b4f014c20355a589ce13cc1ee840700a613d2ad1c5a1043e170aad0c545156d567e56185491b4d547e32a951eab3b567454c8545157556762a485471b3d566eaca920eab2f0374a39457dab2e15f42b99599873e516c90f5597a34e) (ReplayFast.packedGroup 6 0x7b434d8b350cbe17d427984011665470e8e18b3906da4cbc5998b370bea5b8e0f68b34a65f0db411696e3065a1a8c350932f0b855b8e33086650d2e1a7c2e151c3a3865d74b7157638a1a4d42baec22d0b36171459b97278c0e100458e51c3a3862cd2b71cb330c022cdaae8c5a30cd1470e2fd8b36957704949d64ab5824a4e023d3c55f02be1bd43d34a718c5a17ec3a44a3589820fd4415c64b238616d2245ca7109164e7455d448b90561894538882b09162ad455c86891469551e1258398a3eb130489e4a359576180451a8627143d28d655d88030fce1d3433695d1146a47d48c6866714be292494a949102b614842a69546891729c41068625156a5b8c55b9107157619b455c93cd0c02189c50f8a912ba228d41b4822b013a122c7b256e3a5922ae2af7c24b0d0a168c2f555478a6e2aa2a3cc27126054f261c683c0a6af51e4345518d86fa4632415ca71273a20ac52f530589822a42415c82b156a29c498287e70e724d5c106822d279146ee1be822d231920ae5388abb0cda4c143f291ad105646ec354545988ee14d28ddcabb0cda516455c8a1f2ba228d48dd93050fce1d34315862d156e168c30e8a5f289309c41b951bb8cae0bf48dd482b94e22ae4a2c8abb0cda4c143f28743235a1f9c3a68739105607d41bf82f52892541c156827104fe297c3a494a9260618ac55b8a350b464d141b4939b265a0cd417e8661061a2924025833d005e08dc1f185f2a8d3092c1335449841a0894a2454599576516455a86011571516698287e70e724d5c106822d28914c169828ab7273a2aec40195590bfe2ad45418a910a825d74554544994be4f2694c8a34a60b441c55d88031572181c3008a832e4e2ad2964d4a925064f02962c35f245546361af932ca1cf01547a650998baa174489a50438cf2410c90f503381c24b12007c775001d3fce24f94489cef03bc03081c12591397e24c83d50821272622c930484130a0c104861a9387167430e49bba1ce1d6a4c2c1471fe52606338923887f31d9c1fc495f8cee410c94d48eb9302257c4c288eb137654224c2c98103ea23ac2869381130926064af88eb1302267473b89bba70227224c0c1f50aa639dc9c0853f1375257e47581f52702270a475c1f5130207d4475898511d6272473b895f137614fc0fa495f83ea1434a8448eb818602fc2b6895f11d6397c73b84e70a6e07d403193c928b220e48c68187213240caa2cc54703e94f2672f850d09ce14dc0319033003a004409481872133051c84c48eb9cee0454448899d11d64f2418095ee92bf07d42a9895ea793146c0fa53bda426479a8c6c50f03e9244e2a289128fe712840f887f2938714fc4e150e78e9a408a4c2c53f1309408e180837492bf15144af49818a8a2602462c8c513f9274e0ad9294939307d4b7185530aa226124c5c06700ca018c8118ff90baa406a462c4c312f507d60fa898a904f4f2434641f583ea272446289d300ce01942f6862b0a2a209a7f3c141073d27662ce8625080217024e6c20d2a8d2486332865d06b107d60fa88c513a6030c05f89d90ada27342e580c30182019c31692410c8213fc280918c8f2f0c043cb48998e720c049138796904f23144e991b113b107d646289d300ce018c0fa8515205107d69de88c513a6018c030851528b23f9cb8581f506d224840e58125104d07d60318061118a274c28a8e5d21ce4ef4a2c8fe701ae5c24a458671113248dcaa581f5006601ac36789d924c651148d8545980c602fc05881eb075a40729dec063018602fc80984fd28d1439e0318065118a274c28a8ffc9ff74ef403548c580ce01940318e77118a262c8738ffb09fa3ff2873ce771316231403380650a0613fc87348c5a8b24d244625459a8b204cc4c5545980ca0184a2c889906da09ac112806500c209b406080b100ce018c80b900d0ba6272488382faa8b34d24462976306de02c405f81eb118a0bfc060806300c227641cb867926f639647f18745029a5162bb1c06500c209ac10689d92dff19e4b7f5761860e0cf2a2ac68528a95d7e03380650bd95d762009392ae4f1004a0b53a18cea4e8292ac6b324a94c8e0699322a9f318a4b93540f820253e29ebc02d27ad485e0d192168edb050ca0740038006003424c843d0eda10423f9c5d50fe65112badc04500e55d6633885150d154e6e1c1939aaeaf0e0c352575581e64a3aba9c20d0b755d4694f91e6ae9f4d84346574d86025d2e08c9236ae930b2c9f04fbf9f7e3a8c0a190128ff31fe4a0c57478102021429d5701a92a3af4b808ed6ae8b148491d57438b365d06342824b2bc95cfe2cf83ff0b815cf675191411ec244dc8999405819e5012b9dc541194d5ce6332865d06ad5cde121820aae6b15044df49438a2a14744a1561d8cda5872b99c5e30cd15cc61c081e1033d5cbe2a6858eae5b07041ca572b8d0a17bab94c4e709d646cab93c5a10446170ab74c0b52a19587e0d791b29bcf5704b748de6a9bb16742e350a9a9ba587a08ec385033e066c08e90a8ae4b0c249dc5525aa4a4a62b91d0bb1eca0a2c87e54639f3e39c4a318e3eae43103c6ef571b87fe0082b87d70f19721504651570f8a7e151465050f1850e4c0a858c545195542a6040802ea14b0b34b8d4f578d42067a7a3cf3921da3d1c14690a49e9b0214b874f3d9e7a43c47ab828b2161)) (q (ReplayFast.packedGroup 6 0x2ec441940b0d2d272e05e80b913ea27e4bd791ed139615b44cc85531d8d5ebe05d80b906de0d9ca4457ad805a00ac18957ab86fa5042bd4c53b2f0e14d2bd3d7a71972151c52e57a78a8614fc52f57a58a8a152452f57a38106021498442338c521014119526581ce499251ac60314695a36b46839e8a1319dc099839d0a121d724ddc9bb073d5e8607593d4af3f46e49e0579dad622fac2fd8beca50b19cc942956caf37195c18c5799894a135abcbc1e10b1d2af62458abcaf2b07c415d823caf27124c263577f8b2e55dabb9c24f04c95d2607882b4adbf11f4a21560b8ce65d3aab2cac90bea2b32a79c0e901c6119aa6bc68506b9534e31394c58b461872a3fd1a1073a09c4ab2547787de2262a36c35506b206f4b7b8138a8d314eca6b8534a8cb08443dc52f7802e4bda9bcc0eb03cd4cb625b9748a5d70dc413351bd896e12bc9a2504181b20ae40f98033050e0ba4a4782169f471a8c0cd45078cee141c355470380a613ca380cfa30e021c0a803c54926453f5608181070a6d3f361b0932c9f5317d4a364fa382fa1c0a7cac4f31f23197cb6f4f2d894253ca74cc0cf00d5394e25384249c9748848d04e4986c651a23cec3f50b6914263a3879d067e196428448278b1603cc2c747318e623bc2403d3070c811fae77b8f9502ea3ea2398cfa302ea3e42381cf2d02e63c6a380c17920811bfe41386508dbb27ac43a8211115907fe01c828d298a4c8a068c1c50d660e6c2b880872ee60604380858f1c92393c06881250702390c3528e3b03fe261436e83ab1d323a0a36ed7731c9203440e286b307020f1c36e8e5902923ac236ec1471fa907fe0e286b31e220e04b0581c50d66164c2c780530c4e07fa151c0310fd507fe2df93ff003e00b40ff81fb080e13448eb862281a30344bb987011c92393c0e286b30b1e164c0298181073615c437f828506fe479436e898505460ca47e68e83078e04a40e08023003a040c8da8e4b056e068c17481d50e061cc236ec0d10072022c36e870303aa06840d193971c951bfebb98e491c9e201c37f89849c9f51940a981472025201e2b8839b2ee6060438081c50d66164c2c78e491c9e00e4403828b00a6394c0a381491d460eac7584e539faa394c72b8369025200a4b8b4fd582a6404c1d5901c900f0344403880b01164c5436e870303aa069472c81532039393e72481812ee60e6c2b88e831c9e0714bb987010d66163c02986ff07960f041be81c1025200a4bbf826d020a0b4c1a783988dff1c0402986b3065204a401493ff080216fc37f93910d493a0e7418153028e401a741ce831ca91bfe0e280d12ee61c0472486b30b1e164c0298181073615c42b4851f0a625694725862503464de40ea81290dfe03e437ac6f502bd393e74c89859c9e054c4c24e9981a24b643fb86dd014e1c0c0ea4e8382923a62727ce830292393a7e8c02902513f3602983290b7e5e4a7e2c54114393e5e1c086250d493e0e08281289f0303f40af4f7f8c7e0a0430e4e498e021acc0e2858f1c8f06fc722c1010271390e1c0819a840f081c1414701aee607143598701029e163cbca970a9c7712bca3f4701838a1acc38085928feb12bca1d4701aee61acc71d8e430e02068c0d38f832e2a3e5a380c6b301a25dcc0c087f51c7600c41cd857103aa4bac3804e43828e5e540a98f809c770714723858e8feb071404397310d6646f421494d32ee61fd472181531f991fd61cd80d1030215c4bb98e3b0346075437f87850fea3914723d7951c8d3916a6c8e490ad2127c72283d50a52120c23647f59f8a0e6c06881810ae25dcc71d81a303aa1bfc36c86f5006202347ea94d90ad21fd47bf81bd1fa204e407c815e9eff120c7bf47f5834603f43fa4fd588765e54a3b4e479c8e38e60a48e389f8b5dcc21494d31f893f467e8843d1c9214a47224fd19faa14a47e85795837e4ac627a84eb027138ee21494d31c763e4421d8f949f07069c0d28f829fb7081c9014e6ba5620ba2725ce4b1cd6051c7ed51bd8b1e46f427a4fc59c823f1421e8fcaaf27101c0158128af2303d426b578f8ba61ae2bc6c45929a5392e0a981491c955e2e339867118455e2605980c709ad5df600a977caf0f06ec0b35785837e04f27bacf75028e38eabc1c055005e0ffc9ff578180f601e478b577f8b7a4ffabbec02b080d5dee2039779805a00ac18983deaeef291c2a08a44aeeb0504775524b80f60ae4143924aaee70714359976eaee30ae4176576fa392164ab1cc6832c715db61c386272a615dae55b81d314e95da63578592abfb57fcafe571582125c528f8c04523e15d7607581eaae4f04f409d80b3002a01caab1c4ad07c6109a304c5d1288e1c4c3d58608a9874d3c209800b801600343f0530f88664c3a4e1c62513851aee35d94c28aab18c42aa86a6a8cf040409d532f837a04f28e1c5612ac614d2599c11524911ee659986530f712ccea33868c965b4cbc59c8b370c0217ec5998b350b36470c2e2820d1659470e9978b39166e1804b938b32965b4cbc59c8b2d23862b6cbae86712976552abb3c7f129255d96b3e87e529255d76596932f0a2a2ce29ffc05504694cbe59691c315b64cbc59886af0d2a197c335868309ea2bc408a82ff02664ffa997d1c315b62cec9978af105fe5b8e099895ea65f0d9c59b932f163a17f4b71532f966e) (q (ReplayFast.packedGroup 6 0x21a61c2812510252176830837d258a02e4057885d024a079a42ed06123760784826800310ba20b630089b10a8620b242ec9b90a8620da3eac00310de1804435435d817602e47d0400386ba217400180bd004e1f54213483d8d42580a3eac0bd004e000c3ea841e904301fc041869f0d420aca3ead1070faa1a04b3147d58d020d740118013209a4b9c34f86a10d361f54b01812909ea4dfc27c86630bd6095c05d80b9072a01fc0418025056221a49ff8e688fab1a0405e80bb010a020c34a869f26251aee14582891f590d7600180bd004e0d74b44842686bb25fc151d04d2e6904b63139310800704b400182a32f4604b476389f4854702f405d808501063a02001c00320c204b41ae80690d760a8c49a46bb825a02ec012824f00064fe41ae806901720e6c1c786bb0546236c33e87d51d223b2c50647d5800608b476342a38176009412780af05451aee05d8003073604b4012824f06ba01a405789f505470db4135826d044a0bea096c003025a0db44fc4273810a020ca1f41918cc219942f4412d86ba000c73e807f010604b41c182250c4e0aca096d3f9120e016405d80af010a01fc0418081104221d49f7893514020bec171905b21da442c7a8910d200a09d4139849907aa033c01894ca800702f405d8003025a1a1412588070bd904b61ae887f13ea28042fa97a313d5000e1ae887f115a236c17f805900d202e4042807f00ea008c009813f032220f40948119241e1cdc3a182a30d761f541d6812d1ef63ee47758fbb01fa000a3eac08500fe02047cf88830e623caca0a8f4707563e940d481470faa3e72151c013004604a405c813f015e0dc40f2946283230d7443f80b9004604fc05d82a306e206441c7907f028e402a0c8c371126a22b446d80b9004604fc71888b10322402c45bc1431f6d22c64098907022a239450642a382e20d7405c8023027e01a405d807f010600941cd86bb07024fec1d683b104da093c2e588b121ee440c7ae82b905120a8a458c35d010a01fc458900f280a3c22458c069010a01fc0a5973c825b0164042807f00ea02047ec905f1e364174096800382660f540678031087a000c7fd488380d2220c0a1814d1fad220e7ba8f8490ff3fe405d80b900fe0204798888327f6065c35081150fa60e3c8268e67117621fc47088b1134e242c18391e7112719fc09993fc90ff21fc05c8023027e22dc47689d711dd21fe05c8023027e224c43f88c311824fdc2ac8147203d224e472889513ae224a472c67923ce4fdc39b81470e864dea45dc8871176239449d830123ce478433c833f0266246a441cff9017202bc0f586af11061a52828c4e12aed3cc67fc80b9015e07947984ff9817602e41b28fa187321aea798c02301723cc47a19639027d3d0e03481512e113cc60098023025202ec05c8f432c7204fc1cb8f309e8f19f419e833f0ba6529a7a1c0b900460d941b7813f1f3d3cc67d081471ef93b2e2e885d32d1a051c80d4e9180b2021403f80750106020486290511e86437c7fc90dd214607cc067803101fa10f41ea8ffa9d131a04983486990d214fc4314e7f8ba63b2a1aed7a306b938c605d80b9072d1cc679887309c5b2cb42a088629397272c73f8e2d050e38c273fc289051639fa734c07f01063d1a4ebc1330ab2407a35dc8111cd10d761ae8e891d2227ac35d89d713e91aee05c8023027e3a4446d808500fe172c9a990f505b2097c12c8263223e39a449a89071c9644748058f5b219642d41ea812d0d7543d674893531402172c03f808329120a14155826104aa43d43e090caa91301fc0418875104224d417190ed2202098479c53ef817602e4410838ea6a702ec05c83989ef31984a704ead8f561c4a749cee30b663bba748c883017602f404280830d361a5412d869f100e187a744ce89017a02ec042808328161f4a744c9eb140217d44fa8e7d8d0a092c98349a1817602e41ca435d9cfa0d7405e80bb010a020c4d089f51d0319043e9869f0c3d268673e835d1342173c74485f514020d9405d80b9072a02f47404e89817a02ec05c89eb06ca0e54740c6411d6d39f61ae89a11cfa3a042e980850106188c331974712e615044da4e81817602f43204e7d8176009412780b907323a22719c0bd017602140418f7886bb02ec05c835d1c661a141cc4e33a60e0d7405d80b92a8d1dbe0138013080d0d764d0835d0ede4fe47194e67817a02e42b74e338b9602140408ead1cce39f472c8e331d6539f634091ff017a02e42b64e338a0614a49f749f98d0252223b7c68106ce27e21aec0bd017602e4057876f0d0a092cb95866528520d723b7ce9d0b9626844088371010a3ab41ea849901063a4c03f8e3311b60c549fc8e590266105c3b787730e0a495c3858e8904a6095c7408f39007207cc10b4e6980fe020c410837f05ea38bc34f82b09c5f0dfc9a949f9849617bc332835490230d8c40846bb857e07dc01c86ba939738bc73e828d1d2126864e589f91d3e5ec4ba389bf010239a44d097af1d555ec605d80b90cbe198c2f78eab068e0e62bd7c0bb0172241c1ca815d1e2220f24fcc68113f2522634b92538d3e4c424fcd10706ce02ec05c94889397272c76389f9017602e4012836f06ce093c74585d11d56494c7654ec793d6275e2fa8a009343283405e80b913ae15b47638553134127e60418085017a) (ReplayFast.packedGroup 6 0x3b843ba82530daa3a047714783877e096cbba8ee0826b1e0c09a46ed80460adc00e8e6705923bf401483ab05da093c31e80cb1df6172c7c78ef101561bb43ba8f9d086a1e0c20a4f9d9dea40ac0778ee1028e389a176c2ed075538b6778824f04a2172cae28ee31c4e38b477d4f8f87563e3c1648efc9f1f00ac79242c987560af416445dd8bba5cca1d5cee5057e3b9c15d8ee91dda0b0c77e82b71cce0e64999839506223b841d586152dee0d44bba8edc9f1b3bdc9e281531dd649447704f03834e3c0a7c2c4970942127477a8ef11de602143e34f7785964a3a7bac62b1ebb10242f6402187b600827a9c3bf1ea63b82733ce671dc23bb40de8edd1ea7052477b4f2b81b6037c7954f51803201ca000c2c300013d1e9e28e269e63037406c8f2b9dc20efc71342af857a0aba4ebc4511ded0bb64eb8eec85933ba412b8eea855f1914176423d80ce000c06593bf056e0b4c1648ee71dca3ba40fb82af047a1c4c3d6930a9e4b1794749c4b5084d39c607892d49cd312441e8846e98d709646358ee8877f0efc4cac25b1dd50efe77b8efb1cd20efc77a800300c226544fcc2d71dd926567339754877f3cac7348efb000603ac03083bf1de212d47928ee71ce239a47728efb05963ba40708649132a07dc15f8eef1dc63a4c020828713f2523c10c4e699cd23cae77b80491df603ac03991c908b63bd41df8ef09cd33bec7728efd1dde39a477b8445132a3caa734cefb0c8a39a2795cee31d261822792c4b501d60184a0d8eec855f000c2e985d11de20abc77e4f1985923bb2783c10b2de93c0e24a91ce931346d44c484971de9262615e84290ae246d477a86470996262431c4ecb932a3b8a763c3e323890f7e1ef93ba9d2306fc09c4e8181d640ac7138a011cfb00cc3b94e2d80664d2a3c1c5011ded1dce06d806a877f000c07580611c5a0f5477987830ee612c41df85d31dca0b54738c0cb1ccf06cc77643bf81d628040308493082a13f41df8ef89c5b38b43c1cefd0f0639a2716c0eb1402124c3b984130822174c28084fd1dca3b7477c82d5036212dca144773800603ac500806109261dcc93f92570f2239c47338ee91c5a38c2738d27f0f22280424984b71df215dc7188e699dd2399e1318eea9c63038432484ca9c5b15dc77c81b501960adc16882d51dce3b940fb85d3047931ae3c18efa940310cc77b49f9850e0baa4fac34b1dd51c7e16082790e3e18e24ebc3471dd526d603d949e93630034a2249ad850e1f02370c2bb00ba1f8439581ef03ee0a149018ee68003174400086e0932b098477549739dea1e0c77891c712e63bb24c4c7a50f2525ce77a87831de20f8c03381a1000625cc76f81a903563b7477c852d2ac604e409e80150b465bea4b9c5311df206b476e94d11dd50efe8eb8eec8003000400483be92d74c3411e47838c8e0af4070843509264cfc3c1878d12d525be77482bd01c210dc7968ee512de094c775496f9dd210dc323849301c23b8c019806b0daa1e544b5d0330a8a132a4b3cef708723bea4b1c43b1ded251e4a38ee1249e3bb24a3c1a327623b7a4a1d377204524fe1c38091033d24ee49d8ebd086e45da49dc42b08623b3a494c5431b21245e56285431be1213693681968e031c04426490fa99e09ba485d0851ce2052c7f048ed9c9e41fa472d1a718d523860a5815102a63dda46dc8db05160a1c78348db9e060a247f848c3884e4bbc1f2c3e509e5230606e927491770f3c9d948b18926160421984ca8dc30b0c370488f96e62bd41088c5a90ff168caa8487581de5d6a435c4a92c8e15b242ecd6b0a8a351a42cc6772c6d20de6108549148520b62209180904b087ca6f481d8ec20e723f5c24b04d911fe1718e4a800711fc001801a8fab469c90691a08a4b01fc0418f8e823b3c943f5401b803601fc0138013004a41347898875023a2072241c96f0a8226c2001c31508fe000c29286070faa120c03f8081106e2094792882c906f01fc0408fa3209a20dc49f8541128d20de200931c905b01fc0118013010204a43f588248907413424147d5800614942fd8601062a11fc3ea851513291f5605e80af00fe008c0098081209a1f540948fa327f61a8443f85930a2a135c200941713311f569bf89428a4b4134292447f90ba413443a904d038a000c05c80af105a079423f811510260e1c29286010c0e1f5441b892926fe243a3eac1150faa4dfc42c483785c621aa292c9b90a8225da23fd04d08fe120e2418541000626e430089b08907000c4bb860112dd11fe001882d209a071405d80af0106020441b847f0a82245c4bb85fb12e6166ca7f82fb165a0b8ca5c875b0a4a1ce48298f19063d11fe00180bb015e01fc48f89b912ce181c2fd8947136a166ca7f82fb10c60b8c241847f08023d4a41bc0af105a413400180bb010a223c48f89b90bf626d42cd94ff05f638b44c482e3106d223e057882d000602ec0428541122e25dc2fd89730b3653fc17d8b2d05c6258c41bc515222520b6bd180130046217444181e102524134042807f010220b44dc8977106e04644088f8d1f763bac294847d1f82472c7de482d91060784826882d0005220e826887f90fe25ac29f896690ff15042a289ac90d70e8c3ae87e910d521d644a8541111d21be33384f490d721ac2a091ab12c521ae8d5898890bb02e4057885d03ca))))) (q (q (q (ReplayFast.packedGroup 6 0x251c5e484f52c02045491c4947870a4d722dcc6e10d7e1a1432f8947026614548d587e70f6613cc1f78963198a16e44b38c9309ea1814a3390348b7316e432b940892cf083432f84f307fa100c27a89470cbe1a0434286e1026614544b18cc523561fbc36488f503ea0454092811f28ce05545c3802f202601a4ab9824506e209a417a8b0492c710046518c9309ea33242699467098240ba4a3c6e10ee61afa464c0dd0e551f2619f84ff243d1e0e8d0929504f21bdc0af4773860e1dc6099851528111b8635f86850dc2200c3f387b30ee2316c3b98af528ca2dcc1c286610cbe049427b833307de5d4a3b9c6851886197c28a877307de1f223b9c6851886197c3b985150ee2316c35f86e110061fb436387e70f661e0c3e4c4f7022a04945b9898118091e0e1c3868508060ff42dd820d18be1e0c3c4c62729a60ab431593848f0723240fa827f2dc11dce342862718be197c3b9812309e91dce3428c270d7e1b8440187ed0d8e1dcc315864b098230d23b9c1f529a64d1413f95488ee31a14376866b0cbe467427a8115024a2dccb6592368ddb197c90846e18d0a197c3768c5b24221b82376c6850c02317a370cc270c0e317a35fc6e117d20e1435f8661024a5852370c6bf0c4a1a1463182ff0cd6372c28a86bf0d1e1f9c39c956b06311afe702866b0cbe19843428c630d7e2fa41c281250666083427b83ef279a383a35fc4f505fe372c28a811506361d04bb346b98c0a16ea309c1c10ad9177e1188127066514f6314822928f514be16b93e2893b0184b7041c981ba072220bc381078d0efe1df90f3051642ca1dfc28d051242aa1d5c2cb05f50d4606f932885db0df496242eb8a5e4f4c9e88d7a83f319042588620815307e41ef4001800202a2164c3db083d00d601a84430ee508fe14282ea847b10dc3b941c9857a1b92000c0011dda4a347754135892610ac966410d8c4e0ad206cc0f51eed02ae257853108f1002e9a7800b082d000600080a99dba3d4c7a3400181b200044fc8efc800303640008f191dd1000606c80011dca0b4c77640019e6202a40848edf00f202ac77c84a30002389c1768f3128e63b2a000c0a90002275c77d400180023bea055c0ab1cce043424b84a1093a0b2477a8ef11de6172c4e48ec71dde389c77d93470d9e498c11f83370279043602e8f31015203640848edf00f202ac37492571dda032405a82cf1dce07dca22810d1de102a606c80c9016a042476f80ab003a008c05080a90356068c77c8ee11dda475c1df82d31dfa389c772810d1de2258c796410d9cce08f477d40d9803a008c73380d90196072477e810d1de60d4477080f31ce23ba409a89731df504d6011801d1cce036406583511dc240ac0e48efd1ce23ba43238497019a3bb409a8ee502123b7c03c853d0dc10d461d58ef103923bf4011801d1cce036406580cd005614f41a884a3092e3e1477c8ef51dd24bfc4c493f08a7b072477e813505da3b921a8c1091dbe068c09a8ee503923bf417681351dca042476f80790156008c00e8e6701b2032c06683511dd90eae0e48efd0046007473380d90196033409a8ee502123b7c05585d509420eac77081a30a790eae06683bf205628047968e26821b177c77881c91dfa12742358023003a399c06c80cb019a3bb409a8ee502123b7c08680ab0056109c2e583ab25f23be22efc1c91dfa04d477285d50bbd072606c86411cce042c0868eed03923bcc2e585db0bbe3bc20e4c613039219a22efc023003a399c06c80cb019a04d477281091dbe02ac24c853d03463b841df902b14021ae4713453d92ce530a1d5c07903560d4695c877083930d441cc40d98bbe3bb409a8ee502123b7c0868f2b07563bd477e84a7095212947788ef90a7a3bcc2ea85290392389c06c80d71dd23b8477b843b1eea356c267933883933b7c7958ef5094a3bcc2548ef90a52129c77e83bf032e17b41df8ee11dca3cac77a84a71de217540e48aac8bbf3bb42ef8eeb0692251a2efc48f026a3b9402e81091dbe01e405586e90dca1bac92b927f0f12177c77e86bf095a12947788ef50baa26c42478a0108251afe0848edf00f202ac24781351dca017437587890bbe3bb47798efd091e01e4055805d0dd61e24372927f0dd21e949a086bf0a523be425984a91de23bd42ea83d50c72104c260846e8d7f123c015801508e20f541e88ef11dde101c22d8f8d1c4d177e24784b5096e12c47788ef91de614a43e443ab803a008c73380cd1e56032c2558ef485db174477d42c98942127477895631de504d64fa810d021600a412781351de20ade2ef85e70cd104d6086810b0052093c2ee8efd0b96042476f80ab081204d44ca8e2705920adc0d58ef9095e12a47798ef51c5a25ba164c4a11e563bd425284a91de63be477d83d50a5210f49f68412856f17744ca8e271dfa12842e58079056d04d6086810b0052093c2ee8efd003a008c73380cb026a389c63580ef1de904d6011801d1cce032c066810d021600a412785dd1dfa12842e581091dbe01e40558135056f258c35f41358046007473380cb0356068c77c8ee120564f844b740ab80520adc1d582c91dfa0bb412780ab1dba042c08685dc8157008c15b801d1cce0b2477e802907560bb4127863d01963bec2e58f8f1de202ac05380f90dda04d43c18e27087a04cc0a384151dd6) (ReplayFast.packedGroup 6 0x4cfe2588478a6731ce43ad933382920e7a7bed51d241e071439b858f235a5a52720ce4102963df2155c07f05550e4e35084a7072548661cf921910054ca6011812899eb09c4a694a6b99ea29bc2a08a6a99eb150c2a48cf4a64b18fc9a2531d8436089c017531984060adc1258312904f209c0f2858ea61b4234758814720394bfe0e2972ea5fb528466252f982324ae296fccc90bf6331a96ad7a51946151c52c52cd8a8a152455c52c5a1c61f0487f5097aa8a5a6a83ed1ad27c941de83e90770c8a425a83ec6490c8641f295dcbe30a8e28e295cc1cb27ed4a96a9d9022839f2f8451b81cf17354a3e9b092249eef0c1c7bb921ea4f74a54952921ea4ef0bfcb8292a1073d499e693910d1c353ede7db907f0282402a1a2c3450721495e9de923aa4a305cc1cf524f82b64dd2911d5431581141627085590a093136339866d1899486e625867f18ed484e3039356a41b379c6fe438f818e032405e96ef071d44360e9910c9163037c4585205836a4c92819c4972065355e3318d5689331264a384e7d889e39f28e7c6b32f2d177e1c185dea33b03d41d54f7f8b4e3dfa74cc0311d3145c6252938c9fe713f47f947758d121dd289bc625263906de03b978082df06dc0b75105804e4f5a87cc3112ded42a624b96709ceb19c4abd476d80d21db26abc4ed2e3922ee33b92048fc3051473a47758cda42a2397c40129c91c1618795c2896b35246b085531aad105630d8621096a53b2209c90f04d90f66028922287af04a4029939284ef117443a423f83f6480a10cc1f1288a498c367870f0e5e1c4c3d587750e1a1c1493785d5058612841068237026a44b43f08f61009e08642148413082a00141ec83d7047a3a8c11f92cf22824f9c14286430c1643e410b82770ce2524c180947c8fc3473c0f894450e1e175416184a101aa1f848b89140843307c4a2287130eea175409a912d0e1e1cbc38687050586083411b920d226e47142d6823f01ce467445d8005050a086211fd10504ca0384323823f259d48361ea919ca39f17543158237081217b441851c5809e0f7420348bb8baa511c38987750e1e0b0c2508135225a4cec7b0914101aa22ec21a94c2a33b1fcc21a9140917722ec89680030342029c0509171227603d48ce841307aa44dc25292bb09ae435422f978f1d45467645d912d087a47247515171814e1f1499f4ec383724efa75cc0d324ee022a45dc42f117525be32f92fc927725bc49d843b086610b475d496f92de3ae4223843f1d853ae68b8844d1d7125be4b79172a3031abc2c54eed8cba1994776511f8246047c2d2511387b6499a886c39f24323dea885c7470679440e1c082f903ba0f2a87bc71706e5257e099895ea1eb11a49778466931f06d44c7495f860e257a879c6af0d3143b6183904aa1bf19dc1ce945b0d55431696f8138a1671acc1c093a512e542ae1fe84f2908f211c34550a3822a599a235c46b091942161259538a0bb1a042cd947b2bda579282dc6a909ba193a829c62d0cea236a097c131025e4982815c5152d2d4046ad29364a01f5d84803c7c123413b8e10f8ee2a00b0b541365001839659ba4b7c96f23013fe641384d70b153fc633794a107de55643f388990fc93b561088ed49fdf1c3436c900725b13c16310861b05a2190246dc9d10c9520ae316882a8e2f01ec38b4087810e236c7824fe781e207aa7ecd7ad26693f5e2a4808e9f8304cc1a04fbf86ca2c427decb210a8a2c727ddc8fb27813ee68378ff7028e3a1a169c2d3049d3eb6099900a9f4b0cb433086989f4354143d84f9f8a9a53627ced21506793e6e31294dc9f1f0c1c3ee431d84220c727c6c2110f661ce4bcd85b69f0b165432988510c3915d691295090fe215d493d4f7b8a3648927bbd0430ffa201439c87611fce479a7bac2111eb33e6c9124f538a1a524a7a7d729032d3d1e30186011afd3cfe17c83ca9c6f051c0a48e369e630c04a4c4f2b8d661abc1b84f1980ce5be2043c08711b63fbc14690009dfb4cd420f4efb816a4c6277cc0e501353bde25284788937126c9e14ef58336012c0cc4ef380a201340ce4ef18c4e4e62777c10302d13bb699a84229dd75bc43344ee98c4e0bea70fcde71c210bae17594811c3e18142ff8e129c3f520470f8e189dcf158cb7e4e1f8b5a520470f4ee58d721814ad54ee3a6ce171218ec7b30e720c742db4ee18396582a76fc4e92e813b76ab692132a5d3b2e1be918d00a24b12763c1cb28553a061c381989ccf19b43388dc09caf595c3264e4f870608947e64e3f955215246c74e2d805600640944e27810a12bc9ef43bf877e3d6479f82871e9d356e566811917f131ae34f86a3078528068088fbd02863a824fcc5511b8d27d62a78ddc93af36ec2a98de293933794b2f8dfa936b06bc9bc49b1931213d24cacfbf132a3dec0a88e56932b052c0a28e3e931f478c2b649898cbe199c1ab49738d660e049b7496f9276110c762496780ee0ae4144872a905717d42cb882a815301940544963857e26d2485ce4f12151b8617f974a8d7f18ac4e145b98dc21afc0b881f50cd61974330865f0b72263c657830712c652c408a812502462f24a0087cb09e60ff4b70896723ce0914106873704164a24a3c4967a5324a2c39b80fd235a48ec35484a30a421e9a4b1c9632c0248943f387392532486c5e44963841a)) (q (ReplayFast.packedGroup 6 0x234c94e498b8e723e1a475c0bf23ca23aa26fc11509be13d24adc0bf00ca01841b4826c92af1d0c4a5c2ff2095234e28e88d2928b083494e494190de0cba388c6b307021c42489c54d239d24361a1833291bb04944378946919f189c30e48a190de0cca3cdc13305fe1e6a43fc8e11c723eca43dce6f1fbe052c83c482fa96247fa3b6c51f08f10d0e33384f6817f0d0c03280670bda522c06180c1017e02c40318061100e244c34283970eda255c46b899d08ce04cc80e8e59270a054c80f92051fc51db643d89130182019c03285ed0186201c34283710eda280c4cd851510fd1db603280670bda18aca4580610eda20bc28a894108ca5af42008990905f14544d1476d8d0a018c43f88dd134604cc81a860113da1cbe11694de86870d0ca45806700c2252c4f8846508ce0fbc25c89f70e5e27cc4a2890c8e5f0d0c4f8806700c221eca45894b08ca119c25c895b13ee030406186410e5e02fc032806306da4d244508397119e5724417916b21c240748aa8eb10c66051c3b680cf211a063c7b5495b93ee0fbc43d948b1296030405f806700c610044ef894513e60db49a488a1072e233c4cb82ff02664e14821494580ca018433693cd0c020834a2b86fe921b10044ef48d38a2a250243fc06500ce17b431591b08687251443f85cb0e5e030c06080bf0c820d0c4f689e326920e5c9cc8ea513150d0e4a2834306ce21ea1a1c95b128a03042e580c30c8221ec1a1836d11a50d0e0328063121a0d0c7288fff0baa40e2728c0c1017e0e5c030814b1d690d0e033806500c60184764814b0685234e06080bf072e172c06186410e5e019c2fa8a03114a234c33a82ff1f3a17448ad495b8182172c061864100ce019403180611d4a256c1a181531cc2174c7284ea58292051c752494590fe25144f3806100ce522c4ab8467097211941f789fd105628227d9c06300c2238472681451c7921fe03380611f6621fa4adc06700ca018c7fe90290ba640d243fc9452916030405f953526920e5c4a8895b0b96030c060806700ca21fc32090e5a2de43948adc5d322b525164a291892932522c33785fb0d1a1f948d694a912b552663378945231217ec34687ed0d8e019c0308467097224c4af389eca313522c033806112a23ecc4f14945aab21f9c3d985970bee522c8c485b507de43ac4a25189ad22522c49e90eb80ce01842324945a7262512752c06500c23a9474650e9870e0ab2744d29f241d24de8ab901e9263019c0308fb28b9318a420085c892570fbc9c949258bf6277a43dc06300c2242c06080bf10f60cdc1cb9123018202fc43d8337072e018449588b382963a7243dc06300c2265408a81c50e5e2494b62887b27ee22ca496c06300c22652495c0632015249605f80b100c6018449281e5024a2652492c06300c2242a48ec125070a246627b8667065d21fe03380650c5618b443f894a9227019c0328e88921b019c03290e88e5f24dc48989190e5e24b44958931123a43ac486806700c218042328401124943ae0338063206a140c8c34fa9a2ae407248ec72f125a24ac498866d0d1e1f948d69517123a1a9a495c0c30182019c032968912561904316918921d6174c8cb491d8c565d7c495472f923224b448694990e5e1454498472f8d5e5a242c5892b09721cbc492882b1f520fbc2ac939312395266496890d018602fc2a6856f0a2a24c435796891256545c3fe87b327261cbc1f78925291f165c2fa85b49227244c0fa548980a658f28d4c4e7235152063388673117d51f630d862105a2081aa38c54914c1516e2a28c8ca88f0c1c1808b72a87f476c9a0539588024e5434a52f1820a13c41ec4fa7805600749d692f11f993cd679a817902ea3e9a79ac00102e63cd2a15ce81259d4f8e66d860319352f56b0693e317a950a6359858e905b10bc4165191a2fa461c2159192a30b46148c8843523293c8603b807d1e4114b629684af2e0d506e04091b728363bba626c6711899455e8ab850309fe45528abd1570a02459aa0dc669282b13bc276802e87d30fa4b9244cb892e191c26554098b2606d42c554058b3a4c947824abd8a8a152455e4d5b9ab6336c69992b917f1500691d8e1aa7fb35ec6be8bb12a5632629fdc1f7057e09e29f7c6270b5609fc30e509d829642729f6d19f0c3922de45b8e9ca07f0e0c81f52cda59a2a5c2a38d9ca7cf020ca77527980f249e2796c0332885033e0678f2ca7c72fa42ac8bc8a7c356b470253df8aa2153c6aa51afa34e46bca9753d79a7e152454253d385d645029e8c5a908ee188a9dec4752779183e331860f0a751aee35d8000a78b388c71285f51c394f0e5b08b650bea2d729dec5610a714eee1c89120a76701ec15c86e489b703d426d50b7ac02143c6b44219a28642dc89d91330432435295fc499257e397a9d6c36127594e9633384e909d659dc4a35399aaae52a29c6d6011aa614646e4538589fa13fc80d53798cc219942f55375870e2a642a083871562139c9ba84f48f3b17e42cb879ca6eb0e1c5588a67070628f4553811526ea1cdc8f3537784fe16acb9b5375a51246b4811815b29b22b442a6936f8cee1aaa9b0c54115614d7613f820aa6af13cc27c84eb02513e767ce839ea6a7150c5ed534f8a862f5a3a5c74b252948ce91991e6a697151c9a553478a864d1a9a5c53f0a8a2a3a9a3c5411521) (q (ReplayFast.packedGroup 6 0x4d9c40f8f471a924e9630087731aa1352650193d6903f4d9c501881f11b92a0654685491a8d207e9c6881f09ce4e0409095a52f51207e40f83070ce6200ca4887e70fca1d348d68743252a1f242908d48903f19cc34587f90fce15343a6929502b61484a6c881f15014e3698e87e50e8643b46aa415d951205746ae5367940620da46ec2f717fe19cc64a88dd19314d8e35981e1082d49cea48862723ca324c2a98c8e91bb049446e84f9041a49ca9afc2711f0948f63e0962092c70c1c33691af234e4f1c3f387e50fe248f40d3874d0e861d8425191a1067a0e7406e8962903b0b8c40e49f383c23c444f991ce9227244ca485349aa9a3562996c2710c4521fe43f8c289e8f35cc7a38d7ca63b1a34401867318614c566188c2f2432303a978c63d0c7e032a972c2eb224d4b5e31e943d095a4d1245bc8b726894b2e2a48d44a58f046491952bf8a9234e253ec81f14f93fc62cb8ff0a4e70fbc9e6520ba7024e4cbbe83d6a3af4c7c87651bb917a13d27eacfd507ad29f6540854114f946d66748a85200235328d2c6712e99309652185431849456e52b8543192134f68ad85490a8e34f28c4c6012599456e541854514f908c61c184f7121a13ac2748231044200ba17bca570a923232178c2f105ee032a88fc5491a8544166a28549151543ae05b80c703c9439e9c084f509d6018a3f9c3d50fe542de29492bea16707d4311406380c60672846c11124a93f769c084f509f213ac27484071fba013c0315083a366390a840cd710a2a353283ccd45207315046af501d9aba15046a14d3f8a2a34e241cc8391a7d309e613854518414016a2d8c928f3719fc3cd4fff99c215146734fdf83a6513c8764fdda912101a7dcc301275135966a185451acd0ce619c8d649f6735142a28d689e9b2eac784c54517493c1eb278d62914b32546b88d6f19d230a44528bac9dd709ac13380ed00e522464488c9a9dc704949d64edf89d213ca761c2cb20093a964fe85ea9d3b198c76f48a9818a22a2501c869024a280c27a4e6f9ac614fc6ac499d85f22672728c1e30b25389e073809a802300449784d418022510269dc01127cd2c8e008941a94130044a0a43d980220f62501c01127492806008931c871f00441c74415802210524fec011223d27de0088ec293e7004485949f18022389a2d2c0110b4927b60088eea93cf004493943df80220f7a4f1c01121cd036600880d88a5f004429749df80225bea4d1c01126cd267600892c693370044bc14997802256c24cac011265926460088f4c930b0044b70497b80225bc24adc0112dc9254600896ee927b0044b3b492d80224b5a492c0112a9123fe00894f691ef004488248eb80224efa46bc01126bd234e00891d69197004498a48c580224b2a065c011019522fe00891b4805f004401748bd8022469245bd1db0be522a600880c72f124d8a452c673060248d43ed86c52c1604540ad82e3038a3a0459148a384e21872448cc950c023262444c7270f6e466c2db82710b2a187243fcc2d0c0230ba438c3070ce61bba41cc5411ab1207e2a485431a751afe202942f09ed136e3e79634877b0044a0a9459005d0ce62a28d4083eb004497240c180225a4a05fd4b92c9258d2058d0b72719025613886be80cf189c352406580223b8a031d61f033d01860d7818703c9007ea039522803b3c1c09c4011817e00441b780bf23aa004600890eb0129004600e8095017e0e0447582f50162019c031806100221004936801f06d20eec1b1825d08ce067c25c811500ca51bc46b899d130a04cc7ee406591d60b64a4080650dfe18044ad88cb13221dcc47b40659336229447f85151301007e04a840111d602fc17a806500c2004400f80c1132d030e359920a818323ac05f82f5002202c4936801d0702030c033806500c6018409283351146067cb988f79076207d49f58a01118a24948934095817e007404a81e10d6623ac06197910b25025600e9535017e0e04475801103ea02541b483bb06c60ef4a458889117a146c33982ff246e04549d5819e812b522c47580c3017e136c0fa895101820ec404a9082818307d4a9a851b003a0194031806106a622f4339900b21963a7445b83390286049491b8888812b130c49e401d812a004400e80c1025224b2067c60128c9025604a80bf06c6520447583bb002200740608129103e033c45f481f80c60184067881f11221b8408c887e819f14544ca4095802200740608129016223ac05f82f5012a21c441c88a9023225ec00040c1817e0da406180c111a646ec8c69455041a19044d18925019e45224d1c9fd13ce282496489f2819f234c05f806500c654e41b488eb231a0ec4a2a8925002202c447580bf05ea025403089a3291642047b280cf1d4d268e032806300c23ee2067c2c3019d234e00880bf06d202c447582f5012a018c46988711072267446b81331e1225ee044897a92630f3c1fb48d3817e0da44d188d311d602fc03180610a2a242c4cd83b1126226443009126934702fc1b488eb00c6018448580bf0762448a4cac0bf00c601844ca83bb2e15265e11a826a92b727b43008a02924b08b44cb895b124a265e2fb860113e1256e11689e2928b251413548eb932e256c033806108ca0194134801f08024ffc31388ea932f256c05f806500c209a4136820d06c6522ca9a8889117a) (ReplayFast.packedGroup 6 0x180430286891ace3d1c4a9894f19da224428a84e3251d359e28a8d66a66b1ce418092990b5e1f726b3c003275a19c430094930fce1f9439c84df197e59f466e44dfa472137c6b34ea5a81e13d2271c1c729261fc43b087e5235a1f9c39c867124724a6491d839d1ace046c08b820f0ab61aa40e484e30d79359e94c85af0f2d260609585f70c0226049d28e06930304ac30086050d1226046b38f471aa23a942a392229d4b092c34280030a1a3a743158ea509e926060958601234a26043428003049659d499a8dc70ce24d3c1b1927319925d345f2534f8c02400468f53358a8e26028c4c35f1575260609586011302462455c976315494c763338951262b100c9b451898c0248bc3159188a45f092c34280030bd646d633191b193fa13d28c4d1a5236126060959189025618048d280031f4e383c6ee8bfb19ba260408a92a12cb9469628d85151b8d355e2a28d888a0b4cd4232412b8256355c344850517962b026abd1a5025614140018ac11aae1a1497d868506120d7c76588f7049649ca8d2c12b1a4e141456090011b9d4206090802e9aaf150c6f6412b8bf604ac2828abf0d122f2e2a48daa8a0f2aac2a08a9282571a1430385050006141c0958aa11a9a092c1b1967524e64bec8da4a858b26163c2b188be825719c428386850c0e1414344800304960d8c5e58f47150a2244840974d175a0c249398d57025635626abcd572e492f2e1b1824b0d0a000cb3a9273179648bc98a934f0a2a4694bb28cbaa62b19c45f88cd50a2a5d32917c685158a2aac28a8559025648bc31593789797000c1b18685049659d493992fa8a0f181c2828507154235345e591b58a8636e2283d3150c0e14148da412b8ab213841ac812b0a0d4c562828bcb262a29cc2a18d12a62b141428a94930fe21d8498a839f03962b125e5c6850a0a2f2c95292fba7020f5c2d18104a54b092c342830906c20d6498e82a9037a079409c92a9072a04043f582d7245654b422e86a10b25493e97d92988a0b4a945e5877527ce373c7098e1b249e37b42ac8515235648bc3f285cf0f321412927d24f1dc62fb2927d1ab0fca46b428a84e7249d4f9e2fd8dcd1c2e4eac2fd8d250a2a4c52952d3e71f4e2fb41258dcf0a2a46ac3f291ad254a37b4a008d57249d50066f68003275b59d49d652a5a35a386c2ac9400a49f386c6689401249e4a929f3cbcb27564f9a9d4c38103c20d8c35983c5071a0e2c9d483caa7cf181c34493e71e8e420498a8ce8a7cf000cb3a93e71a0e34ac8d593ad0fca59f468953e7acea4f9ca0393150a2a36e42a08d84a80f000c9d653e7acea000c9d68df1277f15046d453ad89ce4a84382812313094eae1b189f2a7530be445f80cb083a4954469952ca2b7158423a853497972f2cac88e010bf637fc7d38be122b6000c6e186711c0a33141808515235648dc3f28115254259f46f05351849a5caa7d3c685070a0c240018fa706c2092cb5352a189ce13dc20183fd1a93168c4ef4bcb979632c62a28da4979756447718689271a4a8430395910d122f2c6a48f469797146c9a88dd3179632c433692390a7e04549c08db8a6a3146cb4193a926a233529d4c3010ce259d412586850702000c1b1868f246e1f9c08a873925320834724826b00de25441aa835907625c540cc41fdab0607f29d2c689271b15146d553678a8a3612950c51b2b164a849a4c54519f14c7612583530d0a0d54b6880032cea254409c806f018a02cc3f5826b14020bea950c1d3254137ae29f8deaa62b48943f8876123624ab6322839ca54346c49128645255949ce18482ed203a04041ac515b9ac6181c700450d8aa61434917501d927a463279fc1e31e7d351e0498406985f04546a3854124e5309623b861a975312d42a885591a9523760a4959890ff04cc18388dd209505760ae8c2f1afe326c43f8ba91abd22968d69289114a487a5d4c3071aa6412c09988dd8e8a410c3a688a58a9a407243fcc9b060e354c40fc1330ab2410a3c1d5990e9605ee2a6815b29b1057643f88a5103e23748ad8c25060e4a8498e94910fce15343a6929502b653640ae94910a9a4c743f3874d252a056ca6c8739060e1e0c2a1817b06362ea2950c673151a2ed491a8543022a49ce9c08d60984b23746188b6d24925654612515b9ae630a45d687db2922056c7cf934891bb2ffc5c0867305fe48d4aca915a914b229443fc8911e8e21fc9d288dca03b274ca6c4d49aec6353246ec7731a9922960b8881f114a23746a49273254252443c1854d17621f6c0ad94d920391e0e1838673263a1d24a4887e70fca18cc2a6874d0e86468494a833f067a056c0d580fd03ee53643c152a1a71a49ce6168b6d18624c74aea8ff10e921f9c5778c2b1cdf18ac3a68cf5260535261c08d7318522eb43ed92492922056c08a854d033253640f08e6e91bb325464c8b81193a57549398afe914b05c440f88a5263a1f9c3f287390e9a1d0c46e8d490ce60c1c94a8373067e0cf40ad82bf035203f40fb931529221534a6c8783176233b4950960a8f07524494a8521175257543c153158ce62ed4678923528ca582c08a8b2b038a3a026a4d31d0fce1d346188c2d16da4c54aea924920460714577811502b63a0246ed31d0fca1d0c8d68c9911ce2ffc5c08c9d18f25af433987b92c425244a54960b0d8a18c4b18481f91ba)))) (q (q (ReplayFast.packedGroup 6 0x384265521b8ce2486a48ec0df261d06e6434891c82d706e40b5520581e64812790c0791e4104be02d812e8f9319dc3e44ffb80b23fea4b3c0d312cd1276024849c8f4f06ac3d346e18ce61b821a8c1a706a14c3e249930eae135e2409e56fda72656f2b7dc1151fbb0e1c7ee56f987e216642da56f78982468ab7ac54317715bce8979135085644f2b78d1591d6a10c48a856ef91ae0662b72c4ab0f7d5b8633384eb09d224f419856c5ad2613ca53dca7b0a92340200dc0af017207ac00d56b5843a08ac19491baad6308ac0298334ad37394449e8334ad2f0da41be866709d65a5627480c0ad27100c1fe8e5123755a167289380ad070bd4137567d83c25cc40818e42858b0914133826b04160b1403882faa9fb53f42f65677826e40aab38cc5d0a8a30e2ad9d5cb2b6559be28d9684accf4e346ff53e1a7c237fab1ec5152c7a2a82939c0b324e5598e70d85f71c41355e6ab8dc6aa6b54d462f565d88121182b25c13b28ce13ac27a56499b9e17dc6ea561f9b562b1e2a48929ac3e2b1a283c5070a9224a2b23cdb30a922b3ab1ec5491b092b1e56385f7158158de0958c670bee31b2548c53f152158c66d28549158158a628a8bce98931454624561f8bf61804a004c458ce219cc62256158006197cb1788bc92b70bfc60548b39166402a118c23108060ff4112895aac1b100cb04c05109f157b6ae28984abab04a401783fd1a8157161fe8996ab8754f49a455b98bee2fc2ad8d2992ada301aa89d19f0559275e4eb85512a2553fea7f8a44ab5b13e499d90e6923b04941c2891d065e56ae20183fd12f553de59d854516b12916a7b8a44a8ab076ca2a4a498a2a32ba522ca450a8a2922539ccf90a9229ca9f3d04927cd56862a495a0ab172a1c2fd8a88aaf704ac61585fb18595546b9f8984a53f139c339929f2b715536344815c9b2b365454b8541155d36562a485431b29552667e854914ed551e073839926c5551661d8549149d550e5e0953b8a9228eaa9cc3ff06163942a9ac545187554b66d48549158944c6b798ea1087a44c2a91d133087a3a8aa8ecdf10a9e374aa82ca310a8228ca619c5490a8630caa7bc54729ed53fe94e9586a9ef152461a4a53987e152452954ef986e150462853ada75a3312a76cc5b0a8a30daa70ca4b0a9230daa6ec66d0d51534639b874323f523261ce81a71191532e05a82492d31527e5cc854517255166875858ca85f02dc17d404d809a01440cf4f598b36514c1ed95e49aeb0ffca2c412b82563d646ba812b285e527ca61d74307fe530aa17c22d285d527ea4f85fb2c11527e5d885ff17e535d60958d751eb310047ac4dbb9b76361a7acc003293d36ee2a093931b7535d66ba86070bf604aca6583ff2e86353c6bc851529be08347ac8c96a99744dc09554c39d3a13ca6bac12b00061894a6f91372e7e568c106840128b235d42ff8d511afa14547ac8c989aeb38846ba851d1eb2335aa53c401293f13cc7cd84e909d6522aa4cc22f043e265a8dfc6b3237d524e31491e4a85f50bc3518fcca91708bc10f802ea90351ecad1822f005d51be11794de91970f142c788cb0b2551a61c58352a8b702d406484d8875f0e941d754598b3610147a3545787721642a2ac5630b21364e2a185491b25513e5d294418a9228baa17d5a300060d84184822d0b860cc42cf8e50a837072cbb5424dabca09347a35415947215245df54078a9233ea878d2250fe21d843f3874d1eb243c41ce5401957e15246d153e7a81a4b3c23453e18a8a368a9d6c54519494ea61fe8984a74b151467d53839c1615146d753698a8a361a9a9c01524d94d3e27b8e2d08f14d269f08de0a66b53642579222a54b503c1a9527383ae0e040b192399dea49b4721522f8b561872104c2090c3d488e273946886930d241ac50c5871a0f1284bc0b32c95420627386689f4f2f147bac54517d13d1e45e89de91ef006447b434986120d2409c8101065d3b8e3f89224925b1c0c4964e51824e42026b3c56d037614ea381c70309e933b69c1839e97970154b14498189ea13cc71695a692a714746aa494f8a2a146c6e544e3a692346a0fec4e703f9137eb418be0825704ac2fb860109c61a2426f8bcb158d137e271812b09be3b8cb5844df8256180427185f72d6a375428a8cd709be524a448c8bf1ca2032a26fc7e70fca1ce426f45af8ac2032a271c5af09c605c4125868502561804448830906c20d541ac81bd2189224697d93528b5f138c0b886850256180418a85af062a138c0b8868502561804b5a851525f622420b6c10302d9224608c86012472150c65f45afa5f6150c6de45278ab248ea271c24b0d0a260409586010c0a1a2400184e306c616bc2938891244628ecb3a92729123000c7d393a9212d16be55293a91aa1149e28a831509c61a14095860113025ad42938a6525f62abc27093350fce4894567452786c604ac30086050d12000c9d487111e8e224417a8f75164d138e09586010c0a000c2718aa51aa23e9c5e7894f275a48bc31586011b7a5ad43008ddd1a1632d4180968d2a4a1aa40a785af0ffa149c92b494f8c023e9c5e796b50d1e1f9c3f2873909be32d2271c98102561804271922323561f9c3f28739129e4a9451d494f8c02145433884df14c9138e09586010d12000c7d384e3212e46ac3f293ad17b659f45fd44e38256) (ReplayFast.packedGroup 6 0x3b044e44833a5e217b2241c9c90c02570a1bec2832f5d0da623b97a886ab0da41aa89f31d7608b410e837d129a41341068d9509063c4c42092c910652536786836912992a6654c85431b2d3c3675d821d20c20df601396932eed0d561b4835506fa250276bd5ab09ed14162b28f0c87bf4a941e043578b52187c8ee864086ab009c0908ed71d7608ac10e83550cbe13cc1fe8883005d0d561b4894d1d760c940138355071a04e41ac825506ae02bc05e84d921e90d5e10e8027203a0f7c282435586aa503c1ab4f3f8b52188a0b0c1610a6d3c366f3913e9daf418475d821d06d2009c1be9697024242acb4d4ed39b5a15245644ecf9c06151c5614ecd9d4e421c0a390169d833b044eb85f52a7a54724ebc9d71bee153c6ec4ec19c3e17d49a44e1f93ae382a1f3c41b07ce5b6a6f3cde71c3e48342a78dde9d7b145428d8d829d770da48f9918d20c2009cad596ba9d37153c6c64e95a48a0f021aac35504a20f024a4c4a909ad11162948ecc878725241e18451088a112c75d4e77ae025254a52948c840f081c7304e37a8763c124face851d360a1c74a494987862524223843f1da52526760844d22f523debd0917c888740bc8128e5c804f280c01343ed9e1a38dc79b43c39d7a0f0c22084431dad0f0e767844923250dae6bd8d45098635a2013c369004d0d266688e1b18ce1dcc6e74207a062110c81340c18cce13a47288332804f0df40139131015e5a5c27a8121040e00b418580c0840f0df4013913101660be407580af078201b405a897b07320df4013913105f203ac05796971e7e0dac27983ff01620c2447b93d2804f0df48ea93dd004e5ac410397ab231a47cca6f826f20c20c2c78c815d2e2e0bcc17c83490f7d081e013822d0ede0df4013821d1232081c13696b127ba25ec2d483c307da532c4a4496fa08a45024a4d3db0c421a7c9488c6a878716a4015837d061223dc1ef834f07820f0c63586b323c63c1248cd6b1010a0f744bd4207845a475401382f305f2081c830837d043a5ac44bd83db0056057414b89f506935e244f3420785e6094410e822d06fa009cb5891d505da0d24090969d05d60a5c911949d0d3e1dbc0fa86230c824e9c255858b0f7e12d2013d3dd23aa0df489b8027231a47cc19a826f04d64184333830b02ba049c17982f912f6093c10391db08e6135c49d402786fa0834115821d123225bc1f68027010a5dda1f6c26d2f36104c16986b31ced009e1368237226e0fb401380af017a108c26b893b12910fb6176812106120df4b4b897b03ea0fb433493df069e31ac30d496f923209b410e822b27ba0df43f594cb20c25a5c4bd820723b611cc23b90b9127629f2103c5a307da179c9ef82070c45246610e822b226e47541be82f912de02148ed897b08e6135c49d815d12de0df410e822b010a25ec239913723b60be426b893b23aa094417980cb218a11dc01582ed071a0a5c1a9949d1232503c748869f0b2143164a6815c92df0bcc128821d04564e841be82ed0692048414b949d0d3e25bca0790c5027125be184835912de1974719895d07da25ea9eec2252d054e86830977692bb476c9ee494d84960d224a4c94912aa25749d0894caeef5a5c279491986fa246409080b12eee109406391e30272242abbbc56512765eb287dd3d3016343ec0584e779cee0f0225ac0b1096a15948ca497b92f65dda87dd6012f0542e62698f3f09ad3a3e86a814b1fed3a2e31395069cff39fc74585cf1d1d3d8e7b190b9051643ea4f3c4d70956279c05e90b2a7bb4f7431157af83f21872bd6c4b5227d5e961688282a93b187c8e681f90b52477230fc61d0c3e02140fa436b86fa0dac35883caa2fb477c19a509ba136527476b4ebda2fa45dc2278ebca7bf17949ee527d8b1249f273fc5d11cfd490e92184d69cef02d406281e6975339dc2c7434986fa0c243428355071a0c243428348896b2ea425a93df1ad55e6e13682d307855236a4a948caf2f12a42c75045a08a3a9abc7c2532bc944c69ea8073024e0cd279fc6b31e7d27d689889f4af0714642898dc8af03134c3df49f59d4e44f421b9134939327d44e457779ca20cbabbac13318c11f1e3e38590acbf12fc6d8513b89a644ea4e4cdc71c1e15644e449f5acbe27d44e4528781924a1a309c1c10c2603241cc576b81e61362bb3c68106da1a5abb2c405024626ca6c9cd9315295d8e5548a8f0a8e150c6c7575f8a2a2d1abaac5151ba55d4e28a8cf29f8b14546c24ef591ae3bd2597cb2f0a923f12597ca190a862cbaba0d7530a925d02ba9cca10a862962a38d47119495d369dc85a513bd4946811925123cd25c69c9811507de25c491a574b841a0a4aba3c20d0f7152ce08a94b2ae87020c03f82b2adeb4e4ca824aa98a9215042a28aa8aa0b5bd4a8257418a822972b7ac5492de95cf69c08506a57f4afc53f57378ce61a343f28743060e0cfc0a4960aae6b05fc9074b19839a2c62b99c1cb14ed5cae091811f1345576eafd95daae4b21d42188ea6858f0b1c12750358122032a7e9d035027a519cb9381b11fa63b5c0a6909a909b04f49d89467016606c4426571d98665dda536ca6d0a9233caabbc5491b0d506e0108422822704ec09e810b0225501eb9f84229523489cabb4a8f95222a3a53bca7703a62ae2987d76b2836501a265c40f22690f961f2842281c3)) (q (ReplayFast.packedGroup 6 0x290230acddf026631da198d6a51232135a0b4c01b06da0d540b482eb072202c48b4416980360cc4130825b02d2251cb0788691ef2012478c416980360cc412d8169064e10be27a865f29a905a61aa801b06da0cc413088a103d205741c8804510ea01cc059816924b602c484b94d9085e1776afe830c885f0e44217916882d3040c0598169212e4042198ca03066110be303860524ce3802198c35500360db40f4833125ee1dbcbbe815d01625e041ed813b1ca25c2a198c4d327260f0c53e432b944a150c5a7430bade20c2c754843d22950c2e224842f1d550b162118e76845b0124039420193c6275c30a401b840208b420182c500360c2c195821d06470cbc27a430b840208b420182c500360cc48f686a306160c8c09084f113ae5b6a1abc07123920b1a198c35500360e140f4839106623edc9fc8f1286630d5400d838504020b14116840303d21a8c09083310242006c1958323040208b420183fd06aa0e441c186a311da01c489380031ca207d42ee901f04ce25048cf862086634ec49fc925b264253640fa80c71c6d0b1600d8383040208b41fe86a32622168cad582c506563c4a162c35506620b14728420180362534100832b068508064a6830b129a0d5c1aa822d00361a8c1c286a1040201c427993930cc613a416384cf1dee3c12163d40903ca164a100c01b129a0e0c3518355024e04842799393058e198c274820108f23c12812d785027a06c42c74fc9824e0cd2416cfc9211e05347594357929a0d5c1a1430b86160cc21a1c34309ee0874115832e86af006c195822d0d460d541c1838509e607a4a33866309d2242c03885dd203e099c792882c858f0d5c163501f8bba1874166826693af16ac1ab494d89f2006c1958323045a1a8c1c183552622168c16282d48bbb5c6417d42d5824e265a163c37d2e320b52116c01b058e0cac2ee8383043a08ac27c822d0d463b0a16ac2d527da09924a0c617116707e4120820a858f17744a0801b07061a8c1aa830b0662049c4a68eeb058e22cc8cf922e8617006c1c186a306aa1994185837d016a5c644eb93ed04cd253635091df12990d0e1a18330882b10549624fa58b464c9481245dd8036177435193111e275b8427a45dd80361a8c195812707060c8c2ee82451dd517762d19311117a177430e82cd05065c5c05a969e8bbb17747754ec3880e5df44c885a90c29250600d86a10d3a25021abc1f506ae020c30f494186aa02c44a04201819202dcbd782fb0402099270fcfb5141214da4bdc97b00c538268a090870292405a4ebc3ab2dda099a16ac60d07563c4c16a826492f749b405991b2929b21d42c949418722448a48cc0c92a7d23de70485451b59173e2e885cf21b9185678280c906f9183605a80b70c810d5e0fa86150c1a02ec1ab401b9406006a416c461095620b2459cec30c8250bc209482d89b201c423248218cf21aa488587fe8d33275c70f4419a33a09b21f3c4192b5e0f9c8bd843322e910668c8882d22ee10d48b943e7887e10b48c143e385d645ba1f0c3e308323c121b5ce191c3a52a470a42c784de0b1c135432da3320daa192c94d278901b64599122803701b4196821d0456006c19a904d017a02ec05c8085010625041aa832500e207942b7940b0b1d0cd645e96c4864b47b41928fa507cd0cbe3318e331179006e036832d06aa087411583e1065e0c5400d8334882b43fc88882891edd0f9e72888bd07fa0f9c2324335ab8a39420b6c16d0386048419a81f508290f86333832509e90cd672885a910665b6a196c06d06aa0cb4333830b07c20cd4b6280b9017a4134410856f104d0f86196830b0cce01b41aa833509e65b1405780b90176079417d826f04ce5dbc929824e866b01b419696bb110656aa186c5651b92379cbba901e80db1a6418688f7226203bc2c680b700da02cc05a80af066a08744bd88bd09e624641f082250b261a7c812d3db0c410cd619a832d204a40c42b7503f9b62362c61e8b391b6a33fc1718508861b0c341aa8fa5817202bc0f293f9121510560b691c703861052186c69920c2089418686af1f490c36830903f2736199c09384f31e320894812830b061a2644332815d0c4e186c3df934d2f120364086506192821a641aa8121024e41842799075080e40c497b83e107ba42ac8758efb05064a8c310869f1ff142ae34c812120c213cc0939075080e0f741ed83e125ee40c41aa90ab0d5e422a855c39102ba4114845869f0c424c94141508b8b26163cb4389e6a0eb54e49ac50618cce5a52822c2eb1d6a456421d916893cf5e2426b80c90506279a34cc3550d3202bc4d0913127f207a44765031ab4a488a812c6672a7213ca34cc699273608948128355061a40c2812d131008603b40864841a24e447421a91208d331a6410e822b12f622f42d4822d043a0d541c88369208a44c412a80ef016a02dc81288410d025d9c2f7869f23b651f2420c2830c82109479f8919072234f42b296f3108244921b4c02b06d141160159031827607a44855027818a02cc17d4f1385f65dca34cc32d061619943308f13016a0a0c1aa8391204a07b434c869f2f5d40960589122a03b41d4324908a9e2744c419a835503d2519c4854f0d884a5c344ae4ec18bea2d8275dc4772445064620d8190929b598c2fd86011c2d120e4e484830c02374c9558df09083) (q (ReplayFast.packedGroup 6 0x121407f876483e309cc12e8277056e19d431694a90b2e17d496487fd0ffe200446d87b30f7a1b1ca4785d90bae58d4020848503e224c410b87090ed10ade6378b61060e0b8c1ce945f0eb61d643a688a506ea14846fa427799b22c3431694a90bea1374b1a425d86d609745ae42739a5e34a460f8b1b191218b4a5485f525920c1c3fe88010e9a1b1caef837284bb20744024231818200fc00d825d044b08941c18627282214941188321024e3f240fa93ef04fe22ca12ec0c12c360d5400d836d04ba09cc13b83251c3634d463a94a11dc20fbcb078ace84ef0d5400d836d0182586c12e8273056e09dc2fb9559252e528490c87e70fe20fbc3a687612c1e0e7406e927505f646841bb8177149d0bee0e58a64856f307464387731a1509ce1aa85fb0d1a1f9c3f287f10f6646b43b094a904e6165c2da83ef2c1e29ec1ce839f05c6072c5134277940658c212ed61b04ba09dc66b8c6d1a5a258cb9b8a032c3d0976b0d83252a1e097213bc277056e180434687f10ec20e741718af716125cdc4b142b79406500213bcd25190a306c300868d0fca22945018a6a84e734acafc8b5e84bb34c45b195f91c41068610e833482db05b40a981491cb105b6739814b1fc5030650180c082cf3b9c06540c182ce00fc0608225070604b419986671dad030600d803f06aa0e442e593e701820974129816d0c7e4f6c20a80032d6905b613996b481830d5400d803f02ce4e049f380c10c7e18f40b68277056e068416685e5262650ec23242b7a702098c1c88d952e822cbcb8e8a6b1e7211fa0d0c01b06da0d540d0826884ef1a8c45041a18722467481383ab23a604f42b79497061a20b4241808a82db0e4485e8f6b2e822cbcb8e8a6b051a0a2c72540c18b4609cc0b68245059a187435180c109e905b6a5885ea81173ad4045909082cf049400d803f02ce096c2d1816d04ee117c9c585ee82db00fc00d83290642059c12d836d04c64b743b885a328ce01c41aa816d064e116c2f6863d03420adc82692230616185c10542b7872250ec18683570d3e0bec31041a1807e006c0b3825b08b617b4194832125ba098c3b883550722168c0d083570d3e4c44185820b04e2185c91182b6864f118420e93930722168ca338331064e0c360f4830d0aca57fa198c461083a4e4c1c885a303420c9e1938fc904160bee13882b79b2a5d04597971d08fe29aa0d0d1a52cde253c30096bd22ca191c888416d87224b740b6845b0b9645548b08f6b22d242f488790e1092601dc06a800303e251440d0883282db4e4c2308409238e0ada0b3c01b06420ca42d1803f06aa059c090812702da0ff427884590cd2178c09685891ca105b61aa84652726106c20e816d09a20c9c728858905f50c9e05c931103ca15bcb5c42fb8b46091410582812ca90ade1c882b7207e453c8ae84811ed50ade1c885071b2a18048b4416da7d6136413480af048a39420b3c35500360c8419485a3007e10a41b68121024e519c0b683fd09e250cc33482b70bb619ac134827305b24994017820b05024fbc13882fb204e474c0b38327066215c4a4b854d2d0e0f8c203854914a22b44553887f14cd101e6da8c3d28be33fa1f1c39107c6101c2a485dd073a1d6c3ae87590e9a46b43b786ab0cae1964529887114d1177653986012a91101e7e2975323de18047258c4887c745bc85f91651d6a3dbc24b84891e590cc60b09593148a392cbd34327a04e0cc42b883911ed64584244832686630e4484b81610bba29143ea97a6864f3ac48b090bd22d6125c796430b87fa39420b6c469007d05a675a808b828e408201fc169007e0e141938043024a067c0ef80730092583a01fc01b06da05b41758355062a0c2c193804304c6098412d8391007e0124b4e807322b242fc7b7911121c618340f88fef288a0f8a01fc391217e3f2c7b7911121c6454401f828d01a607c410b87070db6060c045432786aa006c1b6816d064e0cc40ae432780360db40ae816d0786394c73b430b80360db40b6832906420c9c185804510ea01cc05780b702ba101c278941103ea5b6a203c42507cd0c2e00d836d02da0d54203815d06160cc6b4e87bf06624112185c5e90f7e0cc418545e9a33e3bb44ae440780360ca4134840700964992203c01b06da05b41948269064e101c31385250566057413f85e900a6504472889d713220f6c30d96e51e0917a62f4815c880f05742f4805328224bdc20383db0f7e03d44f345e99cee0f0c253979082db05a400d816d04c2096c2f48385008604940cf8333102607640ef92f126f117a600d816d04b617a40b44771870604322f4c42f008a477c43a80730b1a40c4b43416d940605b22c4c5a3048a4d721c9c24504d1021e0438143139505b60b6886f00360db40b4816d02ba16241c9978d0b4613d49c0842f0cbe15a412982490bd250f419986a307060b349894393803613d421787bf0cbe199c1298efd07260cca2c4c5a3136613dc32f84e92bca094c124890d0d460e0c96b82cd0c3a5c1c989416d86aa168c00d836d02ba05a41948321064e049c090813b0ee213c433492a70f7e4d341c885e30c4e04b415982b50b06162413f825701ea0ef40b645e38bc621a413445e38b46091416685e31322188a434d19d0bd91dc600d832106da05741e18e7709e6129c32f8efc8edf0dcc52d8a690ee2) (ReplayFast.packedGroup 6 0x1cb436c8fd694f7537c528c50712925d7ca3296ac9293200c3f38b2f1f1a5412307c6a527021a1c1eb81030c1e041247fc02b003223fa3b7d4df00361dbc905894894931a2428e815c86d3139c1b44a4595522a3a032c01700c9258e3128962948314fc9a34a398d665152376c6ed272928963338b22941f006c98c4a078d66515a4f3c01b25d5268606f8f0292f7413495043bd9f6a0ef2032c02500c9258e0649404893b0ff424e49539faa4e024a6c3bf2ebd2526283961b0d161f9c3d9894d12a50c867c6894916fa0c845e9495392c63e344a94963978a2fdc3ce8bb492bb4bdc189495396c62cac3ce8b3a929b2cbc28395d32a0925267c68088883b045420e4947835e53624a0c74d2605059e788915b02cd209e8248ef9104d24f6316903a83e3128c0f8490d8a9228fa044ca3f01122f1247eca0f0a922b6a423c847106523b616b83c689bb166c11983ff116e13746ba48b7a09a139c4ef45618ac211d49b248b3af2e164a450ca950fe21d843f3874d0e72329c9288bbe911328e48118a6290e332a45e09251152d21be28a8952905b198cb9584f68ee3030c41691ce8edf1dc42a4876e90d300540918062908f5c44409d353102520ce0f08381247120b607a8948904f1acc2c9481383c259f484147a7837e53623c1c3b70d49075e0eb93c88ee3147428a8a7e8edf147469f4769a3ce1cbeaca95da8e132dbc2a28b728e0f2dbc600952b187d1b0eb3295dc8cb75654a4245e58bca2fa231fc7d5171517a6273927309ee5cc499d80b52a8d17964528b868bc71304b0c8baa8bbb317c66488a51c1d176e4528ca88baf35ac2608da08b1312ac25b937c8a4b147428a8d5089bb09fc9f793090c7a11e225ac10509e9120eb0b85171e1112060dd80ca88ff29942a48ca8883b5c749079504882b2b945118f8715f1101e048809307c74bc4100428393864d0414180c928750eae0599640870719c4423436da49a49c49fd436b8b4622da1b0cef325650d56339830727e90d0e63d854519010cbe1838f9c8647146c524430b843a162a16ac8bf0b2508668368ff5028e3a1201fc5151681006e01f83610612086400d425d80c60974b1f42918cb643b2139c5411bdd08f6b908d7e845744d489797252de50896a99933103350876b5f90f4824f02bc039401b9406006a090c25506a5006e090812704e6006a0d0c65d0cbe089410b4121a702049a00dc01b09ce41341b48121127a0c2a0c0c4011f35049e139801b043a049c0908355052207d40c081a1024209cc00d8e4f0e5e0c241aa8fcd0d460b5210ec273003623f410e822b064506061a1812706aa09cc00d8121052207d4727872f061206041b5821d1e1a0cbc334868305d60db434f823d1bce159426980b1230a12d211ec35504790db61ab837d016a5c64b4c436b8036393c7e686a31dd60d5e121824706f90d0e139801b1c9e1cbc91588fd0d4608741158ec306850cd6262930486672a642a493608663072c0448f011c56052c79b409daae2389c360809b013a09a405a8017049d0c860998f0e858f100c4d941818302393c01f423d86425a1c4a482c683031cbc0c04033806608f2193c6bb1f550c867fc80c7104d0c2e47e8121024e07d4184925906aa139c1b48e510486082c14082172e060d4c0df934329b1085ea99972d0a6d080630f808303ea3094017418184e600fc1848219042e08ac10e818106aa00fc1398abb065e13d40908201052302e44d08e3302725ce2100c32102420cbc72884f304020c2c34f96010522422c07989e6842f00fc7e686a304e623f4090812706120d544eb821705ab0b54121946d0416197c2798e37018e4db4b8142d5824e04844eb8e3305aa0c2c761421784e600fc47e812702423f3435189d71c661a840c08355157604ac18484e727265ea4190903107de2504121861f0502085c8d2966f129e0c9c7d08e64864f146c55b8d1d20023712190d04d27023aec7284291a812162c2b780c9096e11cc9ed8f3e844b0b5c167861c830300fc184827303020866342824b0b4651b20c0c273007e06041aa8219041a2aec0958a6b0eea1a2c3f291ad0fda1b1c3f387b3044a0a4448b42258b764e8c6ca8b2f044a364a148c29129523b1c5604291957e40046e6421989ce41340c0821d007e09cc55d83692d09060601f8fcd0d4609cc47e8121024e2aec095835503021dd434587ed0d8e275c6ca8a6b165e58d48d1862b0972187c30d82cd2ac608620c0c355007e04ac1848fcd04e623f409086a3024e275c3ba868b1c661a8455d8ebb24463944ab189410486187c13882811dd6085c96695932b221f9c3d987ed03024e8c44495a11669085e27384f306ae2a148e982648303147c0c08217150a507410c4217ab1e4a3c109c1d3042d060610987f10ec21fb436387e70e460b8c8d194b92cc20a4406f81810912023436186de861b165c2ec42fb896e3c1215bcac52a2e2afa13bc62d2c6909d663385fb18c909ce1b0803e84bb013c4bd4231860e4822112c4852345085e0e58a1e83e303f43d340c18a8a33ca01fc72f018200fc1aa801b06da08c41128429062a07c46998c731c4a336c10b8a031599085e2a181cb0f0637e20f8c1f1064a337c7118a0b1c3a2da45038d3718ee165c17196590cfa392c1ce82750eb61ecc3a68f8f2782523c94a83d30426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22a492147dbaf3e50923bad1590baa438a3b7d1a114e21f0419e472d8ec64ad204dc01b01350ede9d1907d0f61026e04d841d076e1cb43008bc08e5b0edc5b7867302e6083434687e70f6616ec1f796f4876f05cc10683b70f7218042a495452c8e0bfcab6929d0e6e122c55243b7876e1804a9d43b78a920edc51f470789ee014497981288dc30c044ad4543a5ee4ffa20ed74702e50ede0b9820d10061f9c3d985bb07de1ce420e4173803605cca6f952d02e6537c2a186e1025600fc67c8bbd1526200c1db94708dc305cca6f8543177a30dc3708d848a87006c0b994df2a5a537c0b987070256152455086710a861a32383c54929be05cc51b8a4b15421b86a9694df02e6141c17f9381022a520c907865b89161cda2a1c7e5235a1f9c3a68a371542298481185272476056c7cf8aaa891746b43a187c8876f1f9c3f887390e9a1d84928434984e21b820b9c01b02e60d241db8bc5153604ac6568301091619c46c6448ba46a150c08a93811b310ede01f817302560d241db848b14d62e4c63d85b1ab2a49221dbc1730256200c3f291ad0fce1ecc3368a31076e189c52c85db28ee16d21dbc3b71461122e0e592188693006c245817302560d242a485410b623fc432d8ab3155a54ac13887490dc318aca69465b8b623fc42a4817302564134273836909ea1c0c08a92491a922b2a2edd35f2a5516c62a48173025629a4ba088171006139c1b487e70f664a04a5085b514c6165438189de89170d242458173050a04ac2d885492a0a203c4068a3f09ce200c90c87e70fda1fc4a4887490e9a1b1c3b0854d0946069c315839d0a6e037415e90a902b61cacaf3888919ea0dda1a4c1730bb604aca3285490692289a2edc48b121a19b42a488fd2c4e28ea2d8c5491455122e01f8173091615245358a2d1fe229d434292fa8b1318ac81d448b8a92295220ad7611fe2401a0b9c01b007e176c0b9860119fa30ec5e095c9152d05ce2ed84150b96006c32d848b007e05ca245c03f0f7219b440183490fce1f943f886270f661ce43a691ad0e8616c43b0848b0b6a195c7c2827106e61c1c63d88e90b11196e2ed801b16de19cc34687e52a0a2f14307c8a51705176e00d85db0c0215242a095451b2a28ecb239381022a483c32d87368bb7105400d85db0cda19cc52945db8a9215042ed85cb0d1a1f9c3d987390c1e16d432b9235022a1b849c08ab28dc3045434687f10ec21f943a191ad0a82152401f93811b2a5c7453588230b11196e55788a514c9183e1f7841c8bb754145148673147e1a343f288a51455162694282ff2d7a5c141ce921f23f618c40d695972c15105600d94df0d1210546d5961b0d1a1f9c3f287390b121ee42d894a11872566c6c945b18e720fbc2d88899244e1f7417f8c008b132efca82892b29411056a6f8ac7003610542a4961b0d1a1f9c39c841d07de5284565441d89f24e4c20e4415807e537c34484151b56200c3f387e50fe21ce43a691ad0ec2122ca5488a119f5122e4389548882b00fca6f8ac70cda200c3f285490e861054a0a8a75149a582ca4281412e09105640187ed0d8e1f9c39c85490fca165ca5083ef090a579c51d8a91149d05ce5e28c3f1a022a6c656867305fe582c3ed817324690efe4d98cb8863b006cac3403f807e537c18e959084eb04ac13a431d863a00fcac7431d863a146c01f839b063a3af42a4848a876b51945ac431d863a180401f92cc863b00fcac783b5007e0e6ca0c87e70e9a2af418e837f05ea189c96a947905590c7652087b3077e151c522831d14310efe3d98b311b1e0c7618e94b328c10edea328a18876b006c01f958686430a0410542d18b2e575a044c4c128421a14125862b247e114a01fc089007e4634a6f82d10d0a4bec28342d1a9be00fc8c68089025656143ba82d10a0e4e04599947081135b0401f812b231a022419083498cda200c3f387b3129225c49c0408986c6209c095808906921a1497d894881132ba45e980890a2a3d821a4c94927265a44a0a4321a8ca2cec2a48a2685d318b473a42d1958a5d549638cd4807f006ca6f803f01365614b1e8507253e538215bc5150dc1026e30096b3056e55146ca964705fe4e0408a9237241e026c39b85490bb50ade30095428493006ca82403fa9be00fc622801b2b0a141c32d94e0807f00fcb609465165e139c626868d0fce1ce412485491d122842124caf11f0e286201fd6c1003600fca8294ab104e413435984e711fa1a343f382b709e6254c8e1964b0a9a158c1909475112218ac179824929f90ade00d950509ce537c4c0409d85f20bcc06584d7147100feb60803e81371454552403f807e586ca6f801b05d2153434687e70fca1ecc8d68a510d121a1c9c0939307ae0fbc08285950b6a3f141a48549056d00fe8a0803f0c56537c00d860d013602742c48641239a0b44174854d28ea2532174c95314a1027601f860d0136586c315801b0d661a2434587e70fda1ce436385890c82473406282d11e7a105432584b90b16164c1db860f0add00fe00d86b30d12586c01f82d9076a0eec307859309721bfc6ca403f8ede006c359839b0d120274174803f076e183c53d403f813a537c00d86b30b2629ecb0d801b0d124e4c9c0868707de117c1eb8269020a467c2ca83bf284e00fa174cf73232e446486080d3057a1fdc146803905d2) (ReplayFast.packedGroup 6 0xd8c1a682eb1d99078e41181bf03c60d8c1d896991046078c2ee91df00e6012427c45dd904606fc1b181e10762090c1378a2d044e17720dfc8230d660d941b18a3907820bcc2c9858f118a06fc84292e49473208c1b181db14721a1412590852da204e251cc36306ca4b92518c029002a08d2516c26f046a4ffcb044a2b891e1094320913509424522411c36506c602c441193d2945304ac3a44a27a6da4aa415849d1a0ee425484f864720f508ce4e88e1c8447088c11984f283ef07dc15f87168b433cd48238f351e463e4a19aca83066a2ae2111c6290b42088c2e342338cc608cc45e4a19835e3f9a4e8ce191c0655546d38dd11c2a130c2a9946a931f287450d8559144d260634190f2813b1acc3e9833309ce530c2ce86250ac21afc04e860f09ea04a4722802906ad25c631291be929317f449e435786ae51a41be47f98a2e1fe2145c28b21dd1a5e34186970d3e505ca3d859b0496514c87c83db2915251e11a93ff2afd245eae189168ee31a143b842d78c4e11dc16b8166921b151c97646bba36e5ca2187c667061e0c4438184f52bda04a2000c0010d760a347d840219c5a008247fcec116c9234e716842284130e3406380c500361904104862705ea4f240d889892e72186c71b934e8413031c0628641071a006c104869f0d460f140d8898906a65ce412182cd205a23fc31142098c82082423c802d0b520df2444c69f0d460f2a434d61d0d55205e4c7894690270c3c444463da62a1434af643b387020bd417c83b107665ca4b888103262a581a2f2d67526390ece17a82f907624c9c1d9447388e60ff4b294265858e0e34438816503ea0e2c2f2847508ee032c017824304c917961c6887107024d9416b869f0796061c9c042658036440c038869f04c90586ace85e50b5a006c6cf884709ce1e9cb0e863d058e13d4af6830f048616ac444835324e60e2c0b0815b267a0bec038890a85f7367c065847526ca153446986ab0c461ff43a68817216221a2132d7af05f60992163c123058d2036af88e0c8c7b0bac05884d3065a464a2f2c5ad0bca5b043429107003617cc97d83328be71acc388897322060bcc1c6881310191796883824b0d0a168ca36830f0cce43e400d8949121a13cc27a85e5025226441ed8d9f202217ccb6c863d0ad9256e331866728d91e9eb8a87a710e1253e7d0948e929b1c0caf648239d3a1a14286824b085e243427988232d4e00bc1ed8f78929359d4342850d125622f46a4492b84961a1400a806f08065a9c13586672afd208e18881011045243600a87030cce5a9a47ecbf90bea2fd2475c9d12c6922a6941948e91431a8c30e432d865a3834b2f8d7a9113086c9bb487189ce0582434cccb20462f9a423d5f31c21208e1259574902f09c41bb47f780a208d217dd58305f51dc6aba81012d4d1dbe336955c8ed309fc0b347098486086c13346c3812621a2307c1db279117a6313836a8bcb1a142d18f4728da199c38145dd917a2602155c0830555015e049822700de100c09180568a1b00a418782432d4d142e3fe846b8e721d341da43c7a65e449a17dc1fb04690b5e17d861a8223006c0884167ad860ef2088c46b2d8216b404d81670c0a11ac0f086b300060e04aa680c3a39e030c25484d1106606ec44883c711d60b5c423811102ca14c4311870303e911ae0b38601234a059c30096b30d1e1f948d6846b0a8a1772235cd9d1b664a6c6c4441ba4ba0f121e3c99d078d0f8620d83e0876b479c851902282cf059c235894f08d60ed404d83810a162f146d98cad0d221fb436387e70e9a1ce47f892991b5e0834a3c87888a1715140b383b508d6026c7ba850b0d221f9c39c85ad199a318c7f8929923ce19cc705820d022a56dc2dc89b32ef21b0c6a38e8a8a171514707446b88d6146c3078167076a0a14401846b0bca1f9433685450f321d0c38482ff0bd249046538c9f0a1a04cc2a9862b0682142c11b8f5c8e13200c3f387390ed23002307c80308d61f948d6854525362eda2f2c3b5050a17945e08c3b195217a640187e50e861f9c3a687088bcb1514235c8030fca0ed40b3846b0bd219b42d686c3149111ae0b388030fca1d0c3f3874d076a0a142f2846b186a1c24651446b82ce0ed4235860e8e133fc491e930288d7200c3f686c70fce1e2c3d9866d0736026c0b885ad0c4e1b0caa683f52842130481d8ee50b2a1bfc31586330fee11ac30d46c386ba026c384820d044e086c9e683ef0d851c2604d862706ba0bd41c08e8b055a024c13f93a90d8722f434484f7023e07d418986690b721a1a307c8030fca17a66ce85dd8bba57da2f2c167076a0a145f28b7310061f943a187e70e9a19b45c383070edd0ed60b385e5076a5844a3294f6876b0ed45f445e582ce1794ade94650d8517962f2860f28ca200c3f285450bd1183e40187e50e12151430745e99602229457845e590061f942f29465160a229457a45e590061f942f2870882cf5b0404d85e90ee20be4179883302ce20340dd91ce82cf20cc788927302ce22fc84647718bd2026c78881e10d660e049b192870b1e030c0e084d1108e23ac41995ad11a605942988123216517a604d87710bd1204e2738166901b20cc40991b28bd3026c7889363101a07041cc80b5059e0b5c41988470a6217a49e881650c46048c2d5802e901b4a1c78886b324aa)) (q (ReplayFast.packedGroup 6 0x354c00d8ba7071a2c7c1d380cf1a990ec610694de874f270c1c690a526810e36313853d06b2354caa6868504960daa1acc3571a9a1a042d1801b174e441ca8a85eb19c6476c12593451846189c6a8957d163d0d5ea1f9518869f197c8ff81e90d2a1a8487340a989d2197c33186ed2bca13ac333869509f21a7c054947a824f004c093434d8ec21d043aa92508657493c64d42fb857652b20e6ca77039a5ccc68f425da70213d427c84eb04b906f60de8e4485ab05240a58e78857f07ec00d8234852f22a4a8b426f8cae51247c24265a612258c9ed425184224c5a09ac48723a204d2069c0d32765091eb69860d2a1a1902119d70b11c208cc3f0814f1c9908ce4708e391c7905b60b6930c84574e1449b4217a75e1094729945884133f1c7208151028a39620cec19f143206720f1d43708f1075eb6995208163109421180b71ea10086010842280df01bc05841b78e1a06a407e86f4816306dc04e9639016214141e587030f4e0d4c10b82a9018a01cc0f596dc80df580403741b7849658e487d41a58d423d5c0ce81af2eb9035e5aa8545166d03462558640813b0d8c01f80d7079648440d2803f2926530ca6f809d27aa02d430693db138502761b180d7013a04ac01f81a52926530ca6f90d9066e09b4753829721fa493493186cf0be6209c7b28e9901a213e4469822a81a316fc06883b9210d069604e812b06c60d940d240d7807e035c12a94de81af00fca53803f06ca0d8c04e812b034a524c2f98363007e0d94125809d02560694a4982cd01ae091ca6f825114563a9c02c90fd0736183c8848e45272e0ae480b9063035206dc9358ecc834b02c48a0409d807e0d8c0d294930be600fc1b181a5292602720d2c36506c602c4196913a81af00fc06b825129bd035e1b1803f048609bc11791ba80df04ac8a0403f86c6058435980d713e6069401f83cb0e0604a4014810106a60e2c1c682d50762099cb6087f6807f0d8c06b816113e606943598365048e075c037825904aa04a4307803f0206224499a833283af058406b824b048e1acc0eb838d117e0c2a0ebc24b048e090c1b189f3034a1acc71787f7007e0c2c45f81db150a0d8c4f983650665069627a84f90cbe13ac201850d2ba9058606b81a500de0d8c0b09675049625443b881be82c3035c0d2807100de0d942148363037e075c17a82f304b2097c1e581e306a624841c6899d04120ecc239847512a24d941ac84b7096619ac0b0812b21b242ec89c91490fe644d20b0c38d10e2056c0b082fb064908261d8838d04be04a49cb931b005221c490185652b7e04ac8a290631eca421cb918175131d078eb8a940f23e24b3c72141d786c6035c0d281d700de078c38495ec83c7075c0f1836301ae06941b283cb04ce08340df83df022a18f4335826506c615946cf812b0d1a17748a241b7a21206dc77f92d11ec9075e0f1836301ae06941b28267041a06fc1ef838d1c8a24840378129272e0414438866b0aca56fc095868d03ae45120f1c36301ae06940df806f0486091c12a88bd03c60d3caf68071071a032c1b2836323c64e5c444887104120dfcaad42098d823f6c0b9832a83c70d8c1e0940f18d6095415f824306c65ce41ab41bf80de46ec12183cb09e9069606b8363034a1a1412587eb0a1a0bd4135892b046906961b181bf034a035c1e584f503c60e344ce8e4512420d341048297046611d429a84b70c4508ce1c683b2841306fc1b1826a82c30d8c0b0823283c70d8c17c82f506a65c54a0787a70202078c1c081232cfd078e1b295bf0252014401f41bf837e0694128824305ea035c16681e305f20bd41b283632b9e08241c683a684130d941b182090d321e9c35d812b1d991aee1b181611d9d1a661b186992b7d0e9e4ce9397266a00fc195c5651bce3d8c1954209a57a205c10441bf834a094417c82f506ca0d8c37283a707621aec0df46e586ca0d8c9c086e48d7706640cf86bb2d411b966cf86998256449a104c363041106961b181a504d917768f58bd483af46e40eb43cb8cbe256a0ebc6991392075c9e0966e83af1f6c48b41a58486035c0eb81e303490ea6a328fa6834b075c0d2838d069b4e5c438976283af06940eb834d06c6518a0ebc1a504860e3406b83630752075c1e5826f00a257b431385dc87971fdc13741d7834a0ea41c680d703ae090c1b184f50d7622f4a4484f883af478c0f380f321e906961b183c1034a3e447528352834b0d8c1e081a503ae205cbb142bf812e541a0d2c0d7057e0dfc1b181a52e722624123824318d60f041378227079617740ee811f019611cc8ee45dda3c649f487a43cb86c606944d842bf86c606944c48243128e09ba0f1c1232bd906fe0b9959c834b0d8c1e081b10349035e06b81bf10461acc0f1838b1752164a06bc36301ae208c35981e3037e0afc1d388ca857f0d8c3f541a5a81e4ac206bc1bf071a208c1b2836303c6035c0d282f905d601cc8438015008a04e47e18141202d069606b85dd06c61acc1e5804305d65a6486c8267016e18348fc8425229243f477f90990f81035e2ee838d06c60cdc136899d05d6123c86c826b1d4e421c02e829701ae43f403d924d057e1c3c37281a50346405cb8a90628bbb0d8c359939f07160e6c1a682cd0bba010c12c825505d63d9484390fd1456442480b90bb0572016c0d287e28bbb) (q (ReplayFast.packedGroup 6 0x43448e3851f0abe13fc86a40078be6434c86b84950d32033405b80b5015e001c83780eb1ce23a1c864803100d61b543ca80719c62436202cce87006217cc86984950d325b7a003c0770be6434c86b84950d761d8c1a8800700b211bc868405980b23a1c03891da8d771a642f990d3019a1e34263848708fa433486891db21aa116c0a98e868d3317cc86990d50896436231ecfaf21a2188e0b88175209e040ca5f461f8c2e430a2f9c0ef01ea09b2272c15321a9110e33e862d28b9108e1d8929c875b04aca48437f8ffa071423543278e6e483a186c627070e0ad496080930ed10c2e106824f85c63fa2103ccd9040e388a120c69f070e0244ba4893e84574a2c811820d0e9a0ab43ad922c840f08ac103929925161cdc0ad91ad0615081e12093030e9e481c8f38115040e36b2120c20d048209c4143824f16c109061208d2f073a1d84193424f862a0904697824f070e0c341bf87610eaa0e7c1d2c1c507690dfe1278387064e0cbe16c92c0849f0c541274327900a0904697839d0eb61d34811815b06170c2c6d6430d9b5a2fd439b91ad2512408c0ad830b8a8237d47cf8868849f09046978bf515920d3440292b9022a375c4348559270237d2120c2412d8223da120ced30456093c6eb8e15048231bc17f8b61112655ba127c97111ed081e9c08206848302e447b422b80362fd2103c5411be9073e98892f0839b08ac7d44181866e04cc0c040b1885202c4b4e84231ca600ac09d8442830310a40c080b12d3a108c729802b0276081a0c0d029026e519cb9390931f9e0534764408797ca17d45f04065861a021c032825b04a608dc00d824103020d9c37681cd23fe20bcb25865f0e0604a4014836f1df6093a0e6c37f257619d40e78b79173e2e2c0e6832e839f17d45cd81cf2731060600d8181043109061868003010e094c00d82410432100441685c48483096c001830d00ca0d9c1c883270d5e20bc18584cf2c96048caf6824111ae05b2193c367233e095c1298327070e4b02193c30d06ce000c032825b064d0dfe5fb8bfb0bea2fc2193d19f06fe1a5432f865d09ea4c54a3395ed04820c9c311956308ce1294bb5836e864f0344193437f8d3e1a8412e8123023e275caf6861f048207e21b7c39102d90c9e2f98466861b021c00d830d1766584c5fc430d80360c34193836f175e17d45d6436f8c0617f45f5432797da0c9c272434797322f941718ade864f180c2fc8bf2843323f45f74169978615145f340878036021c5fb868900ca19bc12982190d1a1fc43b0825b06e20d1c1a5816900360e7c5d1430d84a6537a10cd4df2b71021e00d868900ca021c0958370810f19b400d806504b6094c11b868d0fda1eec043834706960c9ca6f821917360c343168b9e864f006c5ce821982d24862043c68906e10196129836300ca0444a6f86ba80cb094c1b7806500360862000c08700020c9a169c0171fa1086647e94df17dd019600d836f04322b9c0328363233e0e6c12b825b04a627d485f9111208243fa10cc363233e095c129837f258101961b7801b06c6467c12b8253074a01949608ae680cb0d8c1698029251a0eb48cf839b04ae096c1298065043227d431e869880cb0d8c169802906de006c5fa86c100ca2fe42fe840117651b0600d836f11fa1aea31ec63d028e27d235dc36f00362fac5f78bed14e22fc234cd0032082402231ece7920da41ec82090728c1f1a24095811106e117ce9b9802d1e4911be23e846e8bbb147c2b245dba67626ca2c8d7a30717006c04e40b98036027405c801b0026008c78897a30252164448180b91e225e8c009801b004604a42c88085010600941c582350bb652f431145db817a39243204591800601fc0098083004a02041b1801b05ea497c11a87012e46202a286c0d9096e164205cc3630036027401180b902725ce48428e328783048c45e4055878213946bd812b2a9a1894b9f94df226e015488f8a8912aa087c4c243c19afa0f042728d7b0e9218ac4e1801b04e24ff21e0c4e51af6553400d83c0840b08148f344e589ca3592282c1332096410c3a3854d0eba33b2272c0fb2d5230b46a18d7d0a82357443f8c98867b19e419e96d7243d136e2cd86812f1d052e0a58153067648541d04473aaae4a6a1e0cbb11ade35f41d98b27025619b434687e5235a0f0464c86270bb635f21e0c12b0d1a1f9c3d987e50b6a0fbc44c8c98871b4f3c6bb40fb81f60e321acc3b1250903ee1e08ce301f6353495f83590d623e5a1accd511aaa354c1ac8a711a9d0f066aa8c8f06b2216407d8d4d06020f04a9286a9041a1ff4402874d0ec20d341b9839d14fe09c416c8287163e18a487443c186b2353c3168d5081f70d646a78d5510b2323c1e08d510602165c2fa94a92732414c3fe88050afe1ecc39c874d0fba0d342da91e7204603ec1e984850a4613942a543df8bee4864a9594650e92524436280dd034e0b04316956687830d646aa8d4f19c64e746a98d510c5a5af21d3cf8d09b50d661d38358871b006c5d34359871a35546a88d4d06b218acb5e8d52874f1a041d38d38876704acae9438da9860e321d3c54523fe352a1c6c53d163e35441c68d53220e338c61183a70b36170c1c68d530d0258ea1d3c2e300362e9c1068fe8871b308c1ac862b2f16006ca6f8ba7041a55b439b91ad0d5235521accd5106b2) (ReplayFast.packedGroup 6 0x47240188faf10ea011422e801b21b2433c0018033000e41bc0c3904f219a0f3c02f90d5001a3d0401d8077000a434caf6939303de472ca0790d71fee3fcc07e800e806704a408384f28063001486991c929750036003906f001a063c7d78031000e41bc006818f000a4bd4869400d800e41bc96e8046800b0164006800720de3be40028059000e41bc035803503ca016c05080a70d660e6c00692dd0092433c14294c9054e0a948648e6b006500d602c800d25ba001c01a906e80b70164006800720de3be4002800720de003402c806b03b64b7474380db0d660e6c02490cf0926017c15394c921420a84152805a80d70164003906f000a079c0d990ca806b06c47fb800d1d0e050c01a4059801a001c837818f1f5e0164018405ba192492c8614059801a001c837818f1f5e01647fb814521a901660068043000e41bc0d8818f00fe06fc09e4049801a001c83780490086116c04b84f880930034003906f008f00c401ac0971f5d0036023800d1d1e3a1a006c00720de00d40da90d7035e413c06380471fee00348668f41000a012403990d50852116c27f90cf29b250ec868847d216d00d60238035000e41bc02c93d921950166003906f24be0d4a023c00720de06c409e83cb1d4900d6864800d219a3d04003906f000a006c136804921aa4364b4c82670c92116c867805f092600d47fb81451f5e13c402381290052040c200904f128e06a44b390c3053e432c0d994c8808f001c837800d219a43540a28faf08b6433c249805f21b219240018f41030e413c0d48967218607ec24e4035801a433400296990802001c83781b1001a433413680052d32116c8678493219243643248267009200d47a080d5008e079c0f28571073638c43c987332ee20bbc8618285057d011e003906f001a433413680052d32436400181b1027200a424e4035800a10a4b4c400d801a110486c400d9e82121c01d800d008e016401a808521a20f441fb40359d0e121c01d800720de023c01a94430da21b642a3930080b300347438f410ed6016a023c00d1d0e43247a080e5090e1b6c3c387910f8640cc14490db2186185c73490d0801b3d04243803b00b2004c023804521423ebc86c85b300d6432499181ff0db600341fc406b890e00ec003906f011e01c424380d5000e41bc36d87912602131c0b881790ae226d48274059800e41bc86c800300d6023c7a0825f214216cc243803b00e2121c06a86db0f220164980408f892e125486d899521ad01c63b383fa80d743647a090c904ce1924001848701aa001c837800500d640cc26490db091e14bc865406b890e00ec06a87910f1e1d9c36c808f050a0a2486182bf0b5a0fea003c0072e2a01ac7d7814f21a901ae0808e9109ca3a1c002804500e6040403590cf038a435ca6c80712392434c86c90d50b1a15ec27e813b1b6e58e409595c11c2101c608081bd1f2a04ea035c45b09e60f2cb22405b8daa3a62018ce8702a24352003d0d502923fda002c0051d0e43540598e8f02a239147d74005a1aa001c34c85f321a6033405980e301d63d048378581000a4334243803102e205f40ba8faf209e188c77790d10a3e1244396847a8063038c7a085f321a60014866848721aa03ac837858101da432434c80cd26021b7c3ca80e109990016002823f219d00160718f4100ee03ac83780ed2192435400385f321a6033402d90cd000a11f486883dd0fea02ac28f904f02ea068c018815f01f203f47488ff68063124c02f85810df249a43798795015a1bf445882df03a900162f990d3092603ac83780e31e8243540038699016624743c8878f24fe1e1436c94b51f5e00c400284110a0239147fb403181c63d04075906f296a3ebc06680b3011a00c40b881750a3e3bbc827405b81d641bc0718f410d3217cc8698487007624743c88767126101662a384c68063033405994b5011a126431e40078be6434c86b80070aee4352003d0d7000e433c0358f4100b641bc075803100b24342018c0eb1d0e00c403885f321a6125434c944301e243240758e8700ee017c2f990d3092a1a6406680b3090e185c86690c30572034c937871d0dc650e40d58ff7209e042409c40d385120ae402f8279276a07bc85089e301ca034c0d581ad209e04247fb405b80ee017c2f990d30d32016c4d084e51d0e03b486480e18c92436202dc0710be6434c24a869909ca3a1c07690c90572430c02d87910f1e49fc3c2861721a20f5423e8e5f093611b4281904f0a3e05bc7fb4071a1b605ac03b805f0be6434c24a8699019a0af4070878d0f5e49e40d6904f2e2a3fda035c0e701c609b2019ce8700664282003d0d7000e01c4868806b1e82039c1a8406ba1ae001c03890d100d63a1c0768351a1920af415c861f21b501ae2f990d3092a0d4486480f100d50d4634c805b0f2203963698e9880e317cc869849500e21e443c786d30f0a1b64072816ba19203c4076835081cb1a642f990d30572432c0728f4102d6433474c823f1d0d05ae23d93010a3e14a40b8816b209d08fe05b83db08b6107a072d0c30be6434c0718e8721b239f4850829d047d01c634c85f321a60334263847d1e82039c03890c8800f001c7a080e301ca0d46743806b89ca41ba02dc6990be601c486940078be6434c86b84950d32033403b80071fee016c0d687af0dd61e343d484c708fa)))) (q (q (ReplayFast.packedGroup 6 0xc1c6b986af0a0a03ea0eacd7302c235c40dfca2902f318acaf74161ad523c1a0a5c0b902b9021e043814b02ea2f9c0b0811103a905865f38087029605e45f1853d02c105e609585cb0cde05e20bac14b1de2021eac3814b010e2f8c0ba814b0c4e2f945dd81bf1756178c269860307ea07bc5f481f70ca21f3c3e687b30e9a46b42da826f022507de0a5838705b24a4c13e822522c907be0a5862723821ad40a58bbb037e2eac1fa8be50c0616b40438be3113a1a040f795bd0126168c31384e7210222dc382831108ee5b6420341ef97d2134c5f28bbb0bc6052c313808717c62dcc33c88db0c564d141c891c5229906fe0a58627010e2f8c2d1889d03ee1a040f78be925ae024caf6802d04fe188423c88b7037d07de0a1814a83df052c44e81db870e189c02b95ed04fe57320bac53d17c1021e0ba81db010d0756b648be082eb172c5cc814b050a225c5f4867503aa2f9ca8087e70fca1fc43a691ad0e861d840ba8b732a5e487c31a8113073e0e748d09761034e03740fb4175829605d42e581d517ce54043f887610fca46b45f48b99050a225c44d8a29247618d431b88c9073d05d62e581d517ce54043f291ad02e9076eb64814a83ab2fa45f2862d29521ff43ff88010f661ef436381d517561bb45f08597291e192c81e83ef097259720eac8010d8e24f45dd41c98b2e18b43fe87ff10021ecc3de86c7291e40f4215864a836719f431688ea82972fa45f2817d17320d1c0a58be30366110c5b9417d82fa4e745f341bf97922dcc43f81128297168c0be8be70d022fa40df8b9903920d1c2f595151792092c2048b7303da08dc12b825b28be2f542848133006a052c72a41c9837e0d1c3158b9917d205f45f396392bc22dca0dfc17d220e2f9a0dec6811eb217120d9c17d2c722f9a0d7c3670d2d060634687e70fda1c8c3638095a3360254b1a416b82d604420becadf02fa2f840c08b73022219cc5cc962717c9060656f817d17c22f940b58b9917d219b4b13417da26e56245dd8be90cda06040be89c2830306041f78be917ca10045dd866d1756178c241952724262f8c20485b90c3106065dd859d0c4a2fa4336861b02fb18ac5f284011756120c00f41798d1a1f948d68be517c605d6a548be882d716b40b0c89d02c10556064847882870e1c35a80668227044c0a189d91989050e098801b170e050c0988111273a332a098c1312c72332a098ccc902d63204095817500362e1c0988cc529be0c8c4e6413182ea006c5c3941f042a083c651812b02f24b54b8784e7023e048c089842911e223cc47a8caf064619c4bac92370fce1fb43f787f10cae0bf418287b30d8e1b243b085b52e9a07441f98485198e1af47fd864b0ca205540ac862f026207220bcc01b170e32bc338868d246a1f9c32b87b30e720c7c106970f29be26cc9b58cc482eb328c08981150a8232e41df897b07de100497e8cc682d7006c08988f513b20582089c113199605d40af816b180a006c2118b8682d7006c5c38113199605d40af8c93025605acaf594df0c56328c1068cc92a3e007a0b5ccc71992044c665812b02ea19bc34587ed0d8e324c651893d1999044e0af8c9311ea044c3e983670d3e1a5ca038cc702f2132c657411380362e1c0af8cc902ea324c0b586810b36441c29e8c81160a328c26982e30982044c34a91150d3e52da0b5c17502f24e740b541759926144c657415f80362e1c662815f199606040be81748303057c6658cc51926328c1b38cc909a6180c8fa417da20e050a0afc01b198a057c64986050d12328c1fa8b87199a200cae987e7160a1ecc31385bb041a05cc8e08cc90d6a134c2608363227905d60ba8cc682f3331c66492df0bea17f46658cc50dda324a0bad39d02ea17d466441758722301465781332e1e00d4810415f970e324c2d68c0501361814651948707ea0454a508541198e5c3c1df85b90b464204bbe895c82875b2c6028caf0266057c0ba41138226050a0bacc81180a33341c8970520421b2c3a388050eba54bc1ce86451991057e3d3815f199905ae1c8916882bf207c65c4143995e3014099869d0d421ac464095c92016028452f4113ad9630146578133265e412c3a287391f0e297c3099015199a0e442ac86b1197253640899380826b18b42fd93ca82270e040b181870835042608480fb2b1655ec15b8bae821317ec2ff8054820f32dc0998c0c820308340b940f9aef2569a078d7a5050503b6200937f01cf014401940e5881e0602070c01b1765036eb8985c281a719d4a2e40cd8cea19ec6ef40ad8b3e171a053c5a311450286a3396450225023e00d8b7880e758a40478bfb244a1f9c3a696af17b601cc51483ad0c561534a6c815b138609c41bb8b8a811f2fec0398b79235e18942ce862b0c3a09c431f4073ad5e2f6c0398b79234e1f9c3f2874d235a2fec90f854d29b2274c5c5407397da04ac34887e70e9a2fec09596af17b6139c0398657171654240bd837480e74a04aaf404b8096040c0c6812880e300940418013010a08d43138620803300b400c823480d75e7410c405b81260ac202cd1e1253100d69d89785006901262498134808f161426a403b9ace159201ad6450a6d00c614682bd0c8a3ae2007c51f0ad10036a4594de800f0bfca68920e800b001c83780051d0e43547478151281e3eba002c00521a6) (ReplayFast.packedGroup 6 0x13ac27384e908e60d4401741a98d12050a0b5c1a90a2a04440b5809b0d12304c3f387392b6a0dc40dc82670a8a56540a64267822205ac04d86892b6a0dc40dc949f253e30420d4c11102d60304682416b82d615140d4809b0222001c3448143167d06a60b581a90a8a099c28a81330461099e338809b02221a241b881b90a2a511c043872f246d06a60ff816b81360444003868902d617dc15d81a918022c041c38371014240aa0d4d5590fca1d0c3f385f70b2e19bc04d8171000e06a400d8ff116dd06a63a691a1252a5d847c7835527f6138437b81a882d705ac13382bba85a360a133c16b000e19c434687e70fca1d343a181db15e2403c58041db8d1204440a1809a82d718046c48ca918763f7c6ce404d870e0c340268166801718040cb40078016001c0b58f5303b6146c34841db8c0237720b5c01b000e1f9c39c816b025618045fd956f18e905ae00d80070751002e0038e0f0c0251940a04007800e04441d9831d2312002ca5083ef2df9002e003811106c60c741d9918902d607543f291ad025619b444195bd0a8a2efc342824b00e600142aa93930b460fbc84085e509063d34b0c87f90dfe484c2ab855305ba0b94005400784ce0ecc00381da84cf001c00d8343000e56d4142949f04224a6439b8741114a1fc47bd83e0800f1254095801b0c02125c24980072702146cade8211091d001e24a812b092e0a1400d866d022a443404396cb07c2084400389432a4a493c92b826700ba0aec03c92170a42128c17087a2892f044c2a2857d1801124e91287e5235a43c42494495803619b434687e5235a574c249c087092315d42b9923a863b026c1d9831c891f2724b2d8c5e83b7006ca4f401380264ca2058d64b016240a20a6c14d010d02ae0418085017602f4a0140678c4e014c08f82a700ce04b471940678c4e014c08f82a72d9213c44c280672b4e11cc29b818d03b5019e9f7862704fe188425880670b0e11cc0558ee70336024406597192aa5121e1128bb287b70f6cad3447d99623802025c123023e012c20382b5a55e0ad2011c0250046101a239c02d0c4e16ac239447b810611b2239c27f08d90c4e00d831288df569c279412184c20482236c61d267e1882203c02f2c0604a216ad09b05aa101a1e0c4f909e651341e0445d9896486c6ef44238966476220dd729033510467f281531cb5101e73081531fd50fee876846b0e890f0e8f3920f15d50d2e3df969d07850d0694392e8854b151459a427580362f32139c68506d5090e2fa85f900a9065e00d830482af145407d414da3ce044a0a0c01b010d007608a801d028213d46d584e704e5050610385f509ea36ac27396a2803b007400d806b023224a40a6814102ae58dc300827482af065c0ab96490bf637320abc197003601ac17f814d0256586c28a82430bf61a3c3f287ef0e861b241a08157046e01a44a2837103c2599a121c19702560a941b881e1271a38020cbc01b0c02183c1529648829b065c300814d2c6d065e0cb8275026637320cbc5f70bf609d40a6c1332c91050608a801b00d604ac08c8929032e00747a1801b1fc2183c095961b1c9a0504b3783fb09f105060ab86f11f15007600d806b02320bac08a81c5029e05040a6801d048624a4095819720264e04203801b0c1e37ac6ff424385d6081c1a58243080d065e9d8813d2c8a065c74080b32d41101e27a84f92c8a101a121c20705d6090c27c84079cba404c12d84108487071412197152856065a1a5d5651585090e1038ea306963a3427a85d10ba613a476c8e931d89007600184f509f2100c32f866309d622f4203812b0486081c208801d1d220314063858d25de19048e48e7e882339747fe845b0ba640a2203c01b2c96397480983fb9e565dba1fcc601040d0fde73d909d1fd9084e1098b1914290fce94c811287c30f84088939d18c10f8662f80870b5a223c57a95db182e0b8c27387b524610f762a2808687ab3e343ad87cf2cc10f461c3806686e3006c1b843cf8caa0f2e095868c877f481c1d8956c8393180c0e494a886170c2ca6f41bd8b3606f21d6c8fb04a10e360e9847286a719cc9bd405b870e016a1a8c3870d850d1e300864a808f03cc02343238b4e4d42066c66f019906a60d48f80860b01cc5fc42ef9ab62b3215bc5e7141d0ac62d483e0854f168c4eb42a5866e59da150d6e30cb21e7a14fc0a120150a0e39189c304e2466a13cc3b11fd1099e17f929d0cb655b2112c161044a07da11fccef05c62ca2112d639044a1644a6f8229047e04ac346867101f508fe02a87e70fda1ce436382350256327463c8aff05c658d409a862b2bd6325a11ac3b12531089683c92cb12b20c5404e84e7193635fc6778225022a479c4a1873702b646b429b854d26de03ea112c4e715165d944ac80552e36254407d93b70cee081c1c6968d295251740e287fd05c611ac9ba8b288433537c9c8822f043e24920ffc545022507de0b081ef906e537c114821f045e249413241d58256200a0b0c83903de30a40ea8ce9004e2eb46b981611ae204ac2d88c9482c307bc0b08c2883df35cc0f781f71ae6325443f80fa83ef35642ac80fa83df4f5c0ea8ce9004e2eb46b983812c9e358c0f08c950a16487a0eac0551ae607bc0fb8d71145218b40ea8d6c83ef05840f7cc95185207bc6b18fdf01f507be64a815d1852)) (q (ReplayFast.packedGroup 6 0x1a0b7c7e7005605ac3a6816f0fce1d340c294f12d82066a0c2c7e70f6605ac0c296c129cd061600a812b00ea01e403e80771d960d7c184918d05da088410693a30b6e20c42ca86850cd2061482f8f5f031a28920c2c685020a0fa4017416f8b5a01e403b807b109e53c44228ecb06be463417682bf1e8a4154a18818d248d05ae3f385910e9a006c0aed4f5113d00ae00a815d00561f9c0ea893880571d34015415d86860c5445c815d124e0efc3a781e282bf0674a6f415d802a22e4339892f0c021a343f3874d03c500ae00d81e2802b0574015815f002900ae0b5816f0056006c422402b82de05ac00a802b0a8e219a015c16f002a05ac015807900ee072c08c81850df6481c7c396a9109505be0f5801502de151c4e741eb840200520b7c1eb002a00ac03c8077039604640b781850df6481c7c396a911a908060e5816e83d7006c00a81cb02de229a0edd2e12ad9005600a81db002a20d400a807702ba20640b5880900f64d6c390928929e220520f1c88529e2238a0b5c16b03c615244c141e382d6005441f4195803622ba0b5c16b0a8e06520edc01b101d065600a823102d700540ae816b002a06540ed8814832b00540ca882900f201ec1bb8755100a52a4418968900550656313802b032a078cbab88a683c7005497c883483b71524474419d841a542a0cac6af139d05ae40c815f8a922452015c16b002b00ac3909289002a01e403d8377120900ae00a802b10e60574499807700f64d6c4ff402b802a241400a899f002a057c01589bd141601e403d815d126619dcb73854d0e9a1d6c3aa880509ce27fc1cf839d10fe52a40e282d911b220c4382804c80570aec00ac15d002a00aa025c2e3088500ae015807900360654025884f108a06744dd419584ce248a025c02b0096076c3ad819512020b8cb1541db80f201dc03d87230e9a4d6c1bb8900833b219c0e988528337044c2a288e8832b01e403d83770e9a1d6c90e418ba61617444b5416f80ee01ec189404b80f201dc03d89230226219c1bb87510e4e4d6c4e7402b8096062c0158f2100ee01f403d8f4b1ed20aa44fb404b831600ac03b807d01923c84a998f6880570654025818b0056032406384ad072a05ba015c1950096062c01586830d020e44ab1816f833605bc0ce419b831601e403b8f1c80570654025818b238e11e40f1802b033605bcb88819d80ee3db47b38f0b0a0626344d28551130d066e0c5807900ee3c741a28f1a832b012c2b241938c4e05941538163005a0f8c16b404b83160e1c03a84e70326058c0b281950a6a11dc23a819b03d65944025419b89ce065429a83d10c4e0e1c0c98165016a066c27b819d04820ad44f1419b89ce14d423b8627070e048c1de82a704fe0accbd7868107b1012e313838703d6032c0cf812300960a9cb8c41958c4e0e1c0c9816502c6139c84b856b007612dc0f593ef033e048c1004193833653640da88708317064c0c5819506aa076c03c807b07524164832829d05320b3cb96830c875301e403d84c3130623a41bb8755100a4a6c4b04355a2e20eacb8f434380362212133c545122906560c58093139e276ca09807500f201ec08983770eaa2014a54883108ee168c0ca8e1f141215344ef921f118d0656313807900f609fc7bf90572e5a5362048c09101260a9c30d862104fe34ec0b3419392ca099a0c5c18d00ea02660dc84f4802b5db40ae801b00f201dc03d818b002a5da40ef809900c2025c78b86111e410266351825c802b062c1a1968909a200544178061012e064a00ac4d10d5e163c9938015031a026422f94e481330264a1a8e3b08c9026603e80771ee23ccc0a98e34802b134499386a3033e4b3c04c80150d5e163c0dd81390465062e1a196890d5e54c41aa84cf0316163c0ca81bb0d2a15bc32e85311e090656357858f2d12064c0ca92cf013200547488232832720c403c807700f63c5c79082cd0c2e3c5479485d11e4d062e26780752a621abc03c807700f6064c0c588d71e2e0b3c78e4355aa6220c4357807900ee01ecbb4858b2812077c0c9818b1e2e3c8469d82cd1e523c542ea95631e3d0d0e1a188851116211444686af00ee01ec97388a7106213049ad82e30bfa4e24328434386aa0d0c47388e307c21ca439387d90ebe240435782e3297207142c984b90ca217f41d443e180ee01ec9ad890087534b9c418435580f201f442d884f29e24dc43a981150f424e04430852b10f10d0e9b8831d822a20ba189d35b2ce652e20aed39d02ba05ae0b5883a82bb0c4cb60815c862721cc0ae807700f625c44f4801b017222acb1288d8857715044be415fa9e2057a133c9ab0a8225a2118c5451035076e2a2897482bf006c455415d82ba4e740af416b8a9225f20afc54512f905769ce89d481fb03f42a285ad02d61a24088815f01360e1cb0181b909e6057430283ef2942189cafa81130d1a1f9c3f887b30e9a1d8435c820d03b63474a3f8c5c83b703f42d6816b0d1204440af809b070e580c0dc84f325ee5df40ae86052bea1a343f387b3284216542dc83130cd1057e07e800702d616b40ed8af5164219cc30283f50d1a52843f387e50e9a1d0c807815e83b7151407ec0070222076c0b58b1d15e22cc459686730d1a1f9c3a687e50e86145c3398b1316021f54bb09295278e08c49fd81a301fa1c6c934890c8373) (q (ReplayFast.packedGroup 6 0x37642d189a70f720834b3a881302e6015c7a3427b8256200c437869084470f2c337812b100619c46ec89a709ba088a129c12b10060f2c3388ddd28ca374c11dc03729bd060e702800716b1023657f801b1936058464e83b3170100de095820d051a1c943e88095050a094c138828f05260b74172823b0b22083414687ff02561dbc34687e70e720c6418f86570606060c01b808c84771644106828d0fa204ac325862b2bd60a343e8812b0ede1a343f3873925323214af38c8a811b04ac2c8876f0d1a1fb43dd821f066e191c244808d0db61c3c11d85d92f4a57aca6e8d3084a704ac106828d0e4a1f4404a8591066e270c315864d0c960b74172876f0d1a1f9c39c8319063e0c0c13d82930912060c01b808d0db61c3c11d90fd04a6431a13dc20d02560a3439287d1012a4c244e1862b0532193416e827a853318941f5427b8b2208bc10f859d2f46083414687ff02560cdc3b7868d0fce1fb439c87bb25320c6432b830304f61c64387924d0bb253747a38d30851b481c3f483cf0631002600483de84cf00243b2412f801204ba118c0090f4508ae0049260844300248544201801251ca0f5c0092871078e00486b683b7002437541d580121b8a0cec0090f5d066e00486e8832b0024395418b9d0621ea0b7d4c5040d036606c85ec82d72c5c0e98b4882bf2f6c5a694651bd9057652e85491941046e300841c82132aac2a48d9081cf4c7cb1040b197721524519407d80362254a53407bab6e01ec6fe807d1ac21bb46f8801b17be02c462c96891bee47fc417865f022a13cc90783ef0e7a1edca478dfa816301ecb1c8dfc814b071425c9768813f177c45e407b80f601f46b0809f13b237c204fc09f16a20294a32409f813e5b246f880a58c0237ea04fc09f00fa35844e287b9041a05cc02b80a388e657b204fd6c91be101f604f8dfd003601f4733868f0fce1ce45ef80a31be2537c10692991985028e004801b17be028c08b811b013e37f403e8e670d1e1f9c3d989c10c0a36643dc879d07ea5be410786bd0f8a37ec260801f27e6484c15e84a10c75028e04f8dfd003601f4733868f0fce1ecc5ef954b246e083432b94df1be250846cc409f813e5a24b548dc11bee103c03e8c59026602c204fd5bb1bd101f62898dc080f7006c5ef407985120a34853403f803600fa03bc4a9090101d633c94fa80b7045412e405186fe5a32015c627070e139c11592c100b6056c10d89250a75004e194801300a200ac169899680cf0fdc0a481531cc500ae194840104c216fc2de801500a204a41ad810509a600ac03387bf0bc2476c30d4067880234f2015c40109a60d2c2d68687066e0d8c0f4848702120b5200ac0150652039a00ac01500560ca407685ad0b7e019ca518371066e04ac10384870bfa0bba033c051065204a42de80ed04c204142df801500560d6c033834b269a160c2c284a909ae1a1c306812b0c3a081c14d85fd0b222d946d88acd066234ca033c32901da0054015810922090056194826100a20b4c009835b1c5a166c7a383710c4a0ebc00a816c80570ca413082d30026014445e835b23ee00cc2df802b276e005416a402b80a20ca409480ed006616f408285bf04c216b4009835b004200ac1b8833705aa019c87589531c6d019e2c287bf044a513a015c09d0d0d00561b88f2b0f05002600a80670fce00241e5867103aa2692004c0751212065403d802b11be46843a79207002a392c03387e70ce61a343a29761013e002405180772ab21804ab791e880ef01ec46f91a10e9e0efc4f7407580ce1f9c00a8075100601dc03c807b0056005433694c700ce1d6c1ce864511a901de03c807b0056005433694c700ce1f9c3a28009014a028cbb08e4b0316200a03ac0670fce005401588b510061ff4a97875b073a1914480406780ce1d3403c807b003653a2033c74d29e2005418a873902be213c033956d116a04ac3dc96c902b9019e3a694f111d2057c42780150f1601d403e8077041a05cc0dc838709e60fbc24685450226240426088e707fa019c27a415f862a1d34391807700f653ac0cd83b102b900ae0af801502d600ac0b789e502220754502416f82be00540b5816f100628120b7c01b114e005409594df11aa083411481db10d9057e00a802b02d606741e5811102be078c0b741db80ee01ec0ed41e3805600540b5819d0796044434686070bf620c400d81e300ee01eca6f820d0a7a2764112820110ad078e0f5889e833b005433686711349057e00a802b033a044400d815f113e21f444088af002a1a24182807700f6078c3a887550e4e2014a5488310a7a537cba5884483d7005434483050c0e2764445415f8036067400a802b022205ac00a807900f607ac418961b0d1a17ec4f2815f120107ae00a81eb244a08840ae88f9119a1d3c3aa83070e8e20143e48992844301e403b807b0a7a537c106950b116a213c100c3bf0e4a0a4a0f5c07900f627bc0af8908833b006c0b5801503aa22bc484959526e105be4d7854112d905ae015816b02de0054088819d2d82271c2a2896c83c701e403d837a833b5b240b7419b80ee01ec149416f82de212c3f3874d00f64684427416f8336006c0b7419b8fce1c8c03d8077052608343a694f1002a0444a6f88f882df005408887e70e4601dc03d889f2e96537a0b5c015005605ac0b781858172) (ReplayFast.packedGroup 6 0x24407d80ff0e720384ab6956b02c103fe3a2904a81c3309c015808d003605d407081c50e721d34ab78b21070e0ed408940e1811a309c015839f0eba1d1c00d81752e0a04cc07d408d984e074cacc855301f5015619c8041811a010402a809100562174a988387150101560708041193a0104595801b176a0c0419b82251daa0152070c04118622cac0208cf100aa0b8c07d91d71939010602080e100360ca45b64041847e038418180910082015431694a900ea1ff4402801b0e9a1d8456c82ef073e08a4a3f8177070e28ba020c1610b2e19d402a82430c5a52a496494cd20a601d43fe805d04723e3c4a783d301fe010413340e181c208fc17f86750b960154a5487fd0ffe1ce43a391e7067e0454149882f00550a4e19b802b01f64e741c89381283615948ab423f86062bfc17b90052eda00aa070c055060600ac0708aef1f7e0894121829281c30cac1e880911a7a03845ff8a43047e4794607432b80561abc69e802b0d621abc35090051ffe0146316867500a10a4e2cb862d27ca4e6472b90530ffa1ffc40080dd052615fc3d987bd0e26399481e8795090a5e4a181c32b00aa0c0c112821125910cae00d80550c5a0c0c33a802b16da0c4c1b28b90865300acb548f4c84cf121413341b38bea06ca181c67500aa18b4181831385c65172181c05506061b2c40294a886070bbc4a580fa85df00ac00d939d17210246313809082af2ebcb448f4c8123055c048801b15b22ed4046809100362e44015805505c60e743ac91ad29525a245d7415780363d34048c0910c4a0582048c62701222cac0468cf102ae30c4abe805482af1a7c0704091811a024467080550122189c0ab8b1c847f52a41a6880480a30144a5441578422093c048869f00561f4c61040e18fa600aa048c05501c2151434f802b0fa602420a5c62d074d0246313814b15de2c8417f809101f5052e1718211249e3fa45ff40e18a8a189c046802b1622339c108968919d6090c31683b680df0d9c03740918d3e1412046d39d005700ac07081612a9a006c095808d000e3d343dc820d01221ad40b983d11f79024642e954d06c6058402a801b04461f9c7a680070e9a0cdc147900506720016125800506da4c0a046c02b01c2553405c802b01c2553411187f10ec2058402a812b0036055c0468bb517225af4a4895f924320e74315854d15b2071416c93ef009a5ada046c02b01c2553411187e70e72023464e8c2f23cd023601580e102c20154aa682230fce033c0ab874d0e7204ac048808d1622052ca958a290476168c138862b1141024602a954d02c20a3c09587b9041a088c3f686c70fce1d3439c8627070e02ac0488c7919d6479c3c4811504e209f49aa8ce102b61504b77856119c9024631380ab070e0154147812b0f72083411187e70fda1b1c3a687390476323464b85410372092c34285a30f12324413990811dce158430b831105e20244086423b874a48620abc02b01c25534095801b00aa055c11d8a8d145e295c147952b14520d24543423b803615245d2816103df04ac20e415780560384aa682230fe2058402a801b011a055c2a481ef15b20d3458841ef819e2e920abca17019e28ba0a5c01b02c200ac42a8ad916562c940468b110cda0022070c02b003603840ab805504461fb436387e70e4604ac11d94df041a02540a5415781c20cdc2d6822500365b2456c414b8b222e42070c02b00aa052c0f781570ce6038440e87f083ef52a410041578056006c0a581ef00aa537c106822915b22cac9428edd0c8a3fa20a5c01b0b5a07dc0a587e70e72055ca6f820d2ada3d320abc5ad03ee537c106956d17222e944b89440829700ac2d681f70ce603860ab868e805703846a29039060605840a58cef00aa00ac594823f04220caa015d2cb151635142a28d69029633bc4ac8c9b09ce3b9c1e8856105e200ac138827d2d9a081417780ca860735146bf85411abe03ec2d68315193621fc243414ba20a3ecc4b8814a85f709842e142ef841a045412042ed8e6e55b2172c0dd04550b768c791950a5241aa16bce2d2e350b3e08990ed1b850b2e16588ec857f4a6494e8c0685770e0420b83c51022267215ac01b09bd0ace0e6809905330a64872429b87e6021a056c31f2532046453140998132373413a822904ea02646e689991b761014abb8aa30c5202b4a7c898481330a6c159820704461f9c39c801b179a09d44cc8cb323ce045408c809915450aceb1c829b9bb2311c9b48d871b8a0aec684801b179a0a6c14ec7fd0ffe201439c87470ec249da14dc2bb1a12006c5e6827504021fc42a48aa32eda081ca118dd4840354bc90f84a305fe1d843a086cb073a0e7cab691fb01ba069c100427584ea0a6c6e68b4304220aec6848dd505c6493c659429b85360aec6848b4300362f3415a96a9188e0a7439b8739235a1d6c15942bba73a081c14d8dcd02224da405c8dc48537081c00d829b17990ad69b48dc485671abc6ec82a9a43e0a9e97f839e853b0bfc18c956f041a537c6e6429b853a0a6c623429d87624a1494e89d901f6181c292429b84461f9c39c83b1253232ca14cc5cf0ee90a4e33a862d0bea165c3db87bb27820bec2ec428f8c5a28a2146d16d0af24242056c3ff015909ee125971529ad094e4ec94c28447006c13d812b10060f2c3388bd304a62d1c1118dd30cde))))) (q (q (q (ReplayFast.packedGroup 6 0x57e4a2e94df0eb618ac106828282bb028cb64801b05c62b741df94df0ffe0834a978645250905562ce862508da4f6c0aa826481e311b4078828127b50406080815d02de37840ae8101033602e4628419b80420784080815d1976006c5eb80a300f619b41c0846b0e8a1f9c3fe83530d1e066c6dc416f82020574ae540a790061f9c3a68749014e46820aec15d01460444080803e82bb028c088812b003601ec0108f11112a23bc00396c710c6083485641018c4a51bc01097a3020104260f580a28203568caa840a38146315c660807b004204046df838700362f741808d9f00aa1d143a3846b0eba07140f0839f1a31028e03d8101014600ac0ae8757021205bc10341099b7e04246f785f905a237e20b7c101014605748d68dbf0cee1a14125862710a20daa0aec02b1b2e04246f787b10f9a1e74103824b1bf2180c260864b0c56189c13940a3804204041a889bf0145040600d8bdd19820c046cb8545021237bc0108171169e084403d83190e6e46b43a192890236040462b411b8cf2487c02a92950d5207c419f410180362f740848def169e08446608d9f017204046fc4109ad9237e46cb81090982076a084cb4f1bf200846cf89711a320b8c03d965705c6189432780ed226e54a4078410197ba3464171924e81db18ac316816e8163130401540a58e6e1ce48d6875b055100ce3f887610fce1d341cf839d11820dca010c01b004200ac01980a502e60834076810915562f5c2f88222814b092401981ef013500ce199811b020202c4019801b02362e5c08c80a5162e089419996891a2a08447dd8d168237046c0ae82252d520cca08dc1f30162072c11283332d1201ec00d95c9023507ce0f9801b17b507ce058822506661abcae487d302bb30cc058c0a506662874557807b044a5a245568675006629bc3168312814b0894199968900f600cc0ae80b1155e2aac5378aad0bea19d4316968d014a414a058c01b00660894b44807b01622e5c5ec8bdb03964e620aec6af0c5208a49c34101804200ac01986ed1a2502c60198a6b044a1abcae487d31865008601083330162092408c8e670a3a0404aa540b180422ac40588607155d02c610b80211562006c519815d04a602c455541e3a466152c08b81e282bb006c51981f302110086010815d042f2ab40198429044a2a742898217081e2abc2fe918682bb5a241124021847208940ae842900365a2401096a92b9231046298513081e461c2fe8c54847300cc535415d82ba5aa4112415d80362f6c00d8bc716e204cc28982250d5e10a434a8fd30d0217f45ec411ba7322f62058c11b155d00ce058939d066601ec019812b02e60834b63815c8163006c0584225a69638fa019d39d00660cca053c62b014d07ae30381da8067042400d803303d600aa0f9c359148d00ce9bf840129be583401941ebae3a3654303810900360d64a824109813604220edc9d90055066e33b84ff0d5505fe3e48db882eb016404d94e080b30cdc04d805914e5051600d8b9a80b3016419b809b2a59034e00d8bf080b30cdc04d867302ea006c02c868d0fca1fc48d682012b09017606e805c80b30cdc04d801b00b20e743ad875d0e721fa43a391a72b0a0514907405982ea01648d391af2a124f1c3f28645057a069c25180dd0e86017602e863880b30cdc04d801b0ce6016406981570c8a0b8ca6e8a2115c22014907876102fe0e7a069c059066e026c00d81750ce61a244f0830516b60bfc16d82e101a6066c6e7851109161824176419b80361a2418281011db9016600d83370136016419b82850136006c0ba867302ae1914a6e87fd0ffe20143a687470ec2403c1cf8a612e6a2e2202ec7ad0f4a076c0f5805d067505d600d8a71066e026c3448ac12b920c120b0c94d0055055e39b8739235a1d6c95686a881ff19b43a492492d8e1b14319803d050e1fea073c5fb0cda039c69280ff0f824c0c683874f0eaa1fa43a388050f921a3a07fd621104239bc3a240e78bf6039c3e0962110421d1c322923081cf4c0c72587550c8a2014a6e40598d120c1466886e100b22d6c313815680b3319c34483051a4e19b402c945d01fe039a02cc6891a4e0c146688c670dc201644f0866d05b60b8406980ff29ba54943fe8287128103fe3448d27060a334487880ff1b9e1cdc28886092b61034e4108f9d067a128c31c81a70f4a066a02cc66d0d12034c16c82e102ea07cc93a80592c41055e63389e11a4e058411280d381a60e742e88156844b19b434482d902ea0ae40f988211f3a0cf425180dd034e06520f9c2370ba2279c106952482eb1a2498196cd0e9e08343a3962313cd05863368e130b4605840ba9303040a1f543a78747028b05141a9417584e218743159525135a20820b0c66d28ba493c725945f094607cc38f41578eba1d1cb1040ff860a373c63386e1091503ee6ff800716a5038621f802a812317d41fc408d96be18045b3404184fa5c64949402b803600ac9ce804080ab19dc3ef4041808202340154041808233ac070809100560154357804101f6197c335868309ea30ac08a920f0e6e1ce48d6875b054e1aaa07dc05523fe00aa070c02b00aa1abc97380411af10246015804102ad0236b44805580aa58e40154055805601548838fff10ba00ac613808d01222a0c00d95c902e90246613802b011a006c0ba82ff00aa) (ReplayFast.packedGroup 6 0x2fc073820d003653fa098c41f0bc212b49a0410187fe5e8c4cd811f06c205940aa40e7804e5e8c07383ff080a2614412802681cf009cbd19499017d03962a080dba726001a05fd4df004d029e6c381331871009e013868900560dc41c8851d2245016602c94e0814714740154027805614740888027000e4efc0138111244a028c00387e50f32150445d8d8481470444a7740278222009caa080a30fca563408893ad114a53b2051d22511c9009e05180a7022200ac359851d09ce009c05f838122b63b9c0f082bb248a20cc0ad80db022a176c0cf40dbaa9e250c3a08ee319a902fe27381730a861c1a053d6c10222563401596c10222029c303847c814f5b04088847d00565b0408880bf186e366ca5786270c5a368c05393ac817f200c3f686c71292151462d8dff0c4e029c08940a38222009c26f8027022200ac5f6860717e2244c01381112b0901ee4b795230872114474f40378c4a139ca6f80372b4624b47d24037a9be18942ce80db2e7e22dcad197a329163e948ed84e7096a1a8470f803700f601f6420802a80f706843598612806f160c9f84021a74a3472003c07d00f6039400386af006e01f40518c15004200ac2c592e71a2a340c9d780be81cb01f401b81311a2a001c35780a3182a00840158d031ca602fe8129668812b18b482d407da73a001a010c0070dda001c04a91ed0036001c04a939d006e2e5cb44807d06ce305417f80371a2a001c0108d171daa5db458b4095800e4e7403dc0a300f600dc6818d11182a257c63f407d806e001c9ce8d12806f006c003803717b6025404386af00fa00ac5e3851301462dc49738bd90bfa039204ac0372c0901f601b809500fa2f5a04ac01b006e02540518b70812b001c03d8037012a006c5ed8add03662f64b4495bc812b006c01b800700425db4ade403781ce02fc04a803703a601ec00382ff0cf204047ce96e3041a08dc6dc86ed0379039e0519681006d02fe01b81d301ce084408080a32bf5025601b81d301ce02541088101000e58e40a54095806e074c073828500f6025417f839f2dc61d648d68275295236f204ac0a3006e074c073807b000e057462a8c530c5a1bb405f804b8bfa00aa01bc0e700f6001c01b80a3009605746278c550dda1abc01592e718a6025431685fd0f9a02fc8d681c52e5e545a025c0e700f6001c0af804b0d5e029418e920e8097378c0258de482bf039c01b81311bc20c2c6f24131ad12001a04acc5518a617f413b4037826201ec07380070d5e00dc04a9689029716b4073807b18aa1b9c0a58c528263039c1088de5049e0b8c627924f026105760518c5082030bfc39d40e7800e58e4073815d135236dc0108101070e01ec62782ff0266412c82187450d961d1c050855d0e7220143ae920f2a5e0e741cf8115044207140a784f904664724817415d80f6028c6c081d30aa65664afd41098a3200aa080c0e700f60e6c0038b4902d64b6cacc963915e5039e03d80e7012a2bcc17f80070d5e141459e40e7800e1abc1e88020814758e40034095ad52001a01bc0a52add002616f82e70c8e06740ea86d70f0a4b64238848c800f0404051801b006e025468b8ded136e2f6c0048b4d02be001c108812b0ae2315403d95731fd23b74b7f965b05b60b840d684ff094608c2004c01b012a2f6c0808d170146002411187e7197e1ce418080330631002608080951a2e31543138021006e37b4051807b08e619cc00d8bdb136e26e465f80091be6029c1a886052bda00aa04ac1010146039c084807b10061f9c3f2874d0e8605bca32809502ba305453894912c421f0498196d482bb008408080a30212039c0b79465012a2c5c48f807b102631fc924811506a246ea04ac0a30212039c0b7946500f6200c3f291ad0fe2057410781f7012a2bcc42f8b0302ff200c3f887610fca46b43f3874d204654ac90c923b073a28a40d582c101ba128c38b4095814601ec073816f10061fb436387e70e9a1ce404a8021070e189cba1823b08e605fc1478ca1197a168c125868506a23d1cb3a802b0b120daa0bfc0e7014601ec40187e70e9a1ce40b78021070e08ec3f887e5235a07dc601416f81ce028c03d88030fe21d843f3874d012a006c0808021172e05bc1c3862702fe2dc4a3f8b8482ff01ec00d80a3051e06fc5ec416f8202006c5cb80a310061fc43b095f915b9042603d803700362f5c0808d1301ce028c65d80ff81fe54aa073c0a3006e006c080812b0c02344c6288bd700f619cc17f80e7169657e43ae87590fd21d1c8d6817f0d1d039e051812b006e1804628801b17ae040403d82ff050a039c65d4095806e006c08080a3041a04243008d13012a01ea084c20d021205760518037250a1ee462882230fce1ce494c8cba8213083403d801b006e2f5c0518101172e19b440193cd0fda1b1c1f78bb9112a008424291a309e606e456e4095814619b4095860118a22f5c0ab956c806f006c08080a32d92025468b8b97162e537c1068037182a07ac9424095a9be028c0ae809518aa088c3f3873900362f6c1069299197d0256a6f820d0146057404a807b0cda05bc084818082df028cb648af302565b1c5814095ad92006c5b88add044604ac3f387ed0e461b1c1d8809482bb01ec051801b02ba2f6c1df875d073e0ec4b7f81492539057605186732d92006c0ae827915ba)) (q (ReplayFast.packedGroup 6 0x33a05dd751195902be05780bb2e863ba415540cf995a06e4ba84033806616b44bb8cfd007e0442019cdb30736033c65480330d12065a019c803060200ccb6340cf8d1204ac1b8964b02f50136654828f194e168c3428669000a0e1c31380ab04461f948d6812b0d1213bc35284ed0d6a01349de80cf0a5a035c31593ef119e282413e8ef481af00149e582d914020c32067d3452c5a14e2026c5a30d0a19a40b18533268a4adc13d401f800a189c11187f10ec21f948d687e70e9a1ecc095923b073e0e74514826f0a9a071416c862b0b6e4fbc106804d02e500261c383d10f120c34120827d0ac616ba002c01f0012001408880b901ad002e29a8006800b033c00481110036007c11187e7025602e40be80fb000a044c261800a800b0d8c3a68739066e479c08a817f000a2d4a0bfc53f00a905f6004801f02220a3c7f88b0e81f7002408882230fda1b1c095864b0c56007c05c85ad02fa0a9407d417d801257bc08840cf8012044400d801f04461fb4363812b15d20a3c57180cf02f305e432540cf803602e40be84c315b5007e00481850221002600f80cf0256519400440cf803e06740b880090422033cabc86e12d660c6439b8743251205fc63a8db319ba4684bb0833f252a15040db870a82ff007c00480cf04221b8418c87410fe21cdc94491ad02ee46ac65a4177a04648ec0ad854d0a4200d20afc15b006b5364003401f803e2c4c00f801b15ae2bf401a82230fce1ce48f380df822a057a02ad381000d00d600f8aed1626150401a8006803f002402a82230fe21d843f686c70256007c5b3817705ce0e8c06f865082ef015411187e70e9a1fc43b0801f161e0c040d0873923ce045c09587b302ee1ee410a820f10ee2d9c0bf87ed0d8e08ac0d3834709762cea0d3cb670c5618bcaf78b6283430e7c0d1837482ff0b7c1ce4177822a1664b3c85b4811b16649698796803f007c0ce80550256088c3f387390e9a1f948d6808916160a3c0df8b088113486411d923b038a1a84b9740558b5a0154300808d1616017457c405580aa00243dc820f0d1a5d3c36287e70fca1fc406e87390e9a46b41e18317011252443a481a709460af40bb8aeb109243da0bbc1f700ba2c2a044c0550d1a1f943a187e70e9a0024587841515f50156336867315f5007e07e82230fca46b43f387390256006ca7b80550922007c043405582261514005401f90ca05fc14d400b96023e345c14009833a006c02a82230fda1b1c005807300122e8c5e28ae901ca58d4a50862b2bde2fda004c00b00aa088c3f380730fda1df43d981710cda0a3c0bb802b0a3a00245c98b9d003e0394044400984461f9c3d996f90fe21d843f291ad0f1648ec1ce8a29243257e425181a710862b6c2a080e5001216ea0bbc0e7110e2e4c5ce830f0a821a148da817681cf088c3f88761145257e431595ef15c501560058a0300e60684336805515a6589c5b540558cda01cc02a8ad52c4e2dfa02ac00b10061f943a18073060e017402a80e715ad06865c78ba315d22df417197372981002e344800a833b006c04d82230fce1ecc0958173041a067407285ba833b026c0958173041a088c3f387390f6616b42db93a30cae0c645df868503fa54120bdcc3b20563622072c3ef01c905de840800680bb19cc18381ab02f61d1cbb0833f0f9605dc0ce8075252a1d2c16187550e9a20143ad923b073a128c02e41778ce605ec3a39761046e1fa4183833f244a06ac2be815b035a001c0d9854d09fe14dc32f8663013217ac0d0862b02ee5a320d9d59902ee06820d6c747067e148446e417b8e9e1ffc0bd92952476148400341ab8356001c0d6874f0ffe5d1494a41ad8356001c18386730fd21d1c34697610b9a1744377852300e906ae183867302f61fa43a392250d1a5d8419f85d102925a320bdc74f0ffe4a540bd923a83430c1c19f9333060e1d6c3ac874d235a046a0cec67300ea4a543a7874d0fd21d6c956868c806b0cdc34480c106e200d4815417f841e05fa0cdcd8b195630f41fd8bc282d704540b54181a63e412a0b2c1652b3d05be08a820482cb369c2a08165000d05ae4a191e702b61cdc366853682cb38749c08ab5022a2fbc0b2873723ce334a0b2cdd113d6139c3819381023e07d433b9289235a2ad45f7939302ca4044ad48cd30a9a14ec353815b0c564cb49aa41659c322ad45f784e70e0627acaf68cd30e8646b4180805518d21c14a54820682bf4e040aa415da442408a0aac541000d052e49d8463005503060608d0a81e308441d640c199e603c42a28d050d5e0304683968901321a54687865f02634a044a740c181e2342c679814b0f9e343c0608d050d5e1bb401592e712920262078cd0d026203c411187e702971ce400d8b9529be083494c8c7c81e303c468389d9002904c668380f19a1631f4536891b0c02039c58a81b909ea343c08a812524922e52073ca6d050a033c5ca8385024a097205fc9430225028e1c882b280f719fc7e0403784223eea00ac027017e005412f826127aa5e8474a821f0036039c16b8229016a44dc312859d07120df407880370d49005607380bf0036009c344859d01460b5c11781311f06005403d4131804e02fc00d80e705ae08a4312822f0b3a5e8c098938101e318942ce80f0826335044d981fb08d901ee312802b00f604c4a0340a38146) (q (ReplayFast.packedGroup 6 0x1660028b44807f00145734015800a28f2004caa7000b00fc02d8005001200544ec80588013088c3f3873900e200fc00d800502e60834031800903fa1a14039929928e1002601f800880c7088c3f38739007e006c0319505046a5d02031c03f02e6083411187e70e724134a538253005601cc11a8063015a0c7c18c81190cae296c1748a6880e7088c3f291ad007e006c039407180e200fc02d8173045205d2038c03f02e6089c106801b04461f9c3f28739235a01c40449381022a0c7c039c08300e5022682684e7007e0da46a44071800a00fc0b982290a0d0176833916d0a52457a02bc4e7000d00fe00d808d007e5b24a6f821f020244da01fc071011201740388057007e001a02bc071011a189c055801f1dce15841788057002a204c1e8805b1fba4044ad28703130a5bac72385830b0e14ec0c9810d144e048407b405d800a015c00a82230fce1ce40698cd500ba5bec8f3408d80e20e1c10c8089800a016c02b801504461fb4363812b00560174044809b011a320c58396f719a1026e00a82230fda1b1c095802b00b6006c002807315c25bdc5cd408d80ae005404d809c8113015c00a82230fca46b43f3874d0e7204ac02d801b000a33e45de8089194900fe02b801504461f948d687e70e9a1ce4095805b0036001401f854119f202245de407180ae0054111808d0d460e1c03894df2f461674129946f043e0df445e80c5019213cc2b681671c6d02360468057002a01c4111408d80b61a2431292e280e31f948d687e70e9a0014ac6809f02ee4eb202ec01504461fb4363812b0056016c0028e1b1b522d7cb7b8d2a80af023402e8057070e189c00f84f309ea02ac1fe811f2bda2804038408d80ba0e1c2e48005011a4eb4b3786270172311434787e70fe21ce43a68761013e0afc106947f29d902e602e805b070e580c02b88132bd9023602d800509c501764ec805d011a276402e809f01ae2764002805d2b6619b405d409f800a0ad202ec0050036276404e809f171201cc069800500362b84171813501ce01745ba409f93b2016c002809d0d12027c00384e7209a0b1c7739393270225341fe8115023e16ac09c80b906e20e44aa791232672402a05cc0050256088c45b87e70fda1ce436391e7199e2c1c66a827719a1027e4ec8005013a15046528da5013e30dc09580ff1b51027e002805d1b51027602d800519f2320c06f80050036016c5cd91e70a821cdc3a080070fe2088c69588a51831016e04e809f0172030c1c080fb04461f9c39c801b00b6053207dc09f0172001400d80fb04461f9c39c8545275a2ef48f3811502fd03ee2c8809e818702e404f80050b22564205cc0b9013f00541ae809f294e1acc04e80fb03c20e0406140fb803600140b985072e7a28c41eb409f802a276404f8005013a060c62d81130ee6370a06bc0052b1902ee27380af82d64e0204fcc4d000a146c34787e52b1a46b494d80ae813b001404e96c9189a5b04b37868f0fca46b43a1809f015e4a6cac640af800a4d9a04fc005059e316a04ec01b0c4e02ac04e409b84461f9c39c87e5235a1d340958088811b00149d640418c4e16ac9f7827f008207e2041c083282a1524a548a3e81072efca548bc480c7088c3f38739253211fa01fc0050a823292019c2c500550026283800580120014013c4e702a9007e27384e90cc6189c23d81b8800b018c0198005003e05cc1c385ad004e03f498a8627007e01c6239827f0ac23b9c17882ac80c7088c3f686c70fce1ecc0958009000a16b4344862700c601c401594210b2a065c81d85410c56001cad2861a80e3007c0b98005102600cc4a64063803e05cc00288130066058411187e70f660024a1086570ca604ac2a09235009b045402a4033801241340aa401f803600142d6820d003e000c038812d0b2a16dc3db87ed04462344346401f800a086c1138033003e00fe2d695ed004d007e106801e8067083404d801f8256007a004c0050012189c05581110b5a00fa004c0330c0200240b9820d0136088c3f387b30b6e16543dc80050c4e013433384e909ce11b423995050106027a026c0330c0200240b9820d0136007e11187e70f664a042dd40098b5a00140198601070e00240138627015631340dc868d262a13cc3f695ed07de1b1c9f7827f279a18ac106832f2a35002600283d10c4e013418482fd0cce088c3f686c70fce1ecc3f281710066180434480ab0d6a15c4031851f0ac23b9c046801f195a2e0c336828f0f7248d4653820d022a0bc4004401f84461f9c39c801f015d02360198601122233cc5c9876f011a31ea031c0050066189c055804d06120c44332866704461f948d687e70e720e1c2d6800706a2254405d8cf31a022e4c63d95e9051e479c3158cfb022a186c0c884f7238a018a05dc033000a189c055804d06a225441e680070cce0c2411187f10ec21f948d687e70e9a1ce41c38601015e02ec64f8b832bd2156427087b9042a083c28a81d10c6218cc09783828177149c11d8bb6815f02ec5e2404d84461f948d68005006602bc1478627015606e4026851f06a2033c2938d86819f4ee46a4404d844602bc0678033003615c433687e70f661f940b88601000e013400f891119e62e4c046c7b9042a083c046851503c5033e0d48004815f088c3f380330c0200141c3801b178a1ee410680af0e72) (ReplayFast.packedGroup 6 0x4f411991e3048a57b2009c1e906e2242a006c013001a0194009800d0802059404881ea80cb007417540218a1e154c1504013801a134c006801308be4e7419b83ab28b60e5c09e964302d9007620084d28027004cb1c800d2a69004e0068013003a17d4b1c9670803b004c006801d080258e4a76401d801a134a009c00d09a60034210845f0802004c2fa93830bea4e7419b83ab28b60e5c001801d0c8a008419b8065243e20143b08067011e054c1d0408fa21e23148b340679d66231474b40658a9a026409e81cc803b17d49ce83370756516c1cb80d1003a0a2c8b58eb702a65a2a00ec6790bea00740ab916b1d6e0544907401da73a0082009d39d066e0eaca2d8397003a004a031c06707ee40dc0a38ed8803b4f84a2d80d1066e0eac9ce839705fe56343168821046e0a62009c0d1066e12e400d80d317d60a64031806505b2243a006c42109720fbc006845f08061004009801d273a02940ea808f028a006c8ff866b23da000c5de8beb17e218b482d806505b20b8c1348ae104361524af68a36811f0cdc4179467273a17d400d808f177d0a2e00d8b9c83ab20bc19b9467273a006c0478bc0814b00744178115273a1abc05281d51a4e3df470d41d5905e04549ce86af05160c9c8d694a90e860bfc19b882f28ce4e746e981d50b9a01ea145cd251efa385a052c0a50bea026417f882f022a224c90740a5905e045419b9467273a029469680c10b2e0c9c0eac13305fe1d0c828807b051e174c2089028814b20bc08a86af241e02946ee8115241e07464ab8736803b0cdc0ed81650036074404882ff03aa060cb25801d06e204cc18d9013201a1cdc27d977e83ab006c0b281d103b6007407896c103a9004e006840108be004c00d963900d600740b280911b56076c19286750136250c8f38541014f056c39b86cd0069004e0098165012201ca009c01b273a47fc41794670cd6004c053808f186d029e41794670bea4e7461d808f8a820a3c1b74013905e04549ce8c6d18e2306c5bb815723ce3022006c013105e47fc341946710ea023c04c8421000607dc145813318da072463283ff014e1524526811f00190a460fb8133051740a411f8e5c811f004c9ce801b105e47fc3419467022a1abc210804b051607142c283c9051e246404781cd1bb9023e04780c1173e307427081f70ab21e6a047c291011e4fdc6054291ab3202942ac920f179d0a3e2c280f300c200d2145d46710ea1abc45984d72d4a05b2144d2450575004e175822107fe101400186252b4626148dd801329bd0a1e2a4812e850335d4b844221a3920a041108ea3047e5e348994221a3920a0411082392f1a3a7a140c28123923a9c8a082432f1a44d2140d13d050244d412991408507092489e4281859202dc89e9141044608b4753427b836a159a13cc4a50ed909de02b800a823310a408c402b88aa00aa13ac453005509ce22b802a84df102c0154267881a00aa132c42b0055097e21a802a84bb12f40154253886600aa127c4310055092621b802a848710ec0154241889e00aa11fc43d005508f6223802a8477112c0154239887200aa11ac3f1005508be220802a845311240154227898a00aa112c42d0055088e226802a8443114401541f78a2600aa0f1c40f00550726301802a837b147c2b741638a3e46ca003c53b000d035623a8006817b058c003409588ee001a031c675012900e60638062806300e4018404988560122057d6c1106501de040807680c702f4286405b86120c3a024c0d50091005618281e301065b240b2819d0012016c315812b02ce005401584e7129a05ec43f88130241016e00481e301065b240b2819d27de04ac273894d02f621fc01581c9024257bc0ed40158106180c2608a350ca6236a004c0090a92006c0b3805b02c219dc0de84e700c5002600d8015037a139c02d80090cee018e057806280f307dc03c8f49050e3d5203cc0790515086600d808280b7016c2a480c880c7027c2a48062842f45a42809020840f0fd401541ff88c20f9c01541fd869600aa0fdc30105fe02320fcc1ff013d03fe07f854502d507de8538f3b051242ba05fc0bf010d07d633f829083e7059c108816a834f12fc015419b8a3e069a0bac1550a8a05d20bec1610a8a05f2002c00503350596002816481db001407641f1800a4f0a0f7c00508b905a6002816883d7001440641e3800a571a083c005020d076e002820683ab001447f41d1800a23f20e5c005108d06fe002968e837b001419941b9800a08f20dbc005065906ce0028614835b00149f141ab800a0a8a0d4c0050db9069e0028d9e834300144bf419d800a22b20c9c00513f506460028934830b00145064183800a376a0bfc005196d05f60028dc882f700145e84177800a32220bac0051a4105ce0028d3282d7001459c4167800a2f0a0b0c0051b1505560028cfe827300146d84135800a25e2097c005159904b60028ba0825700145c64121800a2dea08cc0050c1504460028c1e820300145b240ff800a2d5a07ec005163503ee0028b6881ef001470640e7800a318206fc0051a6d035e0028e24819300146da40c3800a337a05dc0051bbd02e60028e10815b001463b409f800a32aa04ec0051619026e0028cda811b00146064089800a241a041c00517f901ce0028c7280e3001453c4063800a299a02dc00515a1)))) (q (q (ReplayFast.packedGroup 6 0x29e33b86ab0a9a156401a40958016027402c80fb0cee05ac2a0804d23ce029c4a14077807a19dc02f826704de00e435586a90a9a15642ae82bd006a056c94589bb1286083c10a80dd015d00f686f815d0a9a15640af40398ffa201439c874d0ec24a648f3930320460e7c107803d022e0ae40d182e48017006c0b28009010606740b3854100ae002c4a684f307de00440ed894f032d0046002817b012a1c141c880110241002e0bd812b02ce15040f181db0016059c0b28207000a05ec1c8812106e2446c099977d0276402a017c0fb02ca084410c4005805e066c00d80d902d207ac02a8115000a00e40e5807703f10016004805501b6036434f8005016602dc14440058012015406d81150036039c06c8381264e056c00283dd128607e206dc057030e077401a80db000d039e02680d9003600540fd862703d6072c0fc831b00ef1cdc8d6928900ee151494d816081b702e44f8403b80ae00ea06cc07f071500ee13b91bd0075034e02b87b4818b015c02684f307de10040788164817303149144077817201dc07340cd8c4e0e1c3a6846b2606077c0ec8271039e534a057c117045502a60f1804b04e9029602691e6812b00a4382813a8123024411f825f1d4102461418ea6811f348c90f8c1680ff06ac0d0400382ca000c04481a91e620672039c18300e6028403cc39100230dc47d6400b80ae059c03f800700f20c1402b85a30d0a19a417e8705033a0054041807b02ca01fc0058007002215340ad894d02f60de405881c90cee09c47c491fc80ff067402b80950e06352203dc0570e0a1a142d186250d7e51f404a8f4680f31d544028057010601e4005854d2a061aaa03cc0570e0a24b203bd1a12a5e09c40764075810a001a035c62109621db201bc07f206900be01791cf273a006c01b854d00d60d8c004807526c64914057815b00ee020c090927b025501de01c89430e6e030ca88808c80d700dc9ce8711001100e60fd831a806f4e7401c803705e60be400480af12e606ec9d58398809f15642a081608073013ca144037806e095c1dd881100720be49ce86b30b1e06ec057800880730bcc359899d007217b425987c6806f00dc17982f90d6601ac4ec862526820ee4bcc859280d74e9c0688625140d00de9ce81db05ea0b6400d807502ca01ac03b83ef019a00dc041830502f601e431688010d4e156406d403785ea0b6400d939d00ea00dc03c873d2ad2479c04e40798f6e1b1c9d19633037d01ae0b281db00ea07c4035809101e2039409c403781f600dc06b407782ca39943d987cf00ee526c07d9633020101de0419633060901d69ce8009275604540f0838103325b04b9893b1259e08ca036c3050162059a033c5410191019676d84451cd9013e0f0802fa73a0022008c00b000e043cbc34001800606bc008800300ca166c34083ff080a100403191070a7a07a4a068f59048a00bc33481050216000434f947b09b60954a3140018a7a1a047ac8003059a0914017810b021e166c08291071f32136c12d8257009e107caf1838f000207a410989d11e5e288a027c1e9009e01d450f8a131422286c7ef8a14802314f4001801100cb13c405440118b361a0433480650b361a041ff800300ce1a7c350947b29020044087836080cf441c34083ff0802417420f8f590d465b4ca2582b680cb1a041ff8405000658bc4c24063801a004c34091ff003a018c032911280c7018c0328067001a000c8d8801300c60194033800d0d0247fc00185ef040601b203ac9cb047e01e2036c98507fa134a033c00d00261a0400188bd2f1a58ba031c065001a018c22c961500c6004c00684f500ca1a041fe80030b4627b47c1406380c6004a032c0130806018e006868123fe134a027ce29047e1cc2009c00d0026018c201840500a6013cbc481652f1a006c0e48183060a019411b824b00e601b417f973100f604bc4c5874480cb000c06c8bca80c7018c200800d0b360ffc00180650d0a0932032c063001a14f4b55840107fe004c001806701ea03bc03a802f00ca01b203ac21f072501b61b8822080cf018c200800d0a7a5aac1ff80130006135c25384ab0bda091401782812392019c032837100d9019e00996ab12320196b3e800880c701940b280630392002422c83fd0026134422f800d0006261419182450bda019c0f083810d6602bc8e782cb00ed019e1b8841880cb059403180650391018e031800d0272116400d9615060a13d408a806502020a1c0b28003129a060c191956903a201ca032c00d08b2585422f8013000600244a696c1048a086c191837104d5018e00680032f125df488985a52ac201cc0c1813f23920a42009c4d303d61164201800d2c2a05f400984d927d65dac22c83fd0806117c006819b00c613d4a7983ab000635249f8813d001600d40ad8103125a000c6a484f5048a09a4136820d06e2006c1cd81290a1e062c0b883ed0a8a1c540b3950b013d018e006801308be100c1fe819b27d65dac1d580031a924fc405c813d01ce00d40ad818b0c8a01d40894013801a129c25585ed0496129c063801d02ca4724032925b0026072403982910305004e1fe80c700ca496c02991c9001a129c25585ed016e172c0018245130a4d340f3801300c6242c1cd8257031619149f482af02321eac39a4065a392003425384ab0bda031c00184d30806) (ReplayFast.packedGroup 6 0x746e586510fa21dec054827504e6382c03486811eb2024412b911680935a741f2404183ee04246e5403f805e43ac0da81bc807b0d9c001403b9d5a0462000c001000500e601c8241045e3afa01cced1045245e2017d39d000500865e78bfb00422de2015ce211a5a0e3404c4027a032451c27f91428027004c0138eab047a4552013c225049e3ac2009d14f1d52090c8a54011830e07a2005c2b11d25002600186ed09a50016089808725f22a7a001c0052d92000a002c01b000a00240aa8009000a1524038854100ae05cc00192110162030406f8677032218942ce86bf001601ec0ed862d0096236a005c0050182044442680788013002400194df0016015c001801107fe004cac0802d132d004600580550016015c0088013810201d2008c11f2916000a005c0670a8205ac2a0809f0a82002c01c8160801705ec2ac90df05c60c12001c165004e00ac001800b003615040f9816b013e03640b3400b8012000c00986270156007c279894d07fa16ac9f7827f00d5000e004800b00ae004c01793150056009c0b284f300360fbc1fe8003130a00440df819701b20402008c05709ea04540158027000a059409881db0e0a00440f7839106e2479c0ab9126805f00ac0098165013a006c057812a8017015c009800900fe4c5401795ed000a015c009800b02ca1c141c88371223a086c1229127216a09ac2d9845b223500be015800500120e1c02b801300fe05940ed894d0262204c039402b8012019c009801b0106030c0b280bb030a015c026894d09e6479c1f7873d0e6e1edc3a190ed015a1c140ed948f01ad004e0158165039204e40b2802b0392004c2a280f68057004c0cd801b00ae00ac27983ef002603fc0db81eb004e0594aec81688057004c002814300110056313803a8027006c009803d002a00ac0b280c9005e035c10381c91e6100f60138165007e01b418281c92cb100ae0098027002a00ac0b0816b007304e4171803c805705940158183037e150494580d302b61ffc053402b82ca081c013800b039202c4b2c805903ee150413a80490ef100560138165013a027c0d6809b040e02c4aec4013804e002c0b280150012004c015817f013e06b404d81f7040e02c4415827503b61ddc3c0877f235a08043eb8179011900ae1c38015004e05940158161026a04e40fb8677007a072402881db00820fbc11a803911b618aca69801f04e205bc27b403984ba191c01c86a8808305940e4800b019a1de43fe82750c8e1aa2015c015004e0a142a0802b0306064c01e804100931ce405240418cee1d6c3fe839f0d521aac06e81c7057a156c0ca402b82ca081c013838700160724058805103b603343ad8779073e09d40a9802a80270e1c00581650176032400980d703ee081c0e480b104ea1de43bf87b30fae523c32581db0c561a1412585e8804f0024002802702ee010400d812d0602037c0c8801f129a13d49f781150c560c6c39b91ad102654bc0884041800a009c020817702ca055406f80c10016081c0fb801b025a01240b980b1105609d40ed80cd0ef101260b2800501cd01060028174804f00140aa8165003604b40208207004d0106002800902ee03040b280fd0322006c096821125321cdc3a190ed02220c040aa805b02e6150476a805703b64c540674037838206f2013c00502ee03f410880ec80170014005800902860122009c005072206cc1b8829e801700dc27a8009002602ec0c28027001610240b2811523ce1cf439b87b70e8643b405680c901ca035ca4781db13fa558201bc01300ce015a009c013004e002c01b805f0082013c434405f83de1aac027c7fd0e725d42020c013004e0024024800b2bde033431586ac806f002400f8048802701240048013093e15340138387000a002c02f81650082156413b8035010a02f403b815502e6081c0e48f31041a0354178810d258209f401b40418a9a15c400280c102c2150401a815b030626ec0ae80dd038e0b7c11840138026013c02b4013804e0124005800902ca13d4279811507de479c39e873700fe1edc8d6894d002616d4313827f1f09004e005802709ea04548f387390eb61cfc36484f307fa15342048005002650cc2c68069038a0e7c0ac84fd0181009e0048049070e030c0bf80950112009c2a6855904ee00d402b8055031a0104496402782ca030c04a808903b6027c01384f307de0a5c04d4095801200140248387072200141b88107053d02260048409011246d4ab040498012002c2048165012a084402480c302fe02bc0f181db018a1a1407880db01ca03d417e95d081eb084418c873d0f6e06b4a3040f18cc6558206dc049013d031604681072dfd02be04f80890422150402b80c5009a25340ed831f0e0a1cdc04681070e865c12024c00b012a059410892990e7a1edc057804901b609440ed80c90176061439b87430012150402b894d0e0a43b405640db81ca0322024c0af012a06e400280df0016059410892990e7a1b1c39380d705c607241ea82950ca2012479840af8016059404a821125321ce43ad8737235a02bc04a80db00160594108800501da081c0aa40ed800a3cc4073c1c902e5036e005816504224a6439b92890e8646b41808005001205c406c819102aa15042a28057129a046c06281110e0a076a06cd2990e721d6c39b91ad015f4a2cafc815b0306)) (q (ReplayFast.packedGroup 6 0xf40ff822d016a02dc84b8807005a028a00cc0152c96006400d803d0052002401d8039029603e41194039802a592c00c807b007a08cc16a83db09e6034c02b803901b601640e4805a807701ec269402980f600a200cc07b001a02f400c81fc80131a7c4ec947b2e7e002201bd0e122c245a485e910f22aa174cbca86490075003e003800d001e00c405780550122030401b81b104f6003400a90f5007e028a01bc0c10136119a00fc01f2cd500c60038050801f0ff4006842700a20242003c3fd001a001c213842126560294048400787fa503c278811508060034007845f005600fc0758015003601840038031023e00dc05280af014500de00681c50a9a06d42ee8037037a021404984b723ba1984105827100820a641028b77019e56645fb404185325cea003c035000e06d425796cf13e201ac0428093124a198419040098176002201fc25b001100f603c80088067098c004402b84c20022007c00b07fa2764007943301e602740308034801f002c1fe800f04f2119a007c00b07fa2764a1980f300c60274015806100ee01bc02e400b80a6006c01991df001a00f40fe8047001e002a01ec00d006a02740fe4033830e54da018c069007e0292005c06305ba0194121800a805b01d4983401f8aa23a6a006c07500fe01ec034800d005a007c27a402d803601d403f807b00d2027c00686a10d3e063c091811f005a031450094da805b01d403f807b00d2048c006853d0036027c00a802d006257b4bbd4031806201d400a8fd903fd00c603a802b80fe01ec060400d801200f403a807f00f601a400681250055003603a807f00f601a4350800c805701ec04896cf0022071408a853f010e053408980bf0e6e4fdc29091ad011d004602a80110069009e29f967a803301ec034804323be02b2006c4f909ea58fc0c480c2801745fc8c5852920d1002601380670cbe0054041800b0082006400484f509e600341d5925b08be3b32013c00b008202ac01392450016010494384d6804f002c02080091ca644748918239224d007603d858e8017005400c801d0106002c0138031005601b42fa805e8057006400a801b003a020c033800b0cbe009c018808701021a840158c5b1b86380417f8649030100ae2fa8e0f0056317a018c3c71c1100ae00d8087003257240988dc715720fec0894027802a12e4013801900de57f2013c0152f0a020c3098019224641fc0a4900a801702043508083002a0064004802b004e002c3098033224e190c894402781424cbc066907e801700240188083002a00ac04c80810d3e012c013800b06820732025c0190c863822015c02b1c0d00de9438036806702e49c74031801200c4b4e80330476094c89a4033801200c4b4e913304be4502018c015001200c489682652266109494391228063005400480e104a644ac21292872235006604180c101060244004801903fa1094075822d03fd0066004808301020244b678015026e02bc34f86a1003243d401888c3014500c612a82592a2500a626981fc8033020c048800901920054054801b003a02bc09b96cf00ce01a420980eb009e006432f81710052025c27a40298052440200cc019299e109c0514029a16a449c89480311eb5007600a806f01021a7c033865d0b82020c00489d90092007403e40258052009411182531d5500a6757915304864582012ceb10492455200bc017005a209402540178066036407180b30052035c00b95a302c63e8a00bc01700360b4a00bc03301c603bc06b8017004a00a44d180b701b20254059802d083e13d47a791a901ba037c020808d0d3e0bea06fc335034e089c54b40dd823a1cc412985a081af4bdc05b803301de00b420f81fe815702ac269403381ae00b4019882525ed035e05b802d083e035a06dc54f0ab2000206cc0f301d602dc016841f03fa035e03a962e81ab01cc65a8fb91b8d034e0a584f30966199c77e402f8966230a015c02f0055033e017828a811f00bc04740a3805e028a066c02f261d032601796e88007108c00140c5805e101a011c02f0045030e001802f069d03060179642817b00bc0eb40bb89b6000a058c357000502be0178246815b00bc0d240ab9302000a054c02f23a501860178060814b4604001409f805e20f204ec02f2409026e017975c812b5da40014093a3fe000a048c02f2da50236a71800281134b9c0014085a402000a041d1ed0005020634e800280ff1a54001407b8d5e000a03cc693000501de341800280eb1a040014073805e0302038c02f19ed01be017839080db00bc68d406b805e0792034c02f03d1019e34d800280bf00bc68f405b93f2377202ccdd30aa2370a028c82f000500460178010809f00bc99b404b80ae11bc02a4041800658e401793ba802b58e4001400983da000a000c01b1c1e021c0008e05039200241f780151e62044a00ac02f2b1e00241f780011c0a383c0e48d23010e175caec8b59070e083400a81230126067c0e292c305b2043200ac113005e002400080871c0a383c0e492f72efa26441f78d230bae57645ac8da100821ecca478541002a382a020c0031b9627743a290ed00de318a004ce0f0002381402084d30bae36841039176800300041f791368003383c00080410012175c8bb4001805e383c6918001009e0b8cb648b588003012c0008e0a809f000c0208e0f0bae) (q (ReplayFast.packedGroup 5 0x1bc0118057007213ca003c0010ae2000c2ee805528ce0024044802f00de01cc04c816d03a600fc84890890ba641c2001c00100de57f4004807f0006197c03184f2800b00042b8800900fe197c03a84f50092519c00281fd007e5d6c05a80b7212e19040514005801201fc32f84f3000215c4037886b00c6000e1469168800301bc0038003000204dc00f80f3000a13e41168208800b0034024800b0025000e003806f000a000400e80510006004c43a80631d6a45a41219158800b0254000c00100e6372c621966d000e006c04380091b8e003c002829d0d5218ac05883d11b8655f459f400f9b8e372c621807301320a74a544007800200244ec80890132001c00780951b86372c6c1854100ae04c46ab400f8012003c00b400780de002403f865f09ea13cca33800700c6117c045400180de002400080210046519c00c4023801201fc32f84f308b2018c0114021800201bc004807f0cbe01d427984f50092018c0104023842e4562010d15928ce085a00bc08d09e5004e43a801280070024bc68edf000500060008017003f0034004858b005e01440ff80310015005e000806f001a04dc00b800f0092073401290970459005e00684f300ae02442ee88c30399000604a8141012a01bc18a8001002e007c0138559014e459c84787fd0e72053c0a6401f812a00240ad8029022a006604684f4802f025401a805502b6045401440018bba044cb65854d062a01bc00086770d561ff439c804d02990006004800118c627640448e05043a00bc705964b005600cc01f8597026607d401b84fb2035002603d801500360064004808702265b2c00f8055022a0534011873702b646b43a180350a9a023c00b80a72096318a00bcc431eee372a004c01500de00640048017001e592c00d807b005a015408a816d007200cc03981d32122407406a8020807305b4287802b006600fc22d8036805b01bc2ee95fc803f01bc03d85dd004e150400f8d9d1b0601c486f916d0c92458a011c07b017d00660048017001e0054b2591c900c60b5200bc07b09e613e402b80170246290200bc01b003213cc03d84f9002e015c2ee81150cce0054b25803d00de008c063964d001a070c0ad8029abfa02fa011c01500364d5c004801908d200fc27984e900f61a8427c802300560f04138811500de015c2ee809b2bfa021c1028112803313e435084f309d2006c03d802326ae005c1d5945b0182129c06580e90835005e03d84f300ae177433180152c96002401e846503fe00fca2d85ef01a2028a004c07b0012134c01440098032049c01f8049001210bc02283db2eb6005c4cb4029803200fc00a964b00f6) (ReplayFast.packedGroup 1 0x15000215c400180912d9e15c429f80108007001c00280010ae2000c2ee805528ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34349 : (runProg 6 (evenMask 217) (s34349,get4 s34349 0) p34349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h64 h76 h84 h93 h102 h106 h107 h108 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34349 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,Z7227,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4724 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),(R (R Z5420 u93 93) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2677,(R Z5840 u120 120),Z2677,Z2677⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4259 u93 93),(R Z7446 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1062 117),Z4994,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1931,(R Z5514 u93 93),Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R Z6797 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4411 u93 93) u120 120),(R (R Z7688 u28 28) u31 31),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5224 u93 93) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R (R Z5607 u102 102) u127 127),Z2198,Z2198⟩,⟨Z3471,Z6902,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4550 u102 102) u127 127),(R Z7823 u108 108),(R u46 Z667 46)⟩,⟨(R u126 Z1542 126),(R Z5328 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,(R (R Z5717 u102 102) u107 107),Z2472,Z2472⟩,⟨Z3660,(R Z7049 u108 108),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4088 u107 107),(R (R Z7263 u31 31) u116 116),(R u65 Z27 65)⟩,⟨Z895,Z4931,Z895,Z895⟩,⟨Z1814,(R Z5443 u102 102),Z1814,Z1814⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z5867 u120 120) u127 127),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4294,(R Z7491 u28 28),(R u7 Z304 7)⟩,⟨Z1112,(R Z5023 u107 107),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R (R Z5534 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R Z6843 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u106 Z476 106),Z4442,(R (R Z7736 u28 28) u31 31),(R u106 Z476 106)⟩,⟨Z1317,Z5251,Z1317,Z1317⟩,⟨(R u46 Z2299 46),Z5636,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3527,Z6926,Z3527,Z3527⟩⟩,⟨⟨Z705,(R Z4616 u107 107),Z705,Z705⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5350,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,(R Z7073 u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u127 127),(R Z7297 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z4952 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1830,(R Z5473 u107 107),Z1830,Z1830⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6739 u31 31),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4336 u107 107),(R (R Z7562 u108 108) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5044 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,(R Z5564 u93 93),Z2042,Z2042⟩,⟨Z3326,(R Z6861 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z547 12),(R Z4478 u107 107),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u12 Z547 12)⟩,⟨(R Z1365 u28 28),(R Z5279 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5658 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3570,(R Z6961 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R Z4645 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,(R (R Z5370 u102 102) u120 120),Z1653,Z1653⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5795 u107 107) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3800,(R Z7134 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4223,(R Z7359 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4973 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5492,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6762 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4368 u127 127),(R (R Z7601 u31 31) u108 108),(R u7 Z344 7)⟩,⟨Z1196,Z5202,Z1196,Z1196⟩,⟨(R u57 Z2095 57),(R Z5587 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z6886,Z3382,Z3382⟩⟩,⟨⟨Z626,(R (R Z4519 u102 102) u107 107),(R (R Z7787 u31 31) u108 108),Z626⟩,⟨(R u84 Z1422 84),Z5305,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2429,(R Z5686 u127 127),Z2429,Z2429⟩,⟨Z3619,(R (R Z6997 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z800,(R Z4681 u120 120),Z800,Z800⟩,⟨(R u65 Z1695 65),Z5397,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z5817,Z2656,Z2656⟩,⟨Z3841,(R Z7192 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4055,(R Z7246 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4730 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5426 u93 93),Z1765,Z1765⟩,⟨(R Z2689 u20 20),Z5845,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z267,Z4266,(R Z7454 u31 31),Z267⟩,⟨Z1079,(R Z4999 u120 120),Z1079,Z1079⟩,⟨(R u46 Z1939 46),(R Z5519 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3071,(R Z6809 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4419 u93 93) u127 127),(R (R Z7695 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1265 121),(R Z5230 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2213,(R Z5620 u107 107),Z2213,Z2213⟩,⟨Z3495,(R Z6907 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z680,(R Z4592 u107 107),(R Z7829 u108 108),Z680⟩,⟨(R Z1547 u93 93),(R Z5334 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2500,(R (R (R Z5722 u102 102) u107 107) u120 120),Z2500,Z2500⟩,⟨Z3670,Z7056,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4095,(R Z7274 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z4937,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z6715,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R Z7508 u108 108),(R u7 Z315 7)⟩,⟨Z1121,Z5029,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R (R (R Z5539 u93 93) u102 102) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6848 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),Z4448,(R (R Z7740 u28 28) u31 31),(R Z487 u76 76)⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨Z2310,Z5641,Z2310,Z2310⟩,⟨Z3534,Z6931,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),Z4621,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1635,Z5355,Z1635,Z1635⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5742 u102 102) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3754,(R Z7078 u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4193,(R Z7303 u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),Z4959,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1834,(R (R Z5478 u107 107) u120 120),Z1834,Z1834⟩,⟨Z2897,Z6745,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z332 71),Z4344,(R Z7578 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5049,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R (R Z5569 u93 93) u120 120),Z2053,Z2053⟩,⟨Z3337,(R Z6867 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z553 12),Z4492,(R (R Z7768 u28 28) u116 116),(R u12 Z553 12)⟩,⟨Z1373,Z5285,Z1373,Z1373⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5672 u107 107),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3579,Z6975,Z3579,Z3579⟩⟩,⟨⟨(R u12 Z769 12),Z4654,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1657,(R Z5383 u107 107),Z1657,Z1657⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5800 u107 107),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3824,(R Z7142 u31 31),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,Z4228,(R Z7381 u116 116),Z141⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4978 u93 93) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5497,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6772,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4379 u93 93) u102 102),(R (R Z7628 u108 108) u116 116),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z5207 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5592,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3388,Z6890,Z3388,Z3388⟩⟩,⟨⟨Z647,(R Z4527 u102 102),(R (R (R Z7792 u31 31) u108 108) u116 116),Z647⟩,⟨(R u84 Z1431 84),(R Z5312 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2450 u107 107) u127 127),Z5691,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3639,(R Z7003 u31 31),Z3639,Z3639⟩⟩,⟨⟨(R Z807 u76 76),Z4687,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5402 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z5822 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3860,Z7199,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R Z7252 u28 28),(R u65 Z19 65)⟩,⟨Z882,Z4922,Z882,Z882⟩,⟨Z1787,(R Z5432 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2755 117),(R Z5852 u127 127),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z287,(R Z4278 u107 107),(R (R Z7459 u31 31) u116 116),Z287⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5005 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5524 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6818,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4425 u102 102),(R (R Z7703 u31 31) u116 116),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5235,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z5625,Z2250,Z2250⟩,⟨Z3505,Z6917,Z3505,Z3505⟩⟩,⟨⟨Z690,(R Z4598 u107 107),(R Z7843 u108 108),Z690⟩,⟨(R (R Z1601 u93 93) u127 127),Z5340,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2504 u110 110),(R Z5726 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3691,Z7061,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4103,(R Z7285 u116 116),(R u1 Z36 1)⟩,⟨Z907,(R Z4941 u102 102),Z907,Z907⟩,⟨Z1822,(R Z5453 u127 127),Z1822,Z1822⟩,⟨Z2833,Z6720,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R Z4312 u127 127),(R Z7518 u108 108),(R u71 Z319 71)⟩,⟨Z1126,Z5034,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R Z5553 u93 93) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),(R (R Z6852 u31 31) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z500 12),Z4462,(R Z7749 u28 28),(R u12 Z500 12)⟩,⟨(R Z1338 u122 122),(R Z5261 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2336,(R Z5646 u127 127),Z2336,Z2336⟩,⟨Z3548,Z6939,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),Z4628,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,(R Z5360 u120 120),Z1640,Z1640⟩,⟨Z2570,(R (R Z5750 u102 102) u120 120),Z2570,Z2570⟩,⟨Z3775,Z7107,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4200 u93 93),(R Z7323 u31 31),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),Z4964,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1838,Z5482,Z1838,Z1838⟩,⟨(R (R Z2904 u54 54) u64 64),Z6751,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4352,(R Z7591 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5056 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z5574 u93 93) u120 120),Z2074,Z2074⟩,⟨Z3352,Z6875,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z561 12),(R Z4502 u120 120),(R (R Z7774 u31 31) u116 116),(R u12 Z561 12)⟩,⟨Z1386,(R Z5291 u127 127),Z1386,Z1386⟩,⟨Z2404,(R (R Z5677 u107 107) u120 120),Z2404,Z2404⟩,⟨Z3594,(R Z6983 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u12 Z775 12),(R Z4664 u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u1 Z1666 1),(R Z5388 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2620,(R Z5805 u107 107),Z2620,Z2620⟩,⟨Z3828,(R Z7161 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4246,(R Z7414 u31 31),(R u84 Z186 84)⟩,⟨Z1023,Z4984,Z1023,Z1023⟩,⟨(R Z1897 u53 53),(R Z5502 u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z3021 57),(R Z6783 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4393 u93 93),(R Z7639 u108 108),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R Z5211 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u106 Z2171 106),(R Z5597 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3439,Z6894,Z3439,Z3439⟩⟩,⟨⟨Z652,(R Z4535 u102 102),Z7798,Z652⟩,⟨(R Z1443 u76 76),Z5319,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2454,Z5696,Z2454,Z2454⟩,⟨Z3645,(R Z7023 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),(R Z4698 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R Z5407 u127 127),Z1715,Z1715⟩,⟨(R Z2664 u116 116),(R Z5827 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3864,Z7204,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R Z7256 u28 28),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z4926 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1792,Z5437,Z1792,Z1792⟩,⟨(R u117 Z2764 117),(R Z5860 u120 120),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z296 u102 102),Z4286,(R Z7483 u108 108),(R Z296 u102 102)⟩,⟨Z1105,(R Z5010 u102 102),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5529 u93 93) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6835 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4434 u107 107),(R (R Z7728 u108 108) u116 116),(R u12 Z452 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5240,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2260 12),Z5630,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3521,Z6921,Z3521,Z3521⟩⟩,⟨⟨(R Z701 u110 110),(R Z4604 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5345,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R (R Z5731 u102 102) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,Z7068,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,(R Z7292 u116 116),(R u1 Z41 1)⟩,⟨Z932,Z4947,Z932,Z932⟩,⟨Z1826,(R Z5459 u102 102),Z1826,Z1826⟩,⟨(R Z2848 u53 53),Z6731,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R Z7528 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R Z5039 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5559 u93 93),Z2030,Z2030⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4467 u127 127),(R (R Z7757 u28 28) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨Z1355,(R Z5266 u102 102),Z1355,Z1355⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5654 u102 102) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3564,(R Z6950 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R Z4640 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,(R Z5365 u102 102),Z1646,Z1646⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5790 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3783,(R Z7130 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4208,Z7338,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4968 u93 93) u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1845,(R Z5487 u127 127),Z1845,Z1845⟩,⟨(R u57 Z2947 57),(R Z6755 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4363,(R (R Z7595 u28 28) u116 116),(R u7 Z340 7)⟩,⟨Z1182,Z5196,Z1182,Z1182⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5579 u93 93),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3373,(R Z6880 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4508,(R (R Z7780 u31 31) u116 116),(R (R u12 Z572 12) u28 28)⟩,⟨Z1391,(R Z5297 u127 127),Z1391,Z1391⟩,⟨Z2413,Z5681,Z2413,Z2413⟩,⟨Z3614,(R Z6990 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z788,(R Z4670 u127 127),Z788,Z788⟩,⟨(R u1 Z1675 1),Z5392,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2635,(R (R Z5810 u107 107) u127 127),Z2635,Z2635⟩,⟨Z3832,(R Z7178 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4251 u127 127),(R Z7440 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),Z4989,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1919 u102 102),(R Z5509 u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3031 57),(R Z6791 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R Z4399 u93 93),(R (R Z7648 u28 28) u108 108),Z387⟩,⟨(R u84 Z1225 84),(R Z5219 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5602 u102 102),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3449,Z6898,Z3449,Z3449⟩⟩,⟨⟨Z657,(R Z4545 u102 102),Z7809,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5324 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2461,(R Z5701 u127 127),Z2461,Z2461⟩,⟨Z3653,Z7041,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),(R Z4708 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5415 u120 120),Z1735,Z1735⟩,⟨Z2669,(R Z5835 u120 120),Z2669,Z2669⟩,⟨Z3880,(R Z7218 u31 31),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R Z7236 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R Z4726 u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1753 106),(R Z5423 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2678,Z5841,Z2678,Z2678⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u93 93),(R Z7448 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1070 u93 93),Z4995,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u46 Z1933 46),(R Z5515 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z3048 121),(R Z6802 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4412 u93 93) u120 120),(R Z7690 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z5227 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R Z5617 u107 107),Z2207,Z2207⟩,⟨Z3472,Z6903,Z3472,Z3472⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4551 u102 102) u127 127),(R Z7825 u116 116),(R u46 Z670 46)⟩,⟨(R u126 Z1544 126),(R (R Z5329 u93 93) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2488,(R (R Z5718 u102 102) u107 107),Z2488,Z2488⟩,⟨Z3661,Z7050,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4091,(R Z7264 u31 31),(R u65 Z28 65)⟩,⟨Z897,(R Z4934 u120 120),Z897,Z897⟩,⟨(R Z1815 u107 107),(R Z5445 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5868 u127 127),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4295,(R Z7492 u31 31),(R u7 Z309 7)⟩,⟨Z1115,(R Z5024 u107 107),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u106 Z484 106),Z4443,(R (R (R Z7737 u28 28) u31 31) u108 108),(R u106 Z484 106)⟩,⟨Z1320,Z5252,Z1320,Z1320⟩,⟨(R u46 Z2302 46),(R Z5637 u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3528,Z6927,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4618 u107 107) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5351 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5738 u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3742,Z7075,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4189,(R Z7298 u31 31),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),Z4954,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,(R Z5474 u107 107),Z1831,Z1831⟩,⟨Z2884,Z6741,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z329 71),Z4340,(R Z7568 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5045,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,(R (R Z5565 u93 93) u127 127),Z2044,Z2044⟩,⟨Z3327,Z6864,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z548 12),(R Z4480 u107 107),(R (R Z7765 u28 28) u108 108),(R u12 Z548 12)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5280 u107 107),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5660 u102 102) u120 120),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3572,(R Z6962 u31 31),Z3572,Z3572⟩⟩,⟨⟨Z754,(R Z4646 u127 127),Z754,Z754⟩,⟨Z1654,(R Z5371 u102 102),Z1654,Z1654⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5796 u107 107),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3818,(R (R Z7135 u28 28) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4224,(R (R Z7360 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4974 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1866 u108 108),(R Z5493 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2961 121),Z6763,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4371 u93 93),(R (R Z7603 u31 31) u116 116),(R u71 Z361 71)⟩,⟨Z1197,Z5203,Z1197,Z1197⟩,⟨(R u57 Z2097 57),(R Z5589 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨Z629,(R (R Z4520 u102 102) u107 107),(R Z7788 u31 31),Z629⟩,⟨(R u84 Z1425 84),(R Z5306 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2431,Z5687,Z2431,Z2431⟩,⟨Z3620,(R Z6998 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z804,(R Z4682 u120 120),Z804,Z804⟩,⟨(R u65 Z1698 65),Z5398,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z5818,Z2657,Z2657⟩,⟨Z3854,(R Z7193 u31 31),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4056,(R (R Z7248 u28 28) u31 31),(R u1 Z14 1)⟩,⟨Z859,(R Z4731 u127 127),Z859,Z859⟩,⟨Z1767,(R (R Z5428 u93 93) u120 120),Z1767,Z1767⟩,⟨(R Z2691 u20 20),(R Z5846 u127 127),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z268,Z4267,(R Z7456 u31 31),Z268⟩,⟨Z1082,Z5000,Z1082,Z1082⟩,⟨(R u46 Z1942 46),(R (R Z5520 u93 93) u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6811,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4420 u93 93) u127 127),(R Z7698 u31 31),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R (R Z5232 u93 93) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,(R (R Z5622 u107 107) u120 120),Z2214,Z2214⟩,⟨Z3498,(R Z6908 u31 31),Z3498,Z3498⟩⟩,⟨⟨Z681,(R Z4594 u107 107),(R Z7830 u116 116),Z681⟩,⟨Z1584,(R (R Z5337 u93 93) u120 120),Z1584,Z1584⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5723 u102 102) u107 107),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3672,Z7057,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4096,(R Z7276 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z4938 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1819,Z5449,Z1819,Z1819⟩,⟨Z2825,Z6716,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z316 7),Z4307,(R Z7510 u116 116),(R u7 Z316 7)⟩,⟨Z1123,Z5030,Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R (R Z5540 u93 93) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),(R Z6849 u31 31),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4450,(R Z7741 u28 28),Z493⟩,⟨Z1331,(R Z5257 u127 127),Z1331,Z1331⟩,⟨(R Z2321 u61 61),(R Z5642 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3545,Z6934,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),Z4623,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z5356,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5744 u102 102) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3756,Z7083,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4195,Z7308,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),Z4960,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1835,(R Z5479 u107 107),Z1835,Z1835⟩,⟨(R (R Z2899 u54 54) u64 64),Z6748,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4346,(R (R Z7588 u28 28) u31 31),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5050 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R Z5570 u93 93),Z2055,Z2055⟩,⟨Z3339,Z6868,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z555 12),Z4494,(R Z7769 u31 31),(R u12 Z555 12)⟩,⟨Z1375,Z5286,Z1375,Z1375⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5673 u107 107),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z770 12),Z4656,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1658,(R Z5384 u107 107),Z1658,Z1658⟩,⟨Z2613,(R (R Z5801 u107 107) u127 127),Z2613,Z2613⟩,⟨Z3825,(R (R Z7143 u31 31) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4232,(R (R Z7393 u108 108) u116 116),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4980 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1871,(R Z5498 u127 127),Z1871,Z1871⟩,⟨Z3018,(R Z6775 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4386 u93 93) u107 107),(R Z7629 u108 108),(R u71 Z365 71)⟩,⟨(R Z1205 u20 20),(R Z5208 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5593,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3390,(R Z6891 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z649 u93 93),(R Z4528 u102 102),(R (R Z7793 u31 31) u108 108),(R Z649 u93 93)⟩,⟨Z1433,Z5314,Z1433,Z1433⟩,⟨(R Z2451 u127 127),(R Z5692 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3641,(R (R Z7005 u31 31) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z809 u76 76),Z4688,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),Z5403,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),Z5823,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3861,(R Z7200 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4064,(R (R Z7253 u28 28) u108 108),(R u65 Z20 65)⟩,⟨Z883,(R Z4923 u93 93),Z883,Z883⟩,⟨Z1788,(R Z5434 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2757 117),(R Z5854 u120 120),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z290,(R Z4280 u107 107),(R Z7472 u116 116),Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5006 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5525 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3104,(R Z6820 u31 31),Z3104,Z3104⟩⟩,⟨⟨Z436,(R Z4426 u102 102),(R Z7719 u108 108),Z436⟩,⟨(R Z1282 u93 93),(R Z5236 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u12 Z2251 12),Z5626,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3506,Z6918,Z3506,Z3506⟩⟩,⟨⟨Z692,(R Z4599 u107 107),(R (R Z7844 u108 108) u116 116),Z692⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5341 u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5727 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3694,Z7063,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R Z7287 u108 108),(R u1 Z38 1)⟩,⟨Z909,Z4944,Z909,Z909⟩,⟨Z1823,(R Z5456 u102 102),Z1823,Z1823⟩,⟨Z2834,(R Z6722 u31 31),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R Z4314 u93 93),(R Z7520 u116 116),(R u71 Z320 71)⟩,⟨Z1127,(R Z5035 u127 127),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R (R Z5554 u93 93) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),(R Z6853 u31 31),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z503 12),Z4463,(R (R Z7750 u28 28) u108 108),(R u12 Z503 12)⟩,⟨(R Z1339 u122 122),(R Z5262 u102 102),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2339,(R Z5650 u120 120),Z2339,Z2339⟩,⟨Z3550,Z6940,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),Z4631,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1641,Z5361,Z1641,Z1641⟩,⟨Z2576,(R (R (R Z5751 u102 102) u120 120) u127 127),Z2576,Z2576⟩,⟨Z3776,(R Z7109 u31 31),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4203,Z7332,(R u65 Z70 65)⟩,⟨(R u84 Z998 84),(R Z4965 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1839,Z5483,Z1839,Z1839⟩,⟨(R u57 Z2939 57),Z6752,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4358 u120 120),(R Z7592 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5193,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5575 u93 93),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3353,(R Z6876 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z564 12),(R Z4503 u120 120),(R Z7777 u31 31),(R u12 Z564 12)⟩,⟨Z1388,Z5293,Z1388,Z1388⟩,⟨Z2407,(R Z5678 u107 107),Z2407,Z2407⟩,⟨Z3595,Z6984,Z3595,Z3595⟩⟩,⟨⟨(R u12 Z777 12),Z4666,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u1 Z1668 1),(R (R Z5389 u107 107) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2623,(R (R Z5806 u107 107) u127 127),Z2623,Z2623⟩,⟨Z3829,(R (R Z7168 u108 108) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4247,(R Z7432 u116 116),(R Z189 u76 76)⟩,⟨Z1025,Z4985,Z1025,Z1025⟩,⟨(R u117 Z1909 117),(R Z5506 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3022 57),(R Z6784 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4395 u93 93),(R Z7641 u116 116),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),Z5214,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5599 u102 102) u107 107),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩,⟨⟨Z653,(R Z4536 u102 102),(R Z7799 u108 108),Z653⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5320,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2455 46),(R Z5697 u127 127),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3649,(R (R Z7032 u108 108) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z4702,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R Z5409 u120 120),Z1718,Z1718⟩,⟨Z2665,(R Z5829 u120 120),Z2665,Z2665⟩,⟨Z3866,(R Z7211 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4079 u102 102),(R Z7258 u31 31),(R u65 Z24 65)⟩,⟨(R u84 Z891 84),(R Z4928 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1794,Z5438,Z1794,Z1794⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z5861 u120 120) u127 127),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),Z4287,(R (R Z7484 u108 108) u116 116),(R Z297 u102 102)⟩,⟨Z1107,(R (R Z5011 u102 102) u127 127),Z1107,Z1107⟩,⟨(R u7 Z1992 7),(R Z5530 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6837 u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4436 u107 107),(R (R Z7733 u28 28) u31 31),(R u12 Z454 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z5632,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3522,(R Z6922 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4610 u107 107) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,Z5346,Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z5732 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3718,Z7070,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4115,Z7293,(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4949 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,(R (R Z5461 u102 102) u120 120),Z1827,Z1827⟩,⟨(R Z2851 u53 53),Z6732,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),Z4320,(R (R Z7529 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2033,(R Z5560 u93 93),Z2033,Z2033⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4468 u127 127),(R (R Z7759 u28 28) u108 108),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5267 u102 102) u127 127),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5655 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3566,Z6952,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),Z4642,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R Z5366 u102 102),Z1649,Z1649⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5791 u107 107),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3784,(R Z7131 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4219 u107 107),(R Z7344 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z4970 u93 93) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1848,Z5488,Z1848,Z1848⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6757,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4364,(R Z7596 u28 28),(R u7 Z341 7)⟩,⟨Z1184,(R Z5197 u102 102),Z1184,Z1184⟩,⟨(R Z2081 u120 120),(R (R Z5584 u93 93) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3375,(R Z6881 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4510 u127 127),(R Z7781 u31 31),Z599⟩,⟨Z1392,(R Z5300 u120 120),Z1392,Z1392⟩,⟨Z2418,Z5682,Z2418,Z2418⟩,⟨Z3615,(R (R Z6992 u28 28) u31 31),Z3615,Z3615⟩⟩,⟨⟨Z794,(R Z4671 u127 127),Z794,Z794⟩,⟨(R u65 Z1689 65),(R Z5394 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R (R Z5814 u107 107) u120 120),Z2651,Z2651⟩,⟨Z3833,(R Z7184 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4254,(R Z7442 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R Z4990 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,(R (R Z5510 u93 93) u102 102),Z1925,Z1925⟩,⟨(R u57 Z3032 57),Z6792,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4400 u93 93),(R Z7649 u28 28),(R u1 Z396 1)⟩,⟨(R Z1232 u120 120),(R Z5221 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2191,(R Z5603 u102 102),Z2191,Z2191⟩,⟨Z3454,(R Z6899 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u46 Z659 46),(R Z4546 u102 102),(R Z7810 u116 116),(R u46 Z659 46)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5325,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2463,(R Z5705 u120 120),Z2463,Z2463⟩,⟨Z3654,(R Z7043 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z843 65),(R Z4721 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u42 42),(R (R Z5416 u120 120) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2671,(R (R Z5836 u120 120) u127 127),Z2671,Z2671⟩,⟨Z3881,Z7220,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z7239 u31 31),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4727 u120 120) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1758 106),(R Z5424 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2680,(R Z5842 u127 127),Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4263,(R (R Z7449 u28 28) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4996,Z1076,Z1076⟩,⟨(R u46 Z1935 46),(R Z5516 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z3059 121),(R Z6804 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4415 u93 93),(R (R Z7693 u28 28) u108 108),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z5228 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2210,(R Z5618 u107 107),Z2210,Z2210⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R Z673 u30 30),(R Z4590 u107 107),(R Z7827 u108 108),(R Z673 u30 30)⟩,⟨(R u126 Z1545 126),(R Z5332 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2489,(R (R Z5719 u102 102) u107 107),Z2489,Z2489⟩,⟨Z3663,Z7053,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4092,(R Z7268 u108 108),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z4935,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u107 107),Z5446,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z5872 u120 120) u127 127),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4302 u120 120),(R Z7503 u31 31),(R u7 Z310 7)⟩,⟨Z1118,(R (R Z5026 u107 107) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R (R Z5536 u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z6845 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u106 Z485 106),Z4446,(R (R Z7738 u28 28) u31 31),(R u106 Z485 106)⟩,⟨Z1322,Z5253,Z1322,Z1322⟩,⟨(R u46 Z2304 46),Z5638,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3530,(R Z6928 u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4619 u107 107) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1633,(R Z5352 u102 102),Z1633,Z1633⟩,⟨(R u121 Z2547 121),(R (R Z5740 u102 102) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3749,Z7076,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4191,Z7300,(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z4955 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1832,(R Z5475 u107 107),Z1832,Z1832⟩,⟨Z2885,Z6742,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z330 71),Z4342,(R Z7569 u31 31),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5046 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R Z5566 u93 93),Z2047,Z2047⟩,⟨Z3333,(R Z6865 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z550 12),Z4482,(R (R Z7766 u28 28) u116 116),(R u12 Z550 12)⟩,⟨Z1368,(R Z5283 u107 107),Z1368,Z1368⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5661 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3574,(R Z6972 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z758,(R Z4648 u127 127),Z758,Z758⟩,⟨Z1655,(R (R Z5372 u102 102) u127 127),Z1655,Z1655⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5797 u107 107),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3821,(R Z7138 u31 31),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4225,(R Z7365 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4976 u93 93) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5494,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2962 121),Z6764,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4372 u93 93),(R Z7604 u31 31),(R u71 Z362 71)⟩,⟨Z1198,(R Z5205 u120 120),Z1198,Z1198⟩,⟨(R Z2105 u42 42),Z5590,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3385,Z6888,Z3385,Z3385⟩⟩,⟨⟨Z632,(R Z4523 u102 102),(R (R Z7789 u31 31) u116 116),Z632⟩,⟨Z1427,(R Z5310 u120 120),Z1427,Z1427⟩,⟨(R (R Z2448 u107 107) u127 127),Z5688,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3632,(R (R Z6999 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z805 u76 76),(R Z4683 u120 120),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5400 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z5820 u120 120),Z2658,Z2658⟩,⟨Z3858,Z7195,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4057,(R Z7250 u28 28),(R u1 Z17 1)⟩,⟨Z864,(R Z4732 u127 127),Z864,Z864⟩,⟨Z1770,(R Z5429 u93 93),Z1770,Z1770⟩,⟨(R u117 Z2746 117),(R Z5850 u120 120),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z269,(R Z4271 u102 102),(R (R Z7457 u31 31) u108 108),Z269⟩,⟨Z1088,(R Z5001 u127 127),Z1088,Z1088⟩,⟨(R Z1947 u54 54),(R (R Z5521 u93 93) u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6814 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4422,(R Z7699 u31 31),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5233 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z5623 u107 107),Z2248,Z2248⟩,⟨Z3500,(R Z6913 u108 108),Z3500,Z3500⟩⟩,⟨⟨Z683,(R Z4595 u107 107),Z7831,Z683⟩,⟨Z1585,(R Z5338 u93 93),Z1585,Z1585⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R (R Z5724 u102 102) u107 107) u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3689,(R Z7058 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4100,Z7277,(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z4939,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1820,(R Z5451 u120 120),Z1820,Z1820⟩,⟨Z2830,Z6717,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),Z4308,(R Z7513 u31 31),(R u7 Z317 7)⟩,⟨Z1124,Z5031,Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),(R Z6850 u31 31),(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4458 u120 120),(R (R Z7744 u28 28) u108 108),(R u12 Z496 12)⟩,⟨(R Z1336 u122 122),(R (R Z5259 u102 102) u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2332,(R Z5644 u120 120),Z2332,Z2332⟩,⟨Z3546,(R Z6936 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),Z4624,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5357,Z1638,Z1638⟩,⟨Z2560,(R Z5745 u102 102),Z2560,Z2560⟩,⟨Z3757,Z7084,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,Z7309,(R u65 Z67 65)⟩,⟨Z958,Z4961,Z958,Z958⟩,⟨Z1836,(R (R Z5480 u107 107) u127 127),Z1836,Z1836⟩,⟨(R (R Z2900 u54 54) u64 64),Z6749,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4347,(R Z7589 u28 28),Z334⟩,⟨(R u71 Z1167 71),(R Z5054 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,(R (R Z5571 u93 93) u127 127),Z2056,Z2056⟩,⟨Z3341,(R Z6872 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z557 12),Z4496,(R Z7771 u31 31),(R u12 Z557 12)⟩,⟨Z1384,(R Z5289 u120 120),Z1384,Z1384⟩,⟨Z2401,(R Z5674 u107 107),Z2401,Z2401⟩,⟨Z3591,(R Z6978 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z771 12),(R Z4662 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1659,(R Z5385 u107 107),Z1659,Z1659⟩,⟨Z2617,(R Z5802 u107 107),Z2617,Z2617⟩,⟨Z3826,(R Z7154 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4243 u120 120),(R Z7409 u116 116),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4982 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1893,(R Z5500 u120 120),Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z6777 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4388 u93 93) u107 107),(R Z7634 u31 31),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),Z5209,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5595 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z6892 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R Z650 u93 93),(R Z4531 u102 102),(R (R Z7794 u31 31) u116 116),(R Z650 u93 93)⟩,⟨(R u84 Z1435 84),Z5315,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5693,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3642,(R Z7006 u31 31),Z3642,Z3642⟩⟩,⟨⟨(R Z810 u76 76),(R Z4690 u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1706,(R Z5405 u120 120),Z1706,Z1706⟩,⟨(R Z2662 u116 116),(R Z5825 u120 120),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3862,Z7201,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4067 u93 93),(R Z7254 u28 28),(R u65 Z21 65)⟩,⟨Z884,Z4924,Z884,Z884⟩,⟨Z1790,Z5435,Z1790,Z1790⟩,⟨(R u117 Z2758 117),Z5855,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z294,Z4284,(R Z7481 u116 116),Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5007 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5526 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6827 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z440,(R Z4427 u102 102),(R Z7723 u108 108),Z440⟩,⟨Z1288,(R Z5238 u107 107),Z1288,Z1288⟩,⟨(R u12 Z2252 12),Z5627,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3517,Z6919,Z3517,Z3517⟩⟩,⟨⟨Z695,(R Z4600 u107 107),(R (R Z7849 u108 108) u116 116),Z695⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5343 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R (R Z5729 u102 102) u120 120),Z2507,Z2507⟩,⟨Z3696,(R Z7064 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4111 u120 120),(R (R Z7288 u108 108) u116 116),(R u1 Z39 1)⟩,⟨Z915,Z4945,Z915,Z915⟩,⟨Z1824,(R Z5457 u102 102),Z1824,Z1824⟩,⟨Z2842,Z6725,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4315 u93 93),(R (R Z7522 u28 28) u31 31),(R u71 Z321 71)⟩,⟨Z1128,Z5036,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R (R (R Z5556 u93 93) u107 107) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6854 u31 31) u116 116),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z519,Z4464,(R (R Z7752 u28 28) u116 116),Z519⟩,⟨(R Z1340 u122 122),(R Z5263 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5651 u120 120) u127 127),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3551,Z6941,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z740 71),Z4632,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1643,(R Z5362 u127 127),Z1643,Z1643⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5752 u102 102) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3778,(R Z7119 u31 31),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4205,(R Z7333 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),(R Z4966 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1841,(R Z5485 u120 120),Z1841,Z1841⟩,⟨(R u57 Z2941 57),Z6753,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4359 u120 120),(R (R Z7593 u28 28) u108 108),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5194 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u102 102),(R (R Z5576 u93 93) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3359,(R Z6878 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4504 u120 120),(R (R Z7778 u31 31) u108 108),(R (R u12 Z570 12) u28 28)⟩,⟨Z1389,(R Z5295 u120 120),Z1389,Z1389⟩,⟨Z2409,(R (R Z5679 u107 107) u127 127),Z2409,Z2409⟩,⟨Z3596,Z6985,Z3596,Z3596⟩⟩,⟨⟨Z782,Z4667,Z782,Z782⟩,⟨(R u1 Z1672 1),Z5390,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R (R Z5808 u107 107) u120 120),Z2632,Z2632⟩,⟨Z3830,(R Z7170 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z194,Z4248,(R Z7435 u31 31),Z194⟩,⟨Z1028,Z4986,Z1028,Z1028⟩,⟨(R u117 Z1911 117),(R (R Z5507 u120 120) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z3029 57),(R Z6789 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4396 u93 93),(R (R Z7643 u28 28) u31 31),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),Z5215,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5600 u102 102),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z4543 u102 102) u120 120),(R Z7801 u116 116),Z654⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5321,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2458 46),(R Z5699 u120 120),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3651,Z7037,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z819 1),Z4704,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1724,Z5410,Z1724,Z1724⟩,⟨Z2667,Z5830,Z2667,Z2667⟩,⟨Z3868,(R Z7213 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u102 102),(R (R Z7261 u31 31) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z4929,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1797,(R Z5440 u120 120),Z1797,Z1797⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z5862 u127 127),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4288,(R Z7485 u108 108),(R Z298 u102 102)⟩,⟨Z1108,(R Z5021 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z5531 u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z6839 u28 28) u31 31),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z472,Z4438,(R (R Z7734 u28 28) u31 31),Z472⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5247 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u12 Z2262 12),Z5633,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3524,(R Z6923 u31 31),Z3524,Z3524⟩⟩,⟨⟨(R Z703 u110 110),(R Z4614 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5347,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5735 u102 102) u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3719,Z7071,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,Z7295,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),Z4950,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,(R Z5462 u102 102),Z1828,Z1828⟩,⟨(R u117 Z2863 117),Z6733,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z326 71),Z4322,(R (R Z7535 u31 31) u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5041 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,(R Z5561 u93 93),Z2036,Z2036⟩,⟨Z3321,(R Z6859 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4470 u102 102),(R (R Z7761 u28 28) u116 116),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5277 u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2347 u125 125),(R Z5656 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3568,(R Z6955 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),Z4643,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R Z5367 u102 102),Z1650,Z1650⟩,⟨Z2596,(R (R Z5793 u107 107) u120 120),Z2596,Z2596⟩,⟨Z3787,(R Z7132 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4220 u107 107),(R Z7355 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4971 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1851,Z5489,Z1851,Z1851⟩,⟨(R u121 Z2955 121),(R Z6760 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4366 u127 127),(R Z7598 u31 31),(R u7 Z342 7)⟩,⟨Z1186,Z5200,Z1186,Z1186⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5585 u93 93) u120 120) u127 127),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3376,Z6884,Z3376,Z3376⟩⟩,⟨⟨Z609,(R Z4512 u127 127),(R (R Z7783 u31 31) u108 108),Z609⟩,⟨Z1393,Z5301,Z1393,Z1393⟩,⟨Z2420,(R Z5684 u120 120),Z2420,Z2420⟩,⟨Z3616,(R Z6994 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z798,(R Z4672 u127 127),Z798,Z798⟩,⟨(R u65 Z1692 65),Z5395,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,(R (R (R Z5815 u107 107) u120 120) u127 127),Z2652,Z2652⟩,⟨Z3835,Z7188,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4255,Z7443,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),(R Z4991 u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R (R Z5512 u93 93) u107 107),Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z6794,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4403 u93 93),(R (R Z7650 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1235,(R Z5222 u93 93),Z1235,Z1235⟩,⟨Z2194,(R (R Z5605 u102 102) u120 120),Z2194,Z2194⟩,⟨Z3469,Z6900,Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z4547 u102 102),(R (R Z7813 u108 108) u116 116),Z663⟩,⟨(R u126 Z1539 126),(R Z5326 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u46 Z2467 46),(R (R Z5706 u120 120) u127 127),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3656,(R Z7044 u31 31),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z845 65),(R Z4722 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1740 106),(R Z5417 u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2672,(R Z5837 u127 127),Z2672,Z2672⟩,⟨Z3882,(R Z7223 u108 108),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4054,(R Z7244 u108 108),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4729 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u102 102),(R Z5425 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2683,(R Z5844 u120 120),Z2683,Z2683⟩⟩,⟨⟨Z247,Z4264,(R (R Z7451 u28 28) u116 116),Z247⟩,⟨Z1077,Z4997,Z1077,Z1077⟩,⟨Z1937,(R (R Z5518 u93 93) u120 120),Z1937,Z1937⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6808 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),(R Z7694 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5619 u107 107),Z2212,Z2212⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩,⟨⟨Z679,(R Z4591 u107 107),(R (R Z7828 u108 108) u116 116),Z679⟩,⟨(R u126 Z1546 126),(R Z5333 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2490,(R (R Z5720 u102 102) u107 107),Z2490,Z2490⟩,⟨Z3665,Z7054,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4094,(R Z7270 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z4936 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1817 u107 107),Z5447,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6713,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4303 u120 120),Z7505,(R u7 Z314 7)⟩,⟨Z1119,(R Z5027 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2010 71),(R (R Z5537 u93 93) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z486 106),Z4447,(R (R (R Z7739 u28 28) u31 31) u116 116),(R u106 Z486 106)⟩,⟨Z1326,(R Z5255 u120 120),Z1326,Z1326⟩,⟨Z2308,(R Z5640 u120 120),Z2308,Z2308⟩,⟨Z3531,(R Z6930 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4620 u107 107) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1634,(R Z5354 u107 107),Z1634,Z1634⟩,⟨(R u121 Z2548 121),(R Z5741 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,Z7077,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4192,Z7302,(R u65 Z64 65)⟩,⟨(R u84 Z948 84),Z4958,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5476 u107 107),Z1833,Z1833⟩,⟨Z2888,(R Z6744 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z331 71),Z4343,(R Z7576 u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5048 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5567 u93 93),Z2052,Z2052⟩,⟨Z3335,Z6866,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z551 12),Z4484,(R Z7767 u28 28),(R u12 Z551 12)⟩,⟨Z1372,(R (R Z5284 u107 107) u127 127),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5662 u102 102) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3575,(R Z6973 u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z764 12),Z4651,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1656,(R Z5382 u107 107),Z1656,Z1656⟩,⟨(R Z2611 u122 122),(R (R Z5799 u107 107) u120 120),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3823,(R (R Z7141 u31 31) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4227,(R (R Z7368 u31 31) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4977 u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5496 u120 120),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2963 121),(R Z6770 u31 31),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4375 u93 93),(R Z7614 u108 108),(R u71 Z363 71)⟩,⟨Z1202,Z5206,Z1202,Z1202⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5591,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3386,Z6889,Z3386,Z3386⟩⟩,⟨⟨(R Z646 u93 93),(R Z4524 u102 102),(R (R Z7791 u31 31) u108 108),(R Z646 u93 93)⟩,⟨(R u84 Z1429 84),(R (R Z5311 u120 120) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2449 u107 107),(R Z5690 u120 120),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3635,(R Z7002 u31 31),Z3635,Z3635⟩⟩,⟨⟨(R Z806 u76 76),Z4686,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),Z5401,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z5821,Z2659,Z2659⟩,⟨Z3859,(R Z7198 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4059,(R Z7251 u28 28),(R u1 Z18 1)⟩,⟨Z873,Z4921,Z873,Z873⟩,⟨Z1773,Z5431,Z1773,Z1773⟩,⟨(R u117 Z2751 117),(R (R Z5851 u120 120) u127 127),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,(R Z4272 u102 102),(R Z7458 u31 31),Z270⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5004 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1977,(R (R Z5523 u93 93) u107 107),Z1977,Z1977⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6817,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4424,(R (R Z7701 u31 31) u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R (R Z5234 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2249 12),(R (R Z5624 u107 107) u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3501,(R Z6915 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z689,(R Z4596 u107 107),(R (R Z7838 u108 108) u116 116),Z689⟩,⟨(R Z1600 u93 93),(R (R Z5339 u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5725 u102 102),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3690,(R Z7059 u31 31),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4102,(R Z7283 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),Z4940,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1821,Z5452,Z1821,Z1821⟩,⟨Z2831,Z6719,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),(R Z4311 u127 127),Z7515,(R u71 Z318 71)⟩,⟨Z1125,(R Z5033 u120 120),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R Z5552 u93 93) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),(R Z6851 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4459 u120 120),(R (R Z7746 u28 28) u116 116),(R u12 Z497 12)⟩,⟨(R Z1337 u122 122),(R Z5260 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2334,Z5645,Z2334,Z2334⟩,⟨Z3547,(R Z6937 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),Z4627,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1639,Z5358,Z1639,Z1639⟩,⟨Z2564,(R (R Z5746 u102 102) u127 127),Z2564,Z2564⟩,⟨Z3763,(R Z7097 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4199 u93 93),(R Z7322 u28 28),(R u65 Z68 65)⟩,⟨Z969,(R Z4963 u120 120),Z969,Z969⟩,⟨Z1837,Z5481,Z1837,Z1837⟩,⟨(R (R Z2902 u54 54) u64 64),Z6750,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4350,(R Z7590 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5055 u120 120) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R Z5572 u93 93),Z2061,Z2061⟩,⟨Z3351,(R Z6874 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z559 12),(R Z4501 u120 120),(R (R Z7772 u31 31) u108 108),(R u12 Z559 12)⟩,⟨Z1385,Z5290,Z1385,Z1385⟩,⟨Z2402,(R Z5675 u107 107),Z2402,Z2402⟩,⟨Z3593,(R Z6980 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z774,(R Z4663 u120 120),Z774,Z774⟩,⟨(R u1 Z1663 1),(R (R Z5387 u107 107) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2619,(R (R Z5804 u107 107) u120 120),Z2619,Z2619⟩,⟨Z3827,(R Z7156 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4244 u120 120),(R Z7413 u28 28),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4983,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1894 u53 53),Z5501,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z3020 57),Z6782,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4392 u93 93),Z7636,(R u71 Z367 71)⟩,⟨(R Z1208 u20 20),Z5210,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 Z2128 121),Z5596,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3437,Z6893,Z3437,Z3437⟩⟩,⟨⟨(R Z651 u93 93),(R Z4532 u102 102),(R (R Z7796 u31 31) u116 116),(R Z651 u93 93)⟩,⟨(R u84 Z1438 84),(R Z5316 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5695 u120 120),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3644,(R (R Z7007 u31 31) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z811,(R Z4691 u127 127),Z811,Z811⟩,⟨Z1712,Z5406,Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z5826,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3863,Z7203,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4068 u93 93),(R (R Z7255 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z4925,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨(R u117 Z2761 117),(R Z5856 u127 127),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z295 u102 102),Z4285,Z7482,(R Z295 u102 102)⟩,⟨Z1103,(R (R Z5009 u102 102) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5527 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6830 u31 31),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4428 u102 102),(R Z7725 u116 116),(R u12 Z443 12)⟩,⟨Z1296,Z5239,Z1296,Z1296⟩,⟨Z2259,(R Z5629 u120 120),Z2259,Z2259⟩,⟨Z3519,Z6920,Z3519,Z3519⟩⟩,⟨⟨(R Z700 u110 110),(R Z4602 u107 107),(R (R Z7851 u108 108) u116 116),(R Z700 u110 110)⟩,⟨(R Z1604 u127 127),Z5344,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2509 57),(R Z5730 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3697,Z7065,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4112 u120 120),(R Z7289 u108 108),(R u1 Z40 1)⟩,⟨Z917,Z4946,Z917,Z917⟩,⟨Z1825,(R Z5458 u102 102),Z1825,Z1825⟩,⟨Z2843,(R Z6727 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4316 u93 93),(R (R Z7527 u28 28) u108 108),(R u71 Z322 71)⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5557 u93 93) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,(R Z6855 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R Z540 u76 76),(R Z4466 u127 127),(R (R Z7755 u28 28) u108 108),(R Z540 u76 76)⟩,⟨Z1341,(R (R Z5265 u102 102) u120 120),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5652 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3563,(R Z6942 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R Z4637 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,(R (R Z5364 u102 102) u107 107),Z1644,Z1644⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5789 u107 107),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3780,(R (R Z7128 u28 28) u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z87,Z4207,(R Z7334 u31 31),Z87⟩,⟨(R u84 Z1001 84),(R Z4967 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1844,Z5486,Z1844,Z1844⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4362,(R Z7594 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5195,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5578 u93 93) u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3372,(R (R Z6879 u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4506,(R Z7779 u31 31),(R (R u12 Z571 12) u28 28)⟩,⟨Z1390,Z5296,Z1390,Z1390⟩,⟨Z2411,Z5680,Z2411,Z2411⟩,⟨Z3613,(R Z6988 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z787,Z4668,Z787,Z787⟩,⟨(R u1 Z1674 1),Z5391,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,(R Z5809 u107 107),Z2634,Z2634⟩,⟨Z3831,Z7173,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4249 u127 127),Z7439,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z4988 u120 120),Z1044,Z1044⟩,⟨(R u117 Z1914 117),(R Z5508 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3030 57),Z6790,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z386,(R Z4398 u93 93),(R Z7645 u28 28),Z386⟩,⟨(R u84 Z1220 84),Z5217,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5601 u102 102),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3446,(R Z6897 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4544 u102 102) u120 120),(R Z7808 u108 108),(R u46 Z656 46)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5322,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2459,Z5700,Z2459,Z2459⟩,⟨Z3652,Z7038,Z3652,Z3652⟩⟩,⟨⟨(R u1 Z823 1),(R Z4706 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u42 42),(R Z5411 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,(R Z5831 u127 127),Z2668,Z2668⟩,⟨Z3875,(R Z7217 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4086 u107 107),(R Z7262 u31 31),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z4930,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1813 u107 107),Z5441,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z5866 u120 120),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4291,(R Z7488 u116 116),(R u7 Z302 7)⟩,⟨Z1109,(R Z5022 u107 107),Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R (R (R Z5533 u93 93) u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3201 126),(R Z6841 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4440,(R (R Z7735 u28 28) u31 31),(R u106 Z473 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5249 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R Z5635 u120 120),Z2295,Z2295⟩,⟨Z3525,Z6925,Z3525,Z3525⟩⟩,⟨⟨(R Z704 u110 110),(R Z4615 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5349 u120 120),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2541 121),(R Z5736 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3722,(R Z7072 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4119 u127 127),Z7296,(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z4951 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,(R (R Z5463 u102 102) u127 127),Z1829,Z1829⟩,⟨(R u117 Z2864 117),(R Z6738 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4334 u107 107),(R (R Z7537 u31 31) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5042,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R (R Z5563 u93 93) u120 120),Z2041,Z2041⟩,⟨Z3322,Z6860,Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),(R Z4472 u102 102),(R (R Z7763 u28 28) u108 108),(R Z545 u107 107)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5278 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5657 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3569,(R Z6957 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),Z4644,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z5368 u102 102),Z1652,Z1652⟩,⟨Z2605,(R Z5794 u107 107),Z2605,Z2605⟩,⟨Z3789,(R (R Z7133 u28 28) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4221,(R Z7356 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4972 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1857,(R Z5491 u120 120),Z1857,Z1857⟩,⟨(R u121 Z2956 121),Z6761,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4367 u127 127),(R Z7599 u31 31),(R u7 Z343 7)⟩,⟨Z1191,Z5201,Z1191,Z1191⟩,⟨Z2083,(R (R Z5586 u93 93) u127 127),Z2083,Z2083⟩,⟨Z3380,Z6885,Z3380,Z3380⟩⟩,⟨⟨Z621,(R (R Z4518 u102 102) u107 107),(R (R Z7785 u31 31) u116 116),Z621⟩,⟨Z1421,(R Z5302 u127 127),Z1421,Z1421⟩,⟨Z2423,Z5685,Z2423,Z2423⟩,⟨Z3617,(R Z6995 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z799,Z4674,Z799,Z799⟩,⟨(R u65 Z1694 65),(R Z5396 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R (R Z5816 u107 107) u127 127),Z2655,Z2655⟩,⟨Z3837,Z7191,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4256,(R (R Z7444 u28 28) u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4993 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u46 Z1929 46),(R Z5513 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3034 57),Z6795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4410 u93 93) u120 120),(R (R Z7658 u31 31) u116 116),(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R Z5223 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,(R Z5606 u102 102),Z2196,Z2196⟩,⟨Z3470,Z6901,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z665 46),(R Z4548 u102 102),(R Z7821 u116 116),(R u46 Z665 46)⟩,⟨(R u126 Z1541 126),(R Z5327 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2469 46),(R Z5707 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3658,Z7047,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z847 65),(R Z4723 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1746 106),(R Z5419 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2674,Z5838,Z2674,Z2674⟩,⟨Z3883,(R Z7225 u116 116),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34349 ok34349)
