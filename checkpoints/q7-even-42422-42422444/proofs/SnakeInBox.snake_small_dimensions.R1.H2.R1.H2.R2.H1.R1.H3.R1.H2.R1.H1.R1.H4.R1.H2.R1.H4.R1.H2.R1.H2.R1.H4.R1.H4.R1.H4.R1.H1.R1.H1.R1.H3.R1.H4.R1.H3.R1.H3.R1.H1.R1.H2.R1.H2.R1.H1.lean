import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035922481624170540) (lf 57349) (lf 57349)) (node (lf 106113677893785) (lf 8486322028001467220020) (lf 106113677893785) (lf 106113677893785)) (node (lf 8486430125394151096454) (lf 16845635616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057856721) (lf 12751241278) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 106507) (lf 131948912394247) (lf 106507) (lf 106507)) (node (lf 1044931881714614408) (lf 9150566945342316298294) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1712209) (lf 138002668585028) (lf 1712209) (lf 1712209)) (lf 17249018049)) (node (node (lf 14027202705) (lf 1080947480969609240) (lf 14027202705) (lf 14027202705)) (node (lf 11216124835161333678124) (lf 8486484164185122619456) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 105784551419033653416149022) (lf 8191048000041778364428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331)) (node (node (lf 85232590831888008332066826) (lf 981870487788011548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685058205) (lf 1130480481410842632) (lf 12685058205) (lf 12685058205)) (node (lf 136905372803303) (lf 122056126218266) (lf 136905372803303) (lf 136905372803303)) (lf 3391851))) (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 8486367063997741006900) (lf 11476983971) (lf 11476983971)) (node (lf 15638077641) (lf 1130514568150859812) (lf 15638077641) (lf 15638077641)) (node (lf 2056439) (lf 130855172161606) (lf 2056439) (lf 2056439))) (node (node (lf 10537279629) (lf 7084324427007554584600) (lf 10537279629) (lf 10537279629)) (node (lf 26941055131661) (lf 126456722931776) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178546321) (lf 1130534363252768862) (lf 132505178546321) (lf 132505178546321)) (lf 3514795)) (node (node (lf 12147990681) (lf 774704904257503260) (lf 12147990681) (lf 12147990681)) (node (lf 132503030833297) (lf 981894676372734024) (lf 132503030833297) (lf 132503030833297)) (node (lf 7181475939) (lf 104463000387596) (lf 7181475939) (lf 7181475939)) (lf 3408183)) (node (node (lf 10805813403) (lf 7896026213243641315372) (lf 10805813403) (lf 10805813403)) (node (lf 105015575691422) (lf 1130485979237498892) (lf 105015575691422) (lf 105015575691422)) (node (lf 61030076604459) (lf 127554086797344) (lf 61030076604459) (lf 61030076604459)) (lf 3539315))) (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 1116991671688233012) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 16845717546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 1044943977952362558) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 8486322012608304431128) (lf 1433745) (lf 1433745)) (node (lf 8707709974640019669132) (lf 14362165334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430036119) (lf 6494019600652427411464) (lf 14430036119) (lf 14430036119)) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 7896026204447548293148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 9150566962934502342742) (lf 1482805) (lf 1482805)) (node (lf 129757943210148) (lf 7010456384819777716246) (lf 129757943210148) (lf 129757943210148)) (lf 3211591)) (node (node (lf 6375596059) (lf 864785692898099244) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231151776) (lf 1130491477466808342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129856929871) (lf 96768163708966) (lf 62129856929871) (lf 62129856929871)) (lf 3473791))) (node (node (node (lf 1122313) (lf 1117002667811340360) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 864791191127326774) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 1130534360165761072) (lf 6375989323) (lf 6375989323)) (lf 17249018089)) (node (node (lf 5435957261) (lf 8486367048604578218008) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 1044939576281907208) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 153933775577110) (lf 136349911810076) (lf 153933775577110) (lf 153933775577110)) (node (lf 105015642841255) (lf 1035947768177016922) (lf 105015642841255) (lf 105015642841255)) (node (lf 131407143526567) (lf 130851950936086) (lf 131407143526567) (lf 131407143526567)) (lf 3211615)) (node (node (lf 18144022470681) (lf 1035922479141093420) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630151028807) (lf 1130494776270176282) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080995317645164718) (lf 15570649130) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 819740897712504843)))) (node (node (node (node (lf 548869) (lf 981883684142137396) (lf 548869) (lf 548869)) (node (lf 864779649745649808) (lf 109963242962996) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1646665) (lf 1130514567882424352) (lf 1646665) (lf 1646665)) (node (lf 141303419117745) (lf 15570812990) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1155211) (lf 85772107743256) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 1080963973644025910) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 1130517868967493702) (lf 53331750363153) (lf 53331750363153)) (lf 3187075)) (node (node (lf 3422773267) (lf 8855464059666025971736) (lf 3422773267) (lf 3422773267)) (node (lf 11216124835161333661712) (lf 1026926274868412480) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1004422578034032798) (lf 91268860657676) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522861)) (node (node (lf 120407060603027) (lf 1035913683048071196) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356211759) (lf 1130493675550572552) (lf 35738356211759) (lf 35738356211759)) (node (lf 16712016103) (lf 90170691190816) (lf 16712016103) (lf 16712016103)) (lf 3244399))) (node (node (node (lf 1335435) (lf 14362402902) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 9150485879449511854132) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747592) (lf 1130496976098770982) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2056371) (lf 122059750096976) (lf 2056371) (lf 2056371))) (node (node (lf 11611119757) (lf 774702705905336344) (lf 11611119757) (lf 11611119757)) (node (lf 1351104630041640972) (lf 117661166649416) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107586627) (lf 6493884492663606050824) (lf 6107586627) (lf 6107586627)) (lf 3211529)) (node (node (lf 1482905) (lf 98966515908636) (lf 1482905) (lf 1482905)) (node (lf 132504104607889) (lf 1117002666804510792) (lf 132504104607889) (lf 132504104607889)) (node (lf 15369789635) (lf 114358605185036) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 10805813389) (lf 9150404810258172526636) (lf 10805813389) (lf 10805813389)) (node (lf 175926223028256) (lf 1130494775330652172) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545428901930) (lf 1071984265401319456) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424633))) (node (node (node (lf 1155205) (lf 868363) (lf 1155205) (lf 1155205)) (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906513037) (lf 1130514568553513002) (lf 15906513037) (lf 15906513037)) (node (lf 16712130743) (lf 127556905418820) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 109961363914776) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (node (lf 1761481) (lf 104462731952136) (lf 1761481) (lf 1761481)) (lf 3326223)) (node (node (lf 100615582834835) (lf 8486322014807327686684) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 1080981565830070358) (lf 169328347856932) (lf 169328347856932)) (node (lf 65428391780391) (lf 6272631657866327261206) (lf 65428391780391) (lf 65428391780391)) (lf 3342663)) (node (node (lf 10805829787) (lf 8855301941074556616748) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1130500273559961622) (lf 1597507) (lf 1597507)) (node (lf 7449960551) (lf 111061815083046) (lf 7449960551) (lf 7449960551)) (lf 10201686040))) (node (node (node (lf 9739988966106397196292) (lf 1117010364392734806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 900819988146356278) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 16846028880) (lf 7449862223) (lf 7449862223)) (lf 2056429)) (node (node (lf 3288604689) (lf 900803494800850968) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (node (lf 137453651968154) (lf 1044946173351772168) (lf 137453651968154) (lf 137453651968154)) (lf 3211553)) (node (node (lf 10268893321) (lf 864776896805077020) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322663) (lf 1035953265466703968) (lf 135802505322663) (lf 135802505322663)) (node (lf 131407143297191) (lf 6272613645666841002010) (lf 131407143297191) (lf 131407143297191)) (lf 3408225)) (node (node (lf 35736342732825) (lf 1026915280154820652) (lf 35736342732825) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 1130507970409906202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 1044943976610185258) (lf 1974385) (lf 1974385)) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 12214951990) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130534359092019232) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445818464107209818288) (lf 13959299140) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1155085) (lf 702645111196188696) (lf 1155085) (lf 1155085)) (node (lf 10994736874783114616842) (lf 9150611981338590085174) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396716473473078771728) (lf 1130517869235929162) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3252619)) (node (node (lf 1466515) (lf 1116976278525526040) (lf 1466515) (lf 1466515)) (node (lf 12953460911) (lf 1116998268757999680) (lf 12953460911) (lf 12953460911)) (node (lf 1004422578034032798) (lf 93467883945996) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309873)) (node (node (lf 981870491076804746) (lf 8855464061865049227292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732417495893667069982) (lf 16845438984) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16175145189) (lf 96767761055776) (lf 16175145189) (lf 16175145189)) (lf 3408241))) (node (node (node (lf 1597603) (lf 14630469643) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 8855401024664405458996) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175256455500754599946) (lf 137999849914406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 991351) (lf 130856782774366) (lf 991351) (lf 991351))) (node (node (lf 647185) (lf 98966247473176) (lf 647185) (lf 647185)) (node (lf 103915460059277) (lf 126457259802696) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470487) (lf 6125012661583527231496) (lf 52232641470487) (lf 52232641470487)) (lf 3326217)) (node (node (lf 1482885) (lf 810733701276532764) (lf 1482885) (lf 1482885)) (node (lf 3557187619) (lf 9150620998433449492552) (lf 3557187619) (lf 3557187619)) (node (lf 1035953273856082082) (lf 7305766414088694906892) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3522881)) (node (node (lf 846764701413228684) (lf 119858310889516) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421857) (lf 1130507969470382092) (lf 106115691421857) (lf 106115691421857)) (node (lf 1974509) (lf 1044931881579446308) (lf 1974509) (lf 1974509)) (lf 3539321))) (node (node (node (lf 73735) (lf 16643981323) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 12214599734) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15839346828) (lf 1130534359763107882) (lf 15839346828) (lf 15839346828)) (node (lf 1117028512710705334) (lf 1044949476047454278) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433759) (lf 125354526933016) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (node (lf 1646745) (lf 114358336749576) (lf 1646745) (lf 1646745)) (lf 3293463)) (node (node (lf 118209782210711) (lf 109961632350236) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058213) (lf 1080981565830152278) (lf 12685058213) (lf 12685058213)) (node (lf 131407277777123) (lf 6494019608349008805910) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 10671579287) (lf 8043744281021662281772) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1130512368188047382) (lf 13624729795) (lf 13624729795)) (node (lf 7449960495) (lf 130853024677926) (lf 7449960495) (lf 7449960495)) (lf 83569326358539))) (node (node (node (lf 9731907717) (lf 1035947770391609434) (lf 9731907717) (lf 9731907717)) (node (lf 15637815463) (lf 8412679167994082541622) (lf 15637815463) (lf 15637815463)) (node (lf 16040730831) (lf 138001460527166) (lf 16040730831) (lf 16040730831)) (lf 1941693)) (node (node (lf 10805715085) (lf 8486466127796380549144) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8486403099391829803072) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 6051207673089068548108) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 10268893321) (lf 8855301932278463594524) (lf 10268893321) (lf 10268893321)) (node (lf 1107989974220161174) (lf 1080990361923141728) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8781695141208057757862) (lf 8191120065332397817882) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 53328528744465) (lf 1080958476085968940) (lf 53328528744465) (lf 53328528744465)) (node (lf 113812943986883) (lf 1130517866014703642) (lf 113812943986883) (lf 113812943986883)) (node (lf 1657386792661942320) (lf 11811717168) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1035913685262712860)))) (node (node (node (node (lf 1106053) (lf 100062001020935) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 16845668388) (lf 114912455614601) (lf 114912455614601)) (node (lf 974899) (lf 111063962566726) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 8855139800492854706200) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 94569476931722) (lf 117660629778496) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178595529) (lf 1130525566220091472) (lf 132505178595529) (lf 132505178595529)) (lf 3350935)) (node (node (lf 1253523) (lf 94568469331996) (lf 1253523) (lf 1253523)) (node (lf 11879686289) (lf 8855473088855513284672) (lf 11879686289) (lf 11879686289)) (node (lf 6510223393) (lf 8781415867995595816972) (lf 6510223393) (lf 6510223393)) (lf 3473717)) (node (node (lf 2214830107) (lf 98967589650476) (lf 2214830107) (lf 2214830107)) (node (lf 105565935550638) (lf 1130517864806744072) (lf 105565935550638) (lf 105565935550638)) (node (lf 16712081641) (lf 114359947362336) (lf 16712081641) (lf 16712081641)) (lf 3539313))) (node (node (node (lf 2483101701) (lf 786443) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 8855419039062914973748) (lf 15369281699) (lf 15369281699)) (node (lf 13893198019) (lf 1130525563401519142) (lf 13893198019) (lf 13893198019)) (node (lf 974951) (lf 999903577189679166) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 7379517368183718068248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 6936768500368374268044) (lf 119861129461846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967038151) (lf 1044923083607244808) (lf 14967038151) (lf 14967038151)) (lf 3260685)) (node (node (lf 47830433718291) (lf 9150395794262824747036) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170899) (lf 8412697199984778100822) (lf 12148170899) (lf 12148170899)) (node (lf 129757943210210) (lf 8781541968785162420236) (lf 129757943210210) (lf 129757943210210)) (lf 3227973)) (node (node (lf 4228128799) (lf 11543593004) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 1130525561656688652) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941677) (lf 114360215797796) (lf 1941677) (lf 1941677)) (lf 3359103))) (node (node (node (lf 1122439) (lf 105560230330379) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 131953610063926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1130514568956166192) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 1071984268622544976) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 136349643374616) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 16107044960) (lf 7449600047) (lf 7449600047)) (node (lf 6376087635) (lf 855758700554993672) (lf 6376087635) (lf 6376087635)) (lf 3490073)) (node (node (lf 7896026205551489900678) (lf 125354795368476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638307581975) (lf 1080983764853325914) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407277777063) (lf 108861718052886) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 14966579351) (lf 981879283209945132) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 138004279771158) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192058063) (lf 1071984265803972646) (lf 132507192058063) (lf 132507192058063)) (lf 1116976279532273688))) (node (node (node (lf 13490069641) (lf 126452897726560) (lf 13490069641) (lf 13490069641)) (node (lf 15637717129) (lf 9150548930943806783542) (lf 15637717129) (lf 15637717129)) (node (lf 14966972615) (lf 1130525565012131902) (lf 14966972615) (lf 14966972615)) (lf 210014640652382)) (node (node (lf 11879456905) (lf 8855419023669752184856) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8486466149786613104704) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338079) (lf 8191029985643268849676) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 10805780617) (lf 963856088607408156) (lf 10805780617) (lf 10805780617)) (node (lf 12953559221) (lf 1080989262411546724) (lf 12953559221) (lf 12953559221)) (node (lf 132506789404901) (lf 10335322138) (lf 132506789404901) (lf 132506789404901)) (lf 3359079)) (node (node (lf 87046201075363972919820304) (lf 7379517383576880857140) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486173379) (lf 1130493677161185312) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192074417) (lf 15570698288) (lf 132507192074417) (lf 132507192074417)) (lf 11543085067))))) (node (node (node (node (node (lf 90117) (lf 94567328989228) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 8855256909476329340980) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486466154191170060422) (lf 1130507970812559392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057660081) (lf 108864402407486) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 221195) (lf 6346382606463792283672) (lf 221195) (lf 221195)) (node (lf 127554490237064) (lf 1026920777310273590) (lf 127554490237064) (lf 127554490237064)) (node (lf 62127843434569) (lf 138003608223812) (lf 62127843434569) (lf 62127843434569)) (lf 17248952513)) (node (node (lf 7674638256168252833928) (lf 1116976278525444120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11216124826914795126800) (lf 981890278997311552) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245099727) (lf 8781343810401557757964) (lf 122610245099727) (lf 122610245099727)) (lf 3260715)) (node (node (lf 10404368998033204142090) (lf 8855419025868775440412) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12684992669) (lf 1130485978969063432) (lf 12684992669) (lf 12684992669)) (node (lf 132506789404873) (lf 15570518042) (lf 132506789404873) (lf 132506789404873)) (lf 3441003))) (node (node (node (lf 1335431) (lf 13422362635) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 864790091615698996) (lf 12013854883) (lf 12013854883)) (node (lf 14027399305) (lf 1130517866685792292) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 114362765934666) (lf 2023651) (lf 2023651))) (node (node (lf 11611021453) (lf 8043555118842196099096) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 12885770304) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360086160) (lf 138004683096174) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3547567)) (node (node (lf 1286297) (lf 774704904928591900) (lf 1286297) (lf 1286297)) (node (lf 12953460881) (lf 981894677043822664) (lf 12953460881) (lf 12953460881)) (node (lf 6778806339) (lf 9395798028) (lf 6778806339) (lf 6778806339)) (lf 3424567)) (node (node (lf 88521223397517) (lf 8043600165833586163756) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1130488178260787212) (lf 1581121) (lf 1581121)) (node (lf 58830516477995) (lf 8191246169420499304480) (lf 58830516477995) (lf 58830516477995)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 15435874315) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8486529193584326639668) (lf 12148056197) (lf 12148056197)) (node (lf 15906513099) (lf 1130507971483648042) (lf 15906513099) (lf 15906513099)) (node (lf 7986667575) (lf 8191291221909447508030) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 819738702179123224) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488437388) (lf 131955757547606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16577650839) (lf 93467615510536) (lf 16577650839) (lf 16577650839)) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 8043600157037493141532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 1026938369496318038) (lf 169328347856932) (lf 169328347856932)) (node (lf 1892455) (lf 8191048005539336503318) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 4228112407) (lf 8412580083304722071596) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 1130493676490096662) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584211047) (lf 104464745218086) (lf 7584211047) (lf 7584211047)) (lf 3539327))) (node (node (node (lf 13745036271621) (lf 117656804655190) (lf 13745036271621) (lf 13745036271621)) (node (lf 15503646887) (lf 8855301946572114755638) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 16845881406) (lf 7449731147) (lf 7449731147)) (lf 140754200477928)) (node (node (lf 2214731785) (lf 864774698452910104) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 127552476184584) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 153933305790472) (lf 7379562406379015110684) (lf 153933305790472) (lf 153933305790472)) (node (lf 105015642841239) (lf 8855473103149164445786) (lf 105015642841239) (lf 105015642841239)) (node (lf 127008828350631) (lf 8191210135125922136086) (lf 127008828350631) (lf 127008828350631)) (lf 3277151)) (node (node (lf 35736342749209) (lf 94565114314796) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687899719) (lf 1130496975293464602) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436039342) (lf 130853293113386) (lf 131957436039342) (lf 131957436039342)) (lf 10469212167)))) (node (node (node (node (lf 286727) (lf 98965106982964) (lf 286727) (lf 286727)) (node (lf 864779649745617040) (lf 117659824472116) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120453701) (lf 1130517866417356832) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445818464107210014928) (lf 130854635290686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269899) (lf 7084252369413516525592) (lf 1269899) (lf 1269899)) (node (lf 58827026571307) (lf 1116992771199860790) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 1130525565549002822) (lf 62128917192721) (lf 62128917192721)) (lf 3195139)) (node (node (lf 5570256915) (lf 9150611964845915668504) (lf 5570256915) (lf 5570256915)) (node (lf 11879702701) (lf 1035933474257371200) (lf 11879702701) (lf 11879702701)) (node (lf 122610177982622) (lf 7010510422517748121612) (lf 122610177982622) (lf 122610177982622)) (lf 3178801)) (node (node (lf 711654513434574986) (lf 85769021292572) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592311) (lf 1130494775062216712) (lf 4362592311) (lf 4362592311)) (node (lf 15638257865) (lf 91270202834976) (lf 15638257865) (lf 15638257865)) (lf 3285391))) (node (node (node (lf 1597579) (lf 14362001419) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8043744285419708792884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1130500274633703462) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 15570960464) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 8855211858086892765208) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 119860189937736) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586579) (lf 76974940848136) (lf 6107586579) (lf 6107586579)) (lf 3227913)) (node (node (lf 12147990661) (lf 7084360458003596869660) (lf 12147990661) (lf 12147990661)) (node (lf 8855301943827497320592) (lf 9150611991234194735176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15369789603) (lf 122055186694156) (lf 15369789603) (lf 15369789603)) (lf 3408193)) (node (node (lf 12684894365) (lf 105564659515436) (lf 12684894365) (lf 12684894365)) (node (lf 1441187619047604256) (lf 1130496974353940492) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630361895557480490) (lf 91270471270436) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 1138794) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 109963377180726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15839396042) (lf 1130517867088445482) (lf 15839396042) (lf 15839396042)) (node (lf 16577781975) (lf 127557308121156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (node (lf 2040023) (lf 9127362568) (lf 2040023) (lf 2040023)) (lf 3162391)) (node (node (lf 118209782161559) (lf 819740901202378780) (lf 118209782161559) (lf 118209782161559)) (node (lf 20669964324) (lf 1117010363385905238) (lf 20669964324) (lf 20669964324)) (node (lf 61029808136231) (lf 6493992586751244533782) (lf 61029808136231) (lf 61029808136231)) (lf 3408201)) (node (node (lf 10805829783) (lf 900814489917128748) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 16845553686) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833871) (lf 114360350015526) (lf 61030076833871) (lf 61030076833871)) (lf 981868290979348504))) (node (node (node (lf 79791760533807327459983364) (lf 119856096346202) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 9150485880549023481910) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 16846143582) (lf 14027448523) (lf 14027448523)) (lf 2056381)) (node (node (lf 5436088337) (lf 8043744270026546003992) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 16107044970) (lf 16040452263) (lf 16040452263)) (node (lf 794715) (lf 1044949471886704648) (lf 794715) (lf 794715)) (lf 3244321)) (node (node (lf 1253527) (lf 8412580074508629049372) (lf 1253527) (lf 1253527)) (node (lf 135802505322647) (lf 125351439925344) (lf 135802505322647) (lf 135802505322647)) (node (lf 135805189808295) (lf 91269800181786) (lf 135805189808295) (lf 135805189808295)) (lf 3440993)) (node (node (lf 53328528777241) (lf 8855464070661142249516) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 137999044608026) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 1044957170749915178) (lf 62129856716849) (lf 62129856716849)) (lf 981870490002604060)))) (node (node (node (node (lf 548883) (lf 864791188308672519) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 1477224663142154248) (lf 1130494776941264932) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 9445818464106941382832) (lf 14898937924) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 24740152582149) (lf 8412417942723020161048) (lf 24740152582149) (lf 24740152582149)) (node (lf 10994736874783047434250) (lf 1035927976967716918) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461298454544) (lf 1130525565817438282) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3260675)) (node (node (lf 10403111059) (lf 9150666008041444212760) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 8486529200181396406336) (lf 16174686383) (lf 16174686383)) (node (lf 6510338129) (lf 7010528436916257636364) (lf 6510338129) (lf 6510338129)) (lf 3375413)) (node (node (lf 981871590588432522) (lf 9150611967044938924060) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372719) (lf 1130507969201946632) (lf 106115691372719) (lf 106115691372719)) (node (lf 16712016101) (lf 104464342564896) (lf 16712016101) (lf 16712016101)) (lf 3441009))) (node (node (node (lf 7158066364012550996100) (lf 14630871130) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 9150548929844295155764) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094792527882) (lf 1130512369261789222) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147495) (lf 15973810286) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 810731502253277208) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 13422641224) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 84671522357256) (lf 52232641372183) (lf 52232641372183)) (lf 3178765)) (node (node (lf 810733705035399300) (lf 8412526031313100505116) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 3557187603) (lf 1080973869248757832) (lf 3557187603) (lf 3557187603)) (node (lf 1876069) (lf 8781505939988143390732) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 1302559) (lf 11543511084) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1130512367516958732) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177901) (lf 104464611000356) (lf 16175177901) (lf 16175177901)) (lf 3187075))) (node (node (node (lf 188423) (lf 16644137080) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 125356540198966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15839395980) (lf 16845766704) (lf 15839395980) (lf 15839395980)) (node (lf 2039929) (lf 1071984267951456326) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 15301640288) (lf 7449468971) (lf 7449468971)) (node (lf 2039961) (lf 122054918258696) (lf 2039961) (lf 2039961)) (lf 3326231)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103366241173668) (lf 1026940568519573594) (lf 103366241173668) (lf 103366241173668)) (node (lf 128108608643271) (lf 93468555034646) (lf 128108608643271) (lf 128108608643271)) (lf 3293515)) (node (node (lf 12819095707) (lf 8412679162496524402732) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1130514567211335702) (lf 15235342531) (lf 15235342531)) (node (lf 7449927759) (lf 127554489450534) (lf 7449927759) (lf 7449927759)) (lf 83572212629528))) (node (node (node (lf 13490004101) (lf 119853881704455) (lf 13490004101) (lf 13490004101)) (node (lf 15637733513) (lf 8486466144289054965814) (lf 15637733513) (lf 15637733513)) (node (lf 13893198023) (lf 1130512370872401982) (lf 13893198023) (lf 13893198023)) (lf 140754267504828)) (node (node (lf 11879456909) (lf 963853890255241240) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 9150485886046581620800) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332690034775) (lf 6272568601973985820684) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 10805780617) (lf 9150449837458353291292) (lf 10805780617) (lf 10805780617)) (node (lf 1107986125593821334) (lf 131948912394336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076843046387410583718) (lf 1044928582373425178) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 53330676293657) (lf 9150666019036560490540) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007083520195) (lf 1130525562596212762) (lf 127007083520195) (lf 127007083520195)) (node (lf 202317723467824) (lf 108863462883376) (lf 202317723467824) (lf 202317723467824)) (lf 1035913685531148316)))) (node (node (node (node (lf 1138821) (lf 1026920777309929483) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 8043645206227906461748) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1130507971080994852) (lf 15638012103) (lf 15638012103)) (node (lf 811059) (lf 114362497499206) (lf 811059) (lf 811059))) (node (node (lf 9887652997286160605194) (lf 9150287705672744402968) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 95668988559498) (lf 119859653066816) (lf 95668988559498) (lf 95668988559498)) (node (lf 16174948553) (lf 138004280246352) (lf 16174948553) (lf 16174948553)) (lf 3416479)) (node (node (lf 12147990675) (lf 7084324429206577840156) (lf 12147990675) (lf 12147990675)) (node (lf 16174686381) (lf 1080969471202246720) (lf 16174686381) (lf 16174686381)) (node (lf 1585320401457250336) (lf 96766418878476) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506485)) (node (node (lf 1946378253) (lf 7896017206044386557996) (lf 1946378253) (lf 1946378253)) (node (lf 105565935550622) (lf 1130525561388253192) (lf 105565935550622) (lf 105565935550622)) (node (lf 16175145161) (lf 122056528871456) (lf 16175145161) (lf 16175145161)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 1138784) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 1026919677798645812) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698537163) (lf 138004279902246) (lf 14698537163) (lf 14698537163)) (node (lf 974935) (lf 127556100063294) (lf 974935) (lf 974935))) (node (node (lf 1187979) (lf 7896026202248525037592) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486564) (lf 14362083414) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16577716439) (lf 6272631650169745866760) (lf 16577716439) (lf 16577716439)) (lf 3293453)) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 8486484176279750525014) (lf 12282388643) (lf 12282388643)) (node (lf 1062977070778040484) (lf 8781650055176219508748) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293509)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (node (lf 141300197630113) (lf 138004279689228) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 122056797306916) (lf 1957999) (lf 1957999)) (lf 3383707))) (node (node (node (lf 1237127) (lf 963880277192015879) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 136351656640566) (lf 12282290339) (lf 12282290339)) (node (lf 6376005711) (lf 1130517867491098672) (lf 6376005711) (lf 6376005711)) (node (lf 3080313) (lf 1071984269562069086) (lf 3080313) (lf 3080313))) (node (node (lf 1140957193) (lf 7896071238244798824472) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 16643981408) (lf 11879702699) (lf 11879702699)) (node (lf 6376087627) (lf 7305766411889671651336) (lf 6376087627) (lf 6376087627)) (lf 3162395)) (node (node (lf 7896026205551422750854) (lf 126454307012636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 1117012562409160794) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805324288199) (lf 114359276273686) (lf 135805324288199) (lf 135805324288199)) (lf 3260753)) (node (node (lf 14966841503) (lf 981879283881033772) (lf 14966841503) (lf 14966841503)) (node (lf 1459205866317692932) (lf 1130534358420930582) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132507192058031) (lf 1044931881982099498) (lf 132507192058031) (lf 132507192058031)) (lf 774704900767711243))) (node (node (node (lf 13490135177) (lf 131948912312331) (lf 13490135177) (lf 13490135177)) (node (lf 15637815433) (lf 981884780768084022) (lf 15637815433) (lf 15637815433)) (node (lf 16040714439) (lf 138004280098878) (lf 16040714439) (lf 16040714439)) (lf 210014640652350)) (node (node (lf 14026940553) (lf 1026904284635856920) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672337) (lf 963875880487796800) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376087639) (lf 8781325796003048243212) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 1269787) (lf 8486466129995403804700) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1117019159479009382) (lf 12953559213) (lf 12953559213)) (node (lf 136904835916005) (lf 108861986488346) (lf 136904835916005) (lf 136904835916005)) (lf 3408231)) (node (node (lf 87046201075363972919787536) (lf 7896026217641687826484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023044291) (lf 1130494776672829472) (lf 127008023044291) (lf 127008023044291)) (node (lf 141303419363537) (lf 130853695766576) (lf 141303419363537) (lf 141303419363537)) (lf 11543863340))))) (node (node (node (node (node (lf 155653) (lf 1080958477897957420) (lf 155653) (lf 155653)) (node (lf 725166411895472272) (lf 9150404814656219037748) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 8486466157489772093574) (lf 137999447261216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 141303419314385) (lf 114361960628286) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 352267) (lf 6641530511643681980440) (lf 352267) (lf 352267)) (node (lf 127555161342088) (lf 1035927976699232310) (lf 127555161342088) (lf 127555161342088)) (node (lf 62128917192783) (lf 138004682096708) (lf 62128917192783) (lf 62128917192783)) (lf 141303889133760)) (node (node (lf 1204243) (lf 8486529178191163850776) (lf 1204243) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 8855419045659984740416) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610245099679) (lf 7010501415318493364236) (lf 122610245099679) (lf 122610245099679)) (lf 3309867)) (node (node (lf 10404368998033136959498) (lf 9150566931048665137180) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 864795044384964764) (lf 1130488177992351752) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16175145191) (lf 130852219371546) (lf 16175145191) (lf 16175145191)) (lf 3457387))) (node (node (node (lf 1597575) (lf 13422911560) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 900818887963639860) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035209) (lf 1130525563267301412) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023603) (lf 122059347443786) (lf 2023603) (lf 2023603))) (node (node (lf 10537246853) (lf 774702705234247704) (lf 10537246853) (lf 10537246853)) (node (lf 26941055082509) (lf 131954281152576) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 6051162634893771505672) (lf 5839151171) (lf 5839151171)) (lf 3383707)) (node (node (lf 12147957893) (lf 9150359765465805717532) (lf 12147957893) (lf 12147957893)) (node (lf 16174817457) (lf 9150566955237920948296) (lf 16174817457) (lf 16174817457)) (node (lf 7181492323) (lf 108861046964236) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 10537361549) (lf 819749696624312364) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 1130491476795719692) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098570) (lf 1044943975939096608) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3375481))) (node (node (node (lf 1122437) (lf 15436177510) (lf 1122437) (lf 1122437)) (node (lf 15369412773) (lf 8855473082258443518004) (lf 15369412773) (lf 15369412773)) (node (lf 14027415693) (lf 138000118349866) (lf 14027415693) (lf 14027415693)) (node (lf 16712130791) (lf 1071984267414585406) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 8855256894083166552088) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 1044928581165465608) (lf 122609976533143) (lf 122609976533143)) (lf 3260687)) (node (node (lf 84023517546408279848181766) (lf 819740900531290140) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 1035945568885276758) (lf 169328347856932) (lf 169328347856932)) (node (lf 61029808365639) (lf 6493974572352735019030) (lf 61029808365639) (lf 61029808365639)) (lf 3260743)) (node (node (lf 6375596055) (lf 8486367059599694495788) (lf 6375596055) (lf 6375596055)) (node (lf 1153027620231053472) (lf 1130494776001740822) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129856897071) (lf 11140628518) (lf 62129856897071) (lf 62129856897071)) (lf 9060483083))) (node (node (node (lf 40133852209157) (lf 117654187327499) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298467) (lf 900819987475267638) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 16845946950) (lf 6375989319) (lf 6375989319)) (lf 2056411)) (node (node (lf 3288473609) (lf 8855301930079440338968) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 15435907174) (lf 12819226795) (lf 12819226795)) (node (lf 137453853434058) (lf 8191246156226359771144) (lf 137453853434058) (lf 137453853434058)) (lf 3391773)) (node (node (lf 153933775577096) (lf 7896071240443822080028) (lf 153933775577096) (lf 153933775577096)) (node (lf 100617327796375) (lf 1080983764853407834) (lf 100617327796375) (lf 100617327796375)) (node (lf 135805726941383) (lf 999881586957123606) (lf 135805726941383) (lf 135805726941383)) (lf 3318163)) (node (node (lf 53328528793625) (lf 1080958476085887020) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630687883331) (lf 1130500273828397082) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080995317645164718) (lf 8191210146121038413866) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 10470088732)))) (node (node (node (node (lf 286731) (lf 12214255623) (lf 286731) (lf 286731)) (node (lf 864779649611399312) (lf 119858847760436) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 40136939708425) (lf 1130525562998865952) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445818464107210014896) (lf 13288128580) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1400971) (lf 7379400274593406222360) (lf 1400971) (lf 1400971)) (node (lf 10994466657705893576714) (lf 8486529194683838267446) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 138004280164422) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3219847)) (node (node (lf 1237139) (lf 8855473066865280729112) (lf 1237139) (lf 1237139)) (node (lf 106114751783085) (lf 105560230592576) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610177917086) (lf 7453232280287582666764) (lf 122610177917086) (lf 122610177917086)) (lf 3211569)) (node (node (lf 8043492070650799079562) (lf 1080949679992864796) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 1130496974085505032) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803301) (lf 7674593220167616217120) (lf 136905372803301) (lf 136905372803301)) (lf 3342703))) (node (node (node (lf 1335443) (lf 14630469639) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 963869282746941492) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 16845684774) (lf 58829979639883) (lf 58829979639883)) (node (lf 137455464104114) (lf 130855843250256) (lf 137455464104114) (lf 137455464104114))) (node (node (lf 139271) (lf 9150359763266782461976) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 13422559304) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 82472499068936) (lf 1761367) (lf 1761367)) (lf 3260681)) (node (node (lf 1286277) (lf 7379508363183486566428) (lf 1286277) (lf 1286277)) (node (lf 1466419) (lf 1035937872572366920) (lf 1466419) (lf 1466419)) (node (lf 15504007363) (lf 15570403340) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 103914654638221) (lf 109962706092076) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926222913568) (lf 1130500272888872972) (lf 175926222913568) (lf 175926222913568)) (node (lf 13355938164155175485482) (lf 1044928583044513828) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473785))) (node (node (node (lf 1351813) (lf 16107044875) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 13960298636) (lf 1130525563669954602) (lf 13960298636) (lf 13960298636)) (node (lf 16577781943) (lf 130857453862980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 119856968712216) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 14630600794) (lf 7449485359) (lf 7449485359)) (node (lf 1761433) (lf 108860778528776) (lf 1761433) (lf 1761433)) (lf 3227927)) (node (node (lf 100615985488019) (lf 8855256896282189807644) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058227) (lf 9150611998930776129622) (lf 12685058227) (lf 12685058227)) (node (lf 13208400242012121219142) (lf 90170020102166) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162443)) (node (node (lf 12819112095) (lf 8486403088396713525292) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1130507970141470742) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833839) (lf 122056931524646) (lf 61030076833839) (lf 61030076833839)) (lf 83569326358535))) (node (node (node (lf 9740205138888510980100) (lf 1026940571136852058) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 8043744286519220420662) (lf 15637733541) (lf 15637733541)) (node (lf 14027448519) (lf 2056424) (lf 14027448519) (lf 14027448519)) (lf 2105581)) (node (node (lf 5436219409) (lf 963853889584152600) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 16643981418) (lf 16040583343) (lf 16040583343)) (node (lf 745501) (lf 1071984263790706696) (lf 745501) (lf 745501)) (lf 3277089)) (node (node (lf 88520954929289) (lf 8486367050803601473564) (lf 88520954929289) (lf 88520954929289)) (node (lf 855784546461073558) (lf 1117018059967332448) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076870068535266394310) (lf 93468823470106) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145)) (node (node (lf 53330676293661) (lf 1035922479409578028) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1130512368456482842) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723713616) (lf 1071984266072408106) (lf 202317723713616) (lf 202317723713616)) (lf 1026906483658555403)))) (node (node (node (node (lf 548899) (lf 864791188308672523) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 12080463924) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 1130496975964553252) (lf 14027399367) (lf 14027399367)) (node (lf 9445818463007429755056) (lf 1900612) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 80999653353768227677749252) (lf 8486204919017992585240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 783720904639398026) (lf 9150620988537844842550) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448521) (lf 138004280197194) (lf 14027448521) (lf 14027448521)) (lf 3293443)) (node (node (lf 12013723795) (lf 6641602571436743295004) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 1026926275271098432) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510338081) (lf 8191120057635816423436) (lf 6510338081) (lf 6510338081)) (lf 3391797)) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 1130512367248523272) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241481) (lf 10737975328) (lf 15638241481) (lf 15638241481)) (lf 3457393))) (node (node (node (lf 1089541) (lf 786439) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 981883681256456244) (lf 11611185315) (lf 11611185315)) (node (lf 12175328519692063694858) (lf 1130514568285077542) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121147479) (lf 891817184522174526) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 100065759117336) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 131954818023496) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104422856248672326) (lf 87970057289736) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195149)) (node (node (lf 1237015) (lf 8486313007608072929308) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 9150666034429723279432) (lf 12282405043) (lf 12282405043)) (node (lf 195719848542276) (lf 8191246158425383026700) (lf 195719848542276) (lf 195719848542276)) (lf 3178821)) (node (node (lf 2214846491) (lf 125355869110316) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1130514566540247052) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941733) (lf 11006410788) (lf 1941733) (lf 1941733)) (lf 3219847))) (node (node (node (lf 319495) (lf 900825487919087680) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 126456051843126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 1130507971886301232) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 1044949476315889738) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 10201415704) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 15435874400) (lf 4228243495) (lf 4228243495)) (node (lf 136353804779672) (lf 15570370568) (lf 136353804779672) (lf 136353804779672)) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 119857237147676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1499191) (lf 1035947767908532314) (lf 1499191) (lf 1499191)) (node (lf 135805726957799) (lf 104463671476246) (lf 135805726957799) (lf 135805726957799)) (lf 3178833)) (node (node (lf 14966579355) (lf 8855401020266358947884) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1130517865746268182) (lf 15235375299) (lf 15235375299)) (node (lf 7449927727) (lf 1044943976341749798) (lf 7449927727) (lf 7449927727)) (lf 1026904287253135384))) (node (node (node (lf 10268844169) (lf 119855827992666) (lf 10268844169) (lf 10268844169)) (node (lf 11879620745) (lf 963870382929657910) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 1130514569895690302) (lf 14966972619) (lf 14966972619)) (lf 7986864191)) (node (node (lf 14026940557) (lf 8855401009271242670104) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 8043744292016778559552) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510338139) (lf 6493929530858903093260) (lf 6510338139) (lf 6510338139)) (lf 3227943)) (node (node (lf 1319065) (lf 7896107269240841109532) (lf 1319065) (lf 1319065)) (node (lf 1107989974220062870) (lf 1117024657037197408) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076870068535266164902) (lf 96767358402586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457381)) (node (node (lf 87045020344130017658339344) (lf 100067638165556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127008023060679) (lf 138004279803930) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192107241) (lf 114361021104176) (lf 132507192107241) (lf 132507192107241)) (lf 85769020735499)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 864790090944610356) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 137999715696676) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 122059079008326) (lf 679987) (lf 679987))) (node (node (lf 9731940485) (lf 6715389545532692463640) (lf 9731940485) (lf 9731940485)) (node (lf 1417261) (lf 12885688384) (lf 1417261) (lf 1417261)) (node (lf 14027399313) (lf 1130534362313244752) (lf 14027399313) (lf 14027399313)) (lf 3449251)) (node (node (lf 1286291) (lf 7895981168451274506268) (lf 1286291) (lf 1286291)) (node (lf 106114751766673) (lf 8043744296414825070664) (lf 106114751766673) (lf 106114751766673)) (node (lf 1859683) (lf 7010555458514021908492) (lf 1859683) (lf 1859683)) (lf 3522869)) (node (node (lf 2214830093) (lf 100067101294636) (lf 2214830093) (lf 2214830093)) (node (lf 105565935485086) (lf 138004279656456) (lf 105565935485086) (lf 105565935485086)) (node (lf 16712016073) (lf 15570567200) (lf 16712016073) (lf 16712016073)) (lf 3391859))) (node (node (node (lf 2483134469) (lf 15301640203) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 1035926877187604532) (lf 12148121765) (lf 12148121765)) (node (lf 14698504387) (lf 1130534359494672422) (lf 14698504387) (lf 14698504387)) (node (lf 974903) (lf 7674737351848366751806) (lf 974903) (lf 974903))) (node (node (lf 1187975) (lf 819738701508034584) (lf 1187975) (lf 1187975)) (node (lf 8707655931444491223180) (lf 125358687682646) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038103) (lf 6493992579054663139336) (lf 14967038103) (lf 14967038103)) (lf 3326221)) (node (node (lf 47830836387863) (lf 7084369465202851627036) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 981902373625217110) (lf 12282388627) (lf 12282388627)) (node (lf 127558718603428) (lf 1071984264059142156) (lf 127558718603428) (lf 127558718603428)) (lf 3342661)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305052832) (lf 1130534357749841932) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62129856929895) (lf 15570599972) (lf 62129856929895) (lf 62129856929895)) (lf 3408255))) (node (node (node (lf 1368199) (lf 963880280480464968) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 864791190456238134) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1130525564072607792) (lf 7449747535) (lf 7449747535)) (lf 17249018103)) (node (node (lf 2214731789) (lf 864774697781821464) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 6376087579) (lf 7674701293364533772296) (lf 6376087579) (lf 6376087579)) (lf 3195163)) (node (node (lf 1253401) (lf 10469851164) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 1026940568922259546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 128108608413863) (lf 122055857782806) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 8191210140627843104918) (lf 8855419034664868462636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459221259681832964) (lf 1130491477735243802) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131957436235982) (lf 104465013653546) (lf 131957436235982) (lf 131957436235982)) (lf 810733698323546123))) (node (node (node (lf 7379382255801213173892) (lf 136348502524000) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 8412697182392592056374) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 1130534361105285182) (lf 16040845519) (lf 16040845519)) (lf 210014640521278)) (node (node (lf 11879587985) (lf 1035911484024815640) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446929) (lf 981890278326222912) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087583) (lf 6272586616372495335436) (lf 6376087583) (lf 6376087583)) (lf 3162411)) (node (node (lf 50029725442067) (lf 963856089278496796) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 9150666050922397696102) (lf 12953559197) (lf 12953559197)) (node (lf 128108608659657) (lf 111061009776666) (lf 128108608659657) (lf 128108608659657)) (lf 3424615)) (node (node (lf 106113677910173) (lf 819754094670823476) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023109831) (lf 1130496975696117792) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419363505) (lf 1044943977012838448) (lf 141303419363505) (lf 141303419363505)) (lf 900814492802809900))))) (node (node (node (node (node (lf 286725) (lf 900818890580885556) (lf 286725) (lf 286725)) (node (lf 864779649745649816) (lf 105565196386356) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8486466157489704943750) (lf 1130512368859136032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789224625) (lf 122058542137406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 614411) (lf 6715317487938654404632) (lf 614411) (lf 614411)) (node (lf 127555161325704) (lf 100062672453686) (lf 127555161325704) (lf 127555161325704)) (node (lf 62128917192777) (lf 1130514570432561222) (lf 62128917192777) (lf 62128917192777)) (lf 3162371)) (node (node (lf 1812127763) (lf 1026904285038542872) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 9150566950839874437184) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610177982670) (lf 1044925282898968588) (lf 122610177982670) (lf 122610177982670)) (lf 3391789)) (node (node (lf 120407194837147) (lf 1026906483659112476) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1130491476527284232) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 8191210137324945391642) (lf 136904835915977) (lf 136904835915977)) (lf 3539307))) (node (node (node (lf 1204363) (lf 14362001415) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 8486403092794760036404) (lf 12013887651) (lf 12013887651)) (node (lf 15638012041) (lf 1130534359360454692) (lf 15638012041) (lf 15638012041)) (node (lf 2056419) (lf 15570911306) (lf 2056419) (lf 2056419))) (node (node (lf 11610988677) (lf 8486276976612030644248) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 136352327729216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839151123) (lf 6272523563778688778248) (lf 5839151123) (lf 5839151123)) (lf 3178761)) (node (node (lf 1253509) (lf 6715425576528734748700) (lf 1253509) (lf 1253509)) (node (lf 16174686353) (lf 109958277103688) (lf 16174686353) (lf 16174686353)) (node (lf 15504023779) (lf 111060070252556) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 12684861595) (lf 8486322023603420708908) (lf 12684861595) (lf 12684861595)) (node (lf 175926223028272) (lf 1130493675819008012) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098538) (lf 1044949473497317408) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 1106026) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 9150666023434607001652) (lf 15369281669) (lf 15369281669)) (node (lf 15906463885) (lf 1130512369530224682) (lf 15906463885) (lf 15906463885)) (node (lf 16712130775) (lf 127556636950596) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433739) (lf 105563317338136) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 14630518874) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553853078) (lf 96766150443016) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 20669964338) (lf 117654858498134) (lf 20669964338) (lf 20669964338)) (node (lf 61029808365607) (lf 87970996813846) (lf 61029808365607) (lf 61029808365607)) (lf 3293511)) (node (node (lf 6375858207) (lf 864785693569187884) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620096835744) (lf 1130496975025029142) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7584211023) (lf 108862791794726) (lf 7584211023) (lf 7584211023)) (lf 10201653272))) (node (node (node (lf 40133852274697) (lf 1026938372113596502) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 8486403093894271664182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 16845979722) (lf 7449731143) (lf 7449731143)) (lf 2105595)) (node (node (lf 5435957257) (lf 9150449835259330035736) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 131956831289446) (lf 16040452267) (lf 16040452267)) (node (lf 137453853434010) (lf 1044943974328483848) (lf 137453853434010) (lf 137453853434010)) (lf 3178785)) (node (node (lf 10805780631) (lf 8043645193033766928412) (lf 10805780631) (lf 10805780631)) (node (lf 105015642742935) (lf 1117012562409242714) (lf 105015642742935) (lf 105015642742935)) (node (lf 135805726941351) (lf 8191246163922941165590) (lf 135805726941351) (lf 135805726941351)) (lf 3342687)) (node (node (lf 18143888220177) (lf 1116987273641721900) (lf 18143888220177) (lf 18143888220177)) (node (lf 56630687948871) (lf 16845586458) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407076245678) (lf 127554757885994) (lf 131407076245678) (lf 131407076245678)) (lf 10469212171)))) (node (node (node (node (lf 548875) (lf 12214255627) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 12080382004) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 138004279853088) (lf 44535120453641) (lf 44535120453641)) (node (lf 8892402629997261095088) (lf 13556596804) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1663115) (lf 7895909108658213191704) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 1026920777712959542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540187664) (lf 1130534361642156102) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227907)) (node (node (lf 1269907) (lf 9150620972045170425880) (lf 1269907) (lf 1269907)) (node (lf 132503030849709) (lf 1080969471202164800) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609909481630) (lf 8191102043237306908684) (lf 122609909481630) (lf 122609909481630)) (lf 3244337)) (node (node (lf 981871590655615114) (lf 1116978477548699676) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592287) (lf 1130500272620437512) (lf 4362592287) (lf 4362592287)) (node (lf 132506789388489) (lf 1044926383752790048) (lf 132506789388489) (lf 132506789388489)) (lf 3375473))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 8412679166894570913844) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1130507971215212582) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 15571075166) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 6715425574329711493144) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 125357748158536) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470535) (lf 7305586267904576503816) (lf 52232641470535) (lf 52232641470535)) (lf 3293449)) (node (node (lf 1482909) (lf 7896017197248293535772) (lf 1482909) (lf 1482909)) (node (lf 3691421747) (lf 8855473093253559795784) (lf 3691421747) (lf 3691421747)) (node (lf 15504007331) (lf 130851279847436) (lf 15504007331) (lf 15504007331)) (lf 3473729)) (node (node (lf 12684861581) (lf 117659287601196) (lf 12684861581) (lf 12684861581)) (node (lf 106115691421873) (lf 16845471756) (lf 106115691421873) (lf 106115691421873)) (node (lf 16175177957) (lf 7010555471708161441828) (lf 16175177957) (lf 16175177957)) (lf 3506553))) (node (node (node (lf 1105927) (lf 16644104312) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (node (lf 129756332376204) (lf 138004279935018) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577650871) (lf 1044946177512521798) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695879) (lf 10201333784) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (node (lf 2040009) (lf 111059801817096) (lf 2040009) (lf 2040009)) (lf 3277079)) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170917) (lf 9150621006130030886998) (lf 12148170917) (lf 12148170917)) (node (lf 13208400242012121219110) (lf 91269531746326) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211)) (node (node (lf 14966595743) (lf 900814490588217388) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 137998776172566) (lf 5033746499) (lf 5033746499)) (node (lf 7449960527) (lf 15570616358) (lf 7449960527) (lf 7449960527)) (lf 83571944194072))) (node (node (node (lf 9740205143287027277830) (lf 1035947770123173978) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 963870382258569270) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 16846274670) (lf 14966989007) (lf 14966989007)) (lf 2105533)) (node (node (lf 9731940489) (lf 8412679151501408124952) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794653) (lf 5903633720499123699724) (lf 794653) (lf 794653)) (lf 3326241)) (node (node (lf 10805780631) (lf 864776897476165660) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974220161190) (lf 126450951569504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076870068535266394278) (lf 7674611231267590848538) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 35736342700049) (lf 8855473077860397006892) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 1130514567479771162) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 202317723713584) (lf 104465416306736) (lf 202317723713584) (lf 202317723713584)) (lf 1026906486276390940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644129827) (lf 131953475846196) (lf 6644129827) (lf 6644129827)) (node (lf 128107132035271) (lf 1130500274499485732) (lf 128107132035271) (lf 128107132035271)) (node (lf 974947) (lf 15972810820) (lf 974947) (lf 974947))) (node (node (lf 9887580933094851559428) (lf 702645111867277336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95669055742090) (lf 109964048269376) (lf 95669055742090) (lf 95669055742090)) (node (lf 16174948559) (lf 1130534361910591562) (lf 16174948559) (lf 16174948559)) (lf 3318163)) (node (node (lf 12013756563) (lf 6715389547731715719196) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 1035933474525855808) (lf 12953460909) (lf 12953460909)) (node (lf 53332689952801) (lf 1044928581433901068) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 18143888236557) (lf 6715425585324827770924) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 1130514566271811592) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136905372803273) (lf 108862389141536) (lf 136905372803273) (lf 136905372803273)) (lf 3482023))) (node (node (node (lf 872488965) (lf 1106016) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 8412697181293080428596) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 1130517866820010022) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 936853181466968126) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 7084369463003828371480) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 136352864600136) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104419007622332438) (lf 7674566185375712411656) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244301)) (node (node (lf 30238247673875) (lf 8855247889082935050268) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170915) (lf 981902372954128470) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542244) (lf 1044943974596919308) (lf 195719848542244) (lf 195719848542244)) (lf 3195205)) (node (node (lf 2214846487) (lf 126455380754476) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1130517865075179532) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676909) (lf 108862657576996) (lf 15906676909) (lf 15906676909)) (lf 3416479))) (node (node (node (lf 581639) (lf 105559559241739) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 12214681654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465227) (lf 1130512369932877872) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 1044957172897398858) (lf 25233924214) (lf 25233924214))) (node (node (lf 7600842271574581133446) (lf 131951596797976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 868448) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 130851011411976) (lf 1794139) (lf 1794139)) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 10469769244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307680295) (lf 119853881753690) (lf 34638307680295) (lf 34638307680295)) (node (lf 131407277777095) (lf 10066886678) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)) (node (node (lf 12819095703) (lf 9150548925446248644652) (lf 12819095703) (lf 12819095703)) (node (lf 124258371551427) (lf 1130525562327777302) (lf 124258371551427) (lf 124258371551427)) (node (lf 110620845065368920025317422) (lf 1044949473899970598) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035911486239457304))) (node (node (node (lf 110511187435657) (lf 119856096428122) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637815461) (lf 8855401025763917086774) (lf 15637815461) (lf 15637815461)) (node (lf 16040714443) (lf 1130517868430622782) (lf 16040714443) (lf 16040714443)) (lf 7449862207)) (node (node (lf 10805715081) (lf 981868288093667352) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 963875879816708160) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338135) (lf 82472767504396) (lf 6510338135) (lf 6510338135)) (lf 3260711)) (node (node (lf 1253513) (lf 900805694495195164) (lf 1253513) (lf 1253513)) (node (lf 9076653868811560468630) (lf 8855473108646722584676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076870067985174806694) (lf 104463939911706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301)) (node (node (lf 87046200935750735069642768) (lf 7084369478396991160372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393151171) (lf 1130534358689366042) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192074449) (lf 122057602613296) (lf 132507192074449) (lf 132507192074449)) (lf 1080949679992307723)))) (node (node (node (node (lf 1335429) (lf 12885426187) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 8412580087702768582708) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 1130512369127571492) (lf 128106595147913) (lf 128106595147913)) (node (lf 1666396739890462770) (lf 15570878534) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293082253) (lf 94568200896536) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131685) (lf 125357211287616) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948497) (lf 138004280361054) (lf 16174948497) (lf 16174948497)) (lf 3482023)) (node (node (lf 1482899) (lf 8043555121041219354652) (lf 1482899) (lf 1482899)) (node (lf 132504104607917) (lf 963880277863219272) (lf 132504104607917) (lf 132504104607917)) (node (lf 6913040483) (lf 1044931879968833548) (lf 6913040483) (lf 6913040483)) (lf 3359031)) (node (node (lf 1279039888305635340) (lf 7379517379178834346028) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 1130534357481406472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9150666052579048063176) (lf 130852622024736) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424627))) (node (node (node (lf 4630618117) (lf 15301959780) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 1080962874132398132) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 1130500274902138922) (lf 120410416439491) (lf 120410416439491)) (node (lf 7986798679) (lf 8191246185913173721150) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 8412535036313332006936) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16577650887) (lf 91268592222216) (lf 16577650887) (lf 16577650887)) (lf 3162383)) (node (node (lf 47832447000599) (lf 7379517370382741323804) (lf 47832447000599) (lf 47832447000599)) (node (lf 819754100241744018) (lf 8855419057754612645974) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 129757741858980) (lf 84672461881366) (lf 129757741858980) (lf 129757741858980)) (lf 3162439)) (node (node (lf 4228112411) (lf 8043645201829859950636) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620231151792) (lf 1130488178931875862) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7584211051) (lf 93469628776486) (lf 7584211051) (lf 7584211051)) (lf 3441023))) (node (node (node (lf 1630343) (lf 1035937874786959432) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 8412580088802280210486) (lf 12282355879) (lf 12282355879)) (node (lf 5302214727) (lf 138004279984176) (lf 5302214727) (lf 5302214727)) (lf 16712130793)) (node (node (lf 3288473613) (lf 8412580072309605793816) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 15301689444) (lf 12819243183) (lf 12819243183)) (node (lf 6107521051) (lf 8191210127429340741640) (lf 6107521051) (lf 6107521051)) (lf 3244315)) (node (node (lf 18143619768329) (lf 131951865233436) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 8855464095949909688410) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407143526599) (lf 15570485270) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 1318945) (lf 1026915279752134700) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130493676758532122) (lf 1630279) (lf 1630279)) (node (lf 131957436235950) (lf 122057199960106) (lf 131957436235950) (lf 131957436235950)) (lf 819740897712504839))) (node (node (node (lf 1138699) (lf 126450951569415) (lf 1138699) (lf 1138699)) (node (lf 127555161342116) (lf 8486484158687564480566) (lf 127555161342116) (lf 127555161342116)) (node (lf 8781650092566125297862) (lf 138002265882692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018097)) (node (node (lf 14027071633) (lf 83569998037016) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 8412697187890150195264) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376054863) (lf 7010456379322219577356) (lf 6376054863) (lf 6376054863)) (lf 3195179)) (node (node (lf 10404098780955983101962) (lf 8855401011470265925660) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685058221) (lf 1117024657037197418) (lf 12685058221) (lf 12685058221)) (node (lf 15638257893) (lf 114359544709146) (lf 15638257893) (lf 15638257893)) (lf 3457383)) (node (node (lf 106113677910169) (lf 8412535051706494795828) (lf 106113677910169) (lf 106113677910169)) (node (lf 7896134315035445444742) (lf 1130500274231050272) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507191877809) (lf 1071984266475061296) (lf 132507191877809) (lf 132507191877809)) (lf 981879282806915079))))))
set_option maxRecDepth 524288 in
private def p36067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dfe2d084e108693df633586670c5218841b983c707313dee1e784b307dd3dde33284c49edb152c1f54f4380aa094477f820f187e0b9414d44c5898a144279fc66508c6119c78fcc591d3e315a77ec0ff0415200e0458efc900331bc1748f3f1e5a3ddc40081b3073a0e841b3826318a6199c33583c7074606cc16980850cca2ebc15088031cf63d740d08f1e900706cc33486670c22200c2f58bd5193606f41368bf118463c7c0ca8f6c900727bc2e489f0900331bc7bb8f3f1e5a3c0c174805d1e8607341ce83a106ce098c6298baf07461994150800b08aa1174234880101ae03fc2868c989003200c2e488009e870ba43358667078e0e641ce835506ce076c0e98c53010a2f2c7a1827318d9002e04282a101be002a7bcce9f19153dde79f8f2d1e0631027bac6cd02813dce08281071e2e2f8a7b8cbed1d3e2fba7b7c069000a05027a7cf4f01713db606f803d012a0bfc7b5c6b51ecf1ed43864f4d811e11ac06b4f3f9e7e0ba40448f3918de19ac3338f4d0366076c0eb81d3039a0f1c1cc835504d62f2c7b38c529ed33d7c05c4f679ea63d0a7b2c7a30d992c6658d85c916313d8e2598bca9ebf1b347abc7a30d853d0e5c88053059a03946008be71e86057c08386c51d1e05027a6c2e91e763cfc0448f3900ba31bc3358667073a0e8406b83a3078e0d9c0d18f4b053a3d327a7c6c7060a1c4634b87109e9b19a433386651eae3d347a78f5d1cf611d43088f5f037a2f545e98f618bd616845754f5f84da2fd27aecf5b17e607145df4f5b837a07045eb4f579eae314a7acc00907d53d5e7a98455001603941358f5584da2e72005c2cd0cca0bfc77d870b0016014c02b8689178e2f4437e8e9f051e16845e94f53810602145f14f5181da03945cc4f3f85d2022479c866b0cd2199c15d8f3f073a3cec7a583c69e9f2f940de8bc89e9b2f8c0de8bc69e9702240d48eee88671d3c2194f498f661b2a79fcf3f18313d1e04481951ddd3cfe79f8c529e83014c01c80e302be3bd603480b91dea1a9a79fcc6f05d2022479c8c41042607340e981d703b606cc335866905760a7c7a080ad01d203b479f8c0b088a30227a2c4b3028d3d0616980851e821c2c34486bf1e872f2c635805308d202e27a0c2d3060617ac5e58c6900a63cfc2228c668dc31e2c3704f3f85a6021433284630b42276c14786ff0d1a1b0405c80e917ba13846064f3d87320e840e683c69e7719ac33380bf01e23b8a60ecc1d1712103460f4f3984420a6a79bc54307dd3cd6164805501723bec36183a30d220e6437a835504a13cce77f83a306aa0e62787cf0f0de1068e0d18f1e9e630bfc74c82509e5f1ed436e4f2d8cd619a4795c2bf058602341728f2984360a6a793c7b30e7d3c9636e8f238f6a1b02790c1cd05be0ecc1ce4f19820e014c78c4ee58cd6199c77247e98cd6022404581b10fd13c7e332818f8116063a778cef1032e02245de4f1d87420b7c1e34ee98c52188402d805d06e63ba278dc6890d4e01a278cc6bf0d821b0c344868d0d221b9c36e86cd03ee060427981429e2f074c76e4f15821a054a789c78b0ded3c460a080690d963c3e3d986a69e1b010c7434f03811a3c0a785cc9d088a2ef2784c6970df13c1e3de87818f6e1e02782c6f901721a5c3634efd8cca3bf2781c2e5052d3c060458efc9dff08541284efd8226064a77dc2ff1df302e477bc70b1deb1ecc35f4ef38cca03b417f870b0d121afc05c845708b23baa778c195032e2ef4777c04901553bb6332846508c23bae6478e9f192d3ba606580cd07413b9e05f879581820e8234fc69f0f293b9606080f91dc70f1c1ce4ee18902112a76fc2451d393b763328e678116064a1cdc6311ccd0e661cd80d107313b6e17685e701a60e72392c6690cce0e4c192860d0c2a11c42f346a38d461c92111c223044a18b21a1c22d06851ee63188ed50d4b1a943dc414b82960dca76cc0a108a53b5e31986549dab18c433e4ed38cb20d1c768c7a70e2b1edc38a469d8f521a7439683a68ebf1d7c352c6a50f4a1962767c63f07c612d2766c1db1d7e0e72765c67f1d9316643314ec78c621962762ce8b00653b0e31e867c9d8307cc1d4471f8f761c7a75fc0d50a1d1c5e38b83a90d3a1cb275ec7b90f761c4a75dc32f068d1e7e09f835c8db31e7c30f46a18d421b6275cc69d0e460d7275bc7bb0ebd3ad6758862c9d671eac38b431586520c5406b4eb1805a00bc2984eaf8c4e39ca17ec2fd03de0eb2756c2e305293aae2da844a895712ac754c3db002e1cd43d986869d4f19e42f687b90f761e3a752c63d07160d6a751c2e505293a861a7811102653a7e047847307a2110274ec37906a53a6e1818e998de23a5e3d9870a9d2b02fc061850c9d27030c06982049d23016407b817382e601f2747c78b0d9d154e20085530ab618b2746c0c9019e00ca745c21d043e18b2744c05f08e60ffa743c05901fe05e4211807c9d0b11f406b420d89ae39ec73e4207841a02fc1034e8388de128a740c7b30ea939fe17085e49cfb2e5c2708b9a8a1709142a045078a16034c2834e7b839e39e6237850c9cef01642368419080139d61c186729ce70df43394e7185ce0a5a737c6570a6e39b63d38e6b8f6e1dca734c5b90ce5399e32b867b0f4a39963dd87b89cc718d432c4e618c6e196272fc2f90be5397611082e304cd) (ReplayFast.packedGroup 6 0x75c4018f53015a31bc62982cd100219946148be300aa152c6238e9f1eee3e0c6248c4d08c6070427080b90d7e1b0436186890d1a1a44385874f0dea3e2c128835507320e8c2e183069f1719942a58c471d3e312423188809dc703d4219c04b015502b60eb880318de314c16688010cca02b474f8f770866107c6148c4d17c6312423481d71eee313427081c1010e015477180b91f07036407680e518962e3420c81689dc7021c02a86c10d861a34348874f0dea094c440c0150861107e04682e5052e0a6c7cf823504fe107c43fcf2d03ae016c33586690cce010c077827900fa0aec0b682e51dc510ce0eb80ad1eee200c6378c53059a2004219887f0b423d5c5f0888118713d5e0428055042a3e1414786f318ff1ed437f488198de200462980ad03ae10cc43f85a108c60a2404282cd0cd619a433286270c420704270887316c2276c2b782bb04f2220405c86c30d2230b437a8f84910303945c8487f810a075c7bb86651d3e200c02d8bef186a324c0e0821508d23cd406c80e901da039406f8c0919222e5c5da816d00861e2620c807c886702147bb86651d3e200c16682a10f1217a42f582fb08662fbc61a8c93038201547c284691e0913f67ab86f48867199423185a1086613f402a8f8310e513f623185a1086602147c984fd0d221bd47c28c37187603d42368417094513f633286c3017213e427e8b568867021461c80551f0a1bcc641868d079a10ca3c4cf7710060b3463f84630b42175c3c486910dea21fc61c80551f0921fe33486670cca2204306858510fe3e2c5b048818cca22045b28f8b9f0a3e0e2708be098ff0a8414e80851eee199474f8803059a2ed45f78c35192601547c2846903821bd434886c3017203b463f8c909eef11e47bb4c7f8cca3a7c4018bef059a03d42368f77192611a40e080b901d23d2c60440ad83ae200c6378c53059a200433486670c4e18842bb80ad1f063e2c7c6829f1f2a2b9c3068611088a3e942d08c8718422ac413c8b97081a31fa7d2cfa91f1e19945b085d70f121a4437a8f8517c2137c61a4fa19cf60f1a7c6cf8b1f0602144008f8f0c42189c2bb81d7100631bc62982cd0cd2199c7d08be1042a3e14379868d0dfe0a3c2d08bef088a18447c68bf09f4319a47c1808510023e3c31086270aee31bc62982cd0cce3e843088ae70bd630dc10a8f850de61a3437f85bf051d3e867c18f8b010a02b44008f8f0c42189c2bb8c6f18a60b3407a84451f4a30d410a8f850de61a3437f828f0b7e05a47d04fa58cca168426f8b609f4330d45cb8f8501ca3a6a7c5cf8310023e3c31086270aee075c4018c6f18a60b347968f8b1f4a3e840428ba917462e947c280e9036a3c127d2c66508aa11a4233850d19153e2e0568c5318de19947d28f8b08ba11a42338c891cf6322a7d2c0d901ca037c7d84f8b9e5a3e0c4008f8f0c42189c2bb81d7100631bc62982cd0cca3e2c06189b7054214347c94f8b9e5a3e0c05688010c42189c2bb81d71006314c63786690cce3e943088f8b1f5a0a845d98bb7081e3ec60b48b809f4b3e3c0eb8803059a199473d8f931f430a844db4f93810a2ea45d18bb91f4a3e127c1c8011f1e31bc62982cd1f063e7c6148c47171a119c0728fa1175631147c94faf836a065c05c80971f571afc3d986b29f433e0c4008f9f171a311c7d08c45881a31127cfc08d05ca0a5c7cf8f2c9f0702b40eb805b0cd6199c7c1808d05ca0a5c14d839d1e5a007c077807d02da0f1a7c1c0ad1f0603ec0b44f9d8112010c0554f958b7e2b920b4c05b008a05a403e4f8398de311c05688010c42189c2bb8c530cd2199c3088c4b0bd62cbc2058c44815b20047c786210c4e15dc6378c53059a19a433384091f063cb478180ad175630a462380df08ce3e4c5c684231f393e4e01b8f5900da094c35380150d121cfc1f540ad83ae200c7c18f2d0812200431086270aee31bc62982cd1f2a02b47c9849b1f560a847d6c9ed0b7e27ba7d5cf8f17522ecc5c08f8508ce3d62056c0e501be02b45c04f959f1603b406f8bb69f07102440086210c4e15dc0eb880318a631bc7ca8fa11f063d447c54f83888a0b343328fa91f0603a40728b87170a2e5c10685a116c13ea62318467190d3e0e7c78f831f52321a7c1cfab1f0a1be47ac8697172e1d1c7c14fab986a3ea62d08ae49f4f1d2434cc0b90d321b227acc6f10df21a2434b86a70e8e3d627d0c8011f3e3e3c31086270aee31bc62982cd1852311c5c6846701ca3e842228c49079e0fac39f87470d121a5c35386f900da001c1294fa58dea07043488fa38d8602e27d0c6690cce3e763088f9c9f3f02241728297055e09f27cecf8d18953e6e05c86bf0d861a2434886a70e863d667ac806c9f2b200431086270aee31bc62986690cce108c3088f9515cd3e663d187429f2f0abc14b4f958bd6109c64d4f938812108c7c54f918df21d943a34f8b810a3e3c31086270aee0b3433486670c223e2c7c88f850dea1a443618ae70bd632245f88c9908ce070405c4f919f1a30da7c7c05500ae30ca7c5c2cd1f163e362f58ae69f17199461b8c891f0a119c37c86970e8e0fac1f683cf095a32447c4c4750a213e1e1298c81841e0a6a056c0ad059a32046168f85842a094a640c0ed016202b437c86970e8e319420483eb0796108c6404f83879e0faa7c0c4c10809)) (q (ReplayFast.packedGroup 6 0x3f767ee8be69da33b441a24fdd900619ac31486210cce0efc1b88aa31fb7295c7ecc38b18c53f5e18385e90bb93f562f485de8d2f2f9c14e8f030d2e314a7e9c63b09ee19f27e8cc7508c631f27e5c08b1f953f3e7b98fcd83a60e827e5c299052e00b40688edc9f9318c47c94fc78392068a7e2cf4b078d064e0878192900707444014fc1811619947e04fc38116199401b8bb11f83043c0d281909ee70bb416f800a8e4b170c637469783a6200c33586290c42199c178800b05da0e841ce837304c60f1c2ef81a30e4a09b434b4f4b81e23d2a79ec2ed08e217dc2f14ee597c616845f74e7d817e03dc77248059cfa2e123c4c6650cce19a473d847d0c2a178a3a9c107015902c6178866b0cce002c1768f3d1e060c04178800b05da3ba433586290c42199c334835506e6075c1ce83a3078e02c423d85e70bc6155c142827f0c2a03dc0b680470f1102c64018f531ea23e3c40280d90162037c0768f731f8211dc238847d186e2fc464c8c9119123bfc1e784e10df21d943a984309f83189c31085e70bc616142b94f739756312c0448f5d88e2035a7a8c2c7059230a2402cf8f10060bfc38787a30dea20147a88eff18593d467c78c2904a2084462782791829201617f870f0f461bd43558f8f1ea60bc4142880504ae3bfc1288543171a311c00385df00da17dc2078c4a900b3e3c5f08c33100a17a42f1845508fa3bec0e08c38900b3d4461b80ff0bee11c440280d69ea3199422c8b23038230e47a7c47d0a190c06178800b05da19ac3338fc107460f1c0e683a106aa098c1b385df0bce17a439285f708f611f413682731ea20c04184870f0f461a3c3668f45058e3d3a7a2c053189a311c7b981c51e893d3e02982ed0bce11f423d8477010a3d3c7ae81c51e2e322c5cd8c25192604141098039079e005a180cf51178e0b1c1808bd517a21c3c5e18b83081e015c3d180390d5601b27e0c39904c63b6a7ddc053189e0b1c5918c9f08ca11845ca8fbb190d3efe232846102e53e760778f9c9ddf02fc0628eee9e9f177c2f385e908aa3d3a7c6cf8d177e06d45e04fbd83662ff40da81b717c6200c5e34f818f661bf234bc6971f022eaa7ddc6651d3e21cc5e880371f73057c0344fb78cca312474f8c469e6b0234172829705360a741078f349f6b21cc01b80969f6702e47bec4fd1dfd21fe3d186f48d2f0a941508c148d231bac344c7a30d5515262d08c34883f1994231846702e730d474f8c32815b014c05c8f5f028d002e4008c6f18a602b42a48173186a199474f8c3308ce2f14029887f059a18a431083731efa0e640e6841307460354172841f1852002c0428ba90172111435f8c370d1217ac385830682e702b46378c53059a200433286290c42015477483731efa0e647738413018e03541728fb31d3e1104010802f07923c5c3488bd1179e2f1c233854b1f0a1be434b874707d61024206817317051a467a986651d3e0e8c02a82cd188231945f3821508ce152c0de825300161bd45d78691088a1b0c63480ed01713ece2a48c669f63152c6464fad81020a9404c4fa581a60e82439c6651d3e21ca799c0e901ca2e1a58ccb170b862c62346c21500aa0a3c37e86ff0d121a3438586f31e660bfa7cfc3451f273b4432b4f8d836e06f45ee4f8b8dfe3d9c1814549815a2f2c40080ad1efa104c06a81cd0a9207147c1c6651e1b14346354549900202b47be841305ca031c310862906e60e641d181cd1dce15246378463010e314c16686651882002c5d781a317ce041c7c18e7b18d613847c580e51e1a2e427c5c21500aa3cd405c829d053e1b0460c868d00961b74055819503013e0e6378801015a3df420982e51882168462986690cce184463485eb15d53e0614f8ba69df30114748441f8cca07142868c38882718a431081cd06e60e82056c80118de02b4209841f18ca3b562a58c2c96cf30d42a58c868827104c2a44b518f6a1ad2591cef9060521fe07680df186e11145d44549900230b2209c1d7100602b42098f831ea619942a48e9f18cd1526637854b042a015462982cd190e15243b9828f0dfa1bfc344868d0e161bcc77f835507320e8c18082ff0bd6037c439cc89088a2eca3b9c5c918dd1526637854b18a619a433382a1176611143088c890bd6151e2e48aea8a8b0d5477f44178cca2f845f7854b1d3e2fb2209cf8303ae200c0568543100231bc33486670cca16842098be10a962fd45f68f7717e6170c20b861116ca13ec2608b50882f016c20b8548882731bc7c181d7015a314c40083870826200c7a985a10a8e30e47bb8c330a8a168426f866b0cd219943b9822d053e0aec4ed454788c6150c02d82cd0cd2199c33281c109c2170c5b2860d0c22166c2a38c330a9311b47c045478cca21cc1e784370e9e1a3436080b901b203940b48b8a882731bc7c185a103ae200c7a980ad18a60e1c2a384130a920a7c26f87738cd2199c33285c316ca18342cc859116ce2d7429b8ed50e9739943b8469b99123ddc64c4549842a01542d082cd051e1bf437f86890d1a1c2c3798eff06aa0e641d185c30601104e0568c6f0a96151c2a48f830b42118c0eb88031ea6314c33486670cca070427085c316ca183430885990b22166c2408b6716ba2c8c7c580e50826276c43f8b9088270a7c29b87730d361d2c2094f8b842a3cd414f8e6e9f07) (q (ReplayFast.packedGroup 6 0x1cfc3d986a71fe640440e4805120162ff47dcc0e31f71408e16c8c50a01730743a187a30d8607240d9808520453eee2d08edb1821048660e87430f461b0c7f981c903a606cc6208121010a408c60d412183a640447f98c41183a1d0c3d186c30e7e1ecc35386b306aa05ec0d181c903aa200c0d980d301a2032c03086670cd20864133826904da048463380870b4231bc2f185690bd2185424090231806402c62a80e305163eea811c05105a2300407180b89e833fcc33386690bd218342b48c4718ae301c63982d101ca307e1d283068243075440180d301a2199431386211d3e131c2b685e30cce19a430a86210cc6013406980c50cd619943138441088a126c01782bf0a720644125812109a9307680890231e8230741368c6c983b034c062805100c219946108e9f0882307c1e484b3183a0fa27a0d01100a2074c1aa90231e6e3fcc7a08c409e6f034c06880cb018a199463a8e9f088231cc01883c909663cdc1334f41810a40440e481b305a23d0460050239fe605ec0d19023204b1684620502386aa40440289023204a150c7bd8c6f0ad23192812c0d301a2032c13385e70432309a811c0871fe640440e481d30366034c06890250bce021c7f980510a863dec2b48c73180e408c623502598fa3044628902385a23d0280cc40d07d540464018bca9fbb32045ec4f398a2e124a640c0d301a215642f340b3839207540e988030366034402880b31fba2f045e68bd701c60b548068f39202202e436187a30dea03440628eff04a232045e34f399006074c7ee8bcd05aa07245e080e3016618a4310824d06ee0144335866707862f241d288151e713f760e4806120323f74804c0e31e662ffa7eec0b3039207540d980c500a2199480482d5203a057c6068fc1021e2e940c88081032a408437c87651fb9408606880c51dfe09446408bfca03b01447b787650df2094400880071e21406605981c903aa06cc06880c500a2402416a901d203230340af8f6f0eca1be477f8251203f32046264f6f80a21abc3688f6ea03b072407180db1f822e9280cd00905aa02cc0d980d301a2014480c878b0d8a1bdc1288257001a150c05c85e7203711a47765019a01202cc80c84f3203513f627e8256a037072406980d10cee304480b85e2a03302cc40181d30c52188412683772029402605981d3039207540d980c500a219947e18c0318f2038c0af80690d4e1aac3d987a30d961bac0a08145020a13dc8045017981e17e460850158cca293a809cc091d3e301a279c6ed0d9e06cc06280510cca057c0a08145020a13cc804c191032a07da059c0b30392074c40180510cd6199c5e08bcd01c60b5480983c320120e9440f8f39900607245e081d3179a0e940ea8bd7201a06cc06880b90d7e1ecc38583070bd23ce2809c80303aa2f5c80681d3179a0b540e48bc101c606cc06880c500a2199480880b90d7e1ecc3598fc1174200dc0878191032a025a78dcf1b0d7d40460428081178e403e7fd8ba0a01b1994230846517a63a7c5e840b38392074c06880c500a219941ac8fc31806038c0af80690d4e1aa43d987b50d7e1ad480580b305920b3c62a8c431f963fec14d829d176200b404a81950321402e0e981c91806038c0ea8c790366031402886651f82043c5d881910102065405c846108b611947da8c74a01331541ac8bc8a00f0b7c7e6500590962a8a791c01701723c8c34547058eca1c1260bcc17187e3ca60468f28a00704347ff4fef84363fba800c0d509453ffe02d81d9097a055239cc7a30e713ff610d82be8e931ca43a44ffb81120ab414b4ff988aa107c61e82e11fef17e42f14fab9f5602e2792c0b91e4a05fa740c0b91d0212327fac0b909263a0674086be9f8f038c06d8bfb1f8e2ea27f9c08d05c53fc67e783ac975f06540cb8433175d3fbe04682ab05313fb634881f48e4b189c31087249fd7014406d8fea97f3038c06d8bff17f210cc5d24feb812a01ac7f4c6890d6d3f9e08381409fcb074c7f1c2df07393f86042828c9fbb1b1c35d80b908b611842328fb518113d9602880e3036e07d40a08f650dd53f6e3ae87290d793f6638287650d7510ce04480f3056610ca7e7c7a90e591a6634c875c85c70884171829a9e771c1400b87650d293ce640180d303aa178c78bcbd70cee2f6a76dc5ff0bc51ea63d587a89d371b1c05c469797d2200c5e641a38d2e068c7ee4e978b0a185237ec29b18851a3637e8e9705fd0c0602a8eff04a232045f141a38d2e068c7b9800b1e2e2f941808be100aa0b243468399073a3b6c1aa80d3039a150c2f18bdd04ae17a40748e9a8d1b1a5c0d18f1717ca0c045f082c900aa02c4796808900163dcc335866707463ba479d83c7039a0e8406b835508ee11c45f78bf1010e03b434682ff17c61c3c14d87a3041e1bd4128430181623cb40448f731e720c0278bcf730c52188404588031f9e3c5c016837305360c046294697834618a431089b9062e0c2c551869717ce200c1b88fda8e4b15bc2b9847b0bc51a5e1ce81d317cd068e31486210d2e068c7b98be710063f3c0e9839d06e60c941318aeb15ca177c39241a38d2e068c5f3484b8716295a423c26906dd068e314862110060dc452b81a31fb22a8a0d1c84710961994566866b0cce19a41e08311064607240d180d715ae13d46358fdf88de11d422746978d2e) (ReplayFast.packedGroup 6 0x14407280b90d7e1b0c3d987a30e161bd418382530bd216f42a18b189edf0b2406980d10bce178c2a185e904a63cce74c83069e33034409a8121082630025d7c29b17f9018e0908135016603445d78f1300c62fa42098bdc9e27073c0ed8c0280c7034409a8121175e3c641d1806318c52fe6200840900d91e763db86958f3a187a031cc2d024204d406980d108260e641aa806305920b3c16b8bff17fa3044781831b0bc5018e02881071e2630242708461010606cc06980cb00c2408437c87650d8e1a5436886e301723f9c0a381811e66039c03184ad096606546058c0717f2105410883ff0792005a789c1b301a6034406286651d3e1104603803109660a6c0a38bfd0d9e0b3c7898efe9e3331e42098c0c975f30b40908135016618a4310838706ee1b2c3938c6b10970d6416a81cf020e06cc02886650a0e12b40a386cf0f161bdc810472797e6073c5ee46cb86b2405427a8a5083bb0e2c80a41418cca2a6a090c12103ba30b4333814106aa0e6433581df078e076c0af80e3016606cc06980cb00a22f9c6358083020e1c9c60c803904220e4435386ab0f661e8c34386cb0dd6005c0a181fb079212b4259851718ca31a420a83fe8e4f02cc5f3808302be038c0d980511fde2ebc62081f51e320b3c37680b90f16116c23084650d723ed4633439180a2212a0eec12102be038c05981b300a23dbc0ee8f1b07222fa462a81071fce3d943658195032e1ecc7888bb10d4e01ac219803918350e460d98f6f03ba057c07182d5203907767b781df026a02cc0ee812102be038c0d980d100a22f8461781071fce3efc7b286cd175206543d187271dde3f1c61482d107213dbe7b78c2c9f8f0a740288ffb055e30ac60982cb00720bfc0348fc38d121c3a7dfc0b317c2057c0d980511eeb065c279c107010613cc0bf4f6f86b2318a090c3a302420d541cc8c2d06b23c4437e8f6f01662fa4083808302be038c06980c500a2199403586a70f661a1c00b83c9088231d41e68c709edf00ec63846fd81a2031410782150df93c460ef8135016607743328c71081a31cc25c850690cb038c028806e89e7199436f87a30d9a050c145c4ad0a0d04860af80e3026a02cc0d98051024205045f080831fce1b2c36787b30f161a9c362828b017213cc609884b807201a2279c0e3017e03140288069006a00dc5d48433015630ac1578f50883f00dc432428b81a6034433286290c4e188420f8fb9187a30e42f381db06ee30bc80a83a5109610b46158c351ff23a7c2b9414182be038c05981b31e3605045f284f317be3fbc1458be289e7057c07180b30366034c0688051042240747b782d70eca2fdc37c8f10828306cc78d814102be038c0288fe70d961ecc35384f3175a00dc0344f1b82be038c164901c89e701440af81b31fce1b3c3c586f70d961ecc35380e301a60344279901d00d20b5c00380390d6a3c4612a85430bcd21960cb80948d6b31447f78c2689e7057c0d980e305170b3c80e4121824219ac0ef80b303620506028815f036605047f386cb0f661a9c367878b0dee057c07181b301a60344028901d00d20b2416782d7000e00e460b82551ff6150c2f38c508283057c07180b30366034480e82c9059e2f947fd8be2824302cc0ca815f036601445f08083020e3f9c36687a30dbe05fa059c1b301a6034406286650c52188440181d303aa07240599011024205041bb8fc7185e30e45fd8fbf201630a47e5829b053a00b401881910882065461a808705160e9480a8c2b09e63fec3c58ba90d720252145c15f1f7e3f1c0fa86ed0f161ae47e080951751050680881c903aa200c06980d11fe6409c1458c1d02810a2e3328621010a02040438bfd175631247db8e9f088a12cc2638c4b0a2e21920a0d0271fe6048480881c903aa074c40181b300a205046218bfd01c6057c35a80b90d860a2c3d180051ee91ad67f98bfd01a6034431082d90596314461f85e70bc617fc2b48c4b098e3c6c623428ba02207247f98bfd02be038c35a4141a02207240a0814582be30020a0c28b024240440e981b300a205140028fc302820b447b441458516048480881b3018a0144332814503220414788428b839201840718f3301b60a2c5ff4145839201840a2900903a605147dd81b31deb014477a4fbb85a20b1c62a4145a04e40440e481d503a6200c0d980d301a20144310814505161ad405c82d105a6300c63e85e70bc617fc2b48c77098e31cc78dc51709662aea35ac0511e350a2e0bd81a30392034c06880e301ce302c5d284451f7630220a2c19502f6068c0d9805101b605141458ef4828b036c81381212022074c0d980d30196014404a8feb0d6e1ad420487a30f6a1b343608145017212b425982d105a631cc63e85690809409e0ea8c6a824307540908c6a8dd315a42f343898b42324a090d011016607240e981b301a6034406280510cca04847e38c2f17f6057c7dc8fbf201630a47e5829b053a00b401881910882065461a808707121ed435a809517523fec61583a505963bea1c4c6c10dd202e41c481f4a01702cc7df8fb9202207245fd815f03a630bc7e381b300a202141688ef49f7f00dc7e08ba89f7319947df412181a603440908c1d88d2119477685e70ad232046464121a02207240e98051183a1cfc3d986a7024200e48058fb91805402e0908039183a)))) (q (q (ReplayFast.packedGroup 6 0x1afc05c46cb8d9607646354c1d80c632046364727888a31d2365c15f17951a5e1d289aa8243018c06980d1183a17a405980631fe63d4c0d980510cce19a409088010c1a1a647f9826d0d2d048605980631fe63d4c0d9805102421a6405c86bf0f661c2c60f8c628d333eec1658c428d2f02e459186bf0f661c2c60f8c43053e306a0cccef70171048603181d703be3fcc3358667078e0e641aa8121058e3102090c0b300c63fcc7a981b300a202e436187a30d9a3f740af8fe717cd018e05981b301a6034402886cb0242075c0e581990bc617a4782806317c22fec6178c391f72020c07180b90d7e1ecc3858697183e30aa34bc06303321c9c61d40639e0a034c06881990bce150c09081cb0d9602cc062805100c61a5c5f98c0d0106038c7b88fb518ba0e947b7820f042a1a627dac0d301a2178c2f386650c4e188439385ff0ae6326474f845719253dc60d980b90d861e8c37a80d1018a2f3c7c2901e8d330a6c62646979e0a034c06881990bce150c09081cb016606cc06280510cca1a5c5ee80e30d322fd414d8031041e11045e7808717dd2fd67a98be3175f08545e746998cca11842328f708d2f3c1406980d10332179c2a185e30242072c0d980510cca020c34b8699175e2f3c230846520252ebe07280e717fe17fc605469981a203141078215175d1a5e071808300c63c1406980d10332178c2f481b300a21a5c5fa869901720e9477bcef7060d2fd606980d10bce031423084650dfa0e947b7820f042a0a6c7db46fd98be155c62b4699816606645fa80830242072c2dd80d301a2178c7da8f050366014434c86fc97eb2f943938bf49f6b405c5ff46fd81a603440cc85e30bd2179c34b8c5f0aae17dc62b8c5b0a2e103c249469781a603442f185e70cca189c31087270bfe15cc64d8e9f0a2e32542708ac680c73c1406980d10332179c2a181210396075c36580630366014434b8c030dfa31e404180e3179e3de6332846108ca31d47b6ce9f18e53c1606980d10332178c09081d7018a3db416a82c9059e310c7828c549edb034c06881990bc604840eb80c5185e0b441658c2918563c1618d8296833304840eb819917d72fac16b82d9185d2fae61e82d518f906660cc8c6e88270c941e141999e0a1b2c33281991872104c2318467083f3de464944138826313410a80b317e6020c0d980d3018a014433280b90d821b0c3da87a30dfe1d0c14985a119263a7c2208c8b0792152c20bd0191905104e0598bf3010606cc06980d1019603140288665053600c4107821b08823094649803908c62f3c05c85430a961afc64587b317f10666782812103ae105c0cc841f08262fac0eb86770df92fae23481b300a2020c05c86bf0f661c2c0eb8bcf0cee03440628c4318aa0a5c14e85c306052c662708c58883f04840eb80b30cee2fa20ccc6670cd604840eb81cb082e0f0c23480b3036602140cc8be117d22f745f28215074a2c6220bc4691e0a02cc0d980d3018a0144332841f03462f847b68f5317c63b9405c85a11d3e1104361841717da0f243d18beb0e8640627b6c0b30366034c06880cb018a014414d8ffb0062083c5d18081006e02e45e786bf0a86152c3d98bed17f31a9c5fc441f8242072c0eb841f0cee300a20fc4691e0a06cc02880830172066435f87b30d6604840eb8677010603440628c43052e3fec14e841f1761104e33b8c2e833311a478281b300a2020c05c86c30f461bd43a186c10f6a1d3c36e86bf0f661acc09081cb03ae034c062866503323a7c22083c9082612042228f6d1ff23fdc5d981971f693fe60418c31175200ec0cb80969fef01442a58f849edb01445fd8c07180a152c80c4413818a034c332812103ae072c23481b300a2020c05c86c10f6a1b743a7819908820f2474f86c30f461d0c2098bfb1816301c2078f6c882704840e5866503ae11a40d98051010602e436087b50dba1d3c0cc8e9f0d7e1ecc3aa867718ee31cc28b840f0919066604184690366104c33b8c7509c216840cc44138cca104a78cc5a115993c1609081cb0d9602cc068866501c6039406d80e717ba30346088bff174a302c7fd844517fa104e60485a109c22b32090c6cb00c602cc0d980d1018a01445df8bc517ae020c090900d08262f1c14d80311e0a2f6c16b8f19179e039406d900f17913c6606980cb0a86152c5e88bd908361002782c06301662efc3658bd7018a034c0688413178e2f1414b900d0242020c0d980510bce178c2a18735179e0b2418d8bc8979f3c14129441380c61b2c5eb900d178a04840598bbf010606cc06980d100a20b3c2098bdb0bce178c2a182530df21d9436380b90e6b03940738bc90bfe2f52209c063178a0b3c3658bd7201a02cc5df808303660344028873517a613842d08677179a104c5e080e301721b043da86dd0e9e066621b80130332060239ac0d3018a01443328e9f08822f441e4854b179e00ec20683eb0e7e1ecc39a83da8e4f034c0688ff68d97018c0ec8bca82430344062820f042a0a6c5e340638c52188409a8121185a018c78c838706ee1c9c3658c6a9f8f19dc628484b8cca118c23390128e4f0d6442587269e673ccc12b472785aa02cc06980d1018a1c9c18086f10f661c2c33b8bf70bc617a47e38be501ca0c1a7e3c0d301a2178c05985f917e93c6678c8c629f7f16846214b1985ae) (ReplayFast.packedGroup 6 0x9406b4f7f853e02c27a3cc990106115c7a38c4d059e3eca7a3cc9908ae020c04682971e6a0c5c62e4f3b893e035a788c0f5058531f604682e7053600c4332847708812f962f381218a862f3a059c4710c4e188404682e305ce178c2f385f70ae502be05c80391efd018e06880d30166048407280db01ce018c5f28ba317e2111476d8f4680c7048407380db01ca018c06980d10cca3cec0e780af10e631f47858f111fd6324c78c8ca09fd73c4463e812101b6039c05788731e7607343328acd203e19dc7f5501f98fa199480f9021957213dc563501f836602cc0318ff31ea631f479d81cb01a2034c09080e501ce02bc78590150dbe1e8c3668bdb020e327464780510cca12b40a1841500ce2aaa80ec60718f53c4606880d300c6048407280e7015e3c2c7f98c511e7607347888c429e17178c3748c570bfe322263ec0af01a6048407280db01ce21cc63e8c91190e316405f84150946181c64a4c7d815e3cec0e784e11916048407381cf1932039462e80d3017e105425187358c0e327a057cf3b039e07340e5812101ce036c0318ff30cca18841ef84c70e6a02bc7e38c7d159a2ae480c85a11e162c6280ccca109662f6a63ec62107be131c3328c79179a31f463b8bb1096611147f58b3c9f8f310c393cfc7189902be39a8f3b039e073409080e701b603943938f0b163213840578c5c9e173c2c33b8c819772111464c4b19992e0a4e33b8c92815f018c7f9812101b6039c79d81cf1632072c64081070e6a02bc0598f53079e138465085a1052609a4612472798f231dc5d884e10e4d32068048ba1088a2f5258ccc4d1756312c270844518911cd679d81cf0c42072c1ef84c70242039c07280d301a219942f18735163240642ff8c8118b940663328c99190312cc55c4b198242039406980d10bc63cec0e780db190217fc5d68c5d088a2c62640c12100c632040738c9a9e7704840718c008527014401c82131e760a4a80acbdb020e0612809cbcd17a6085c78950119fe63102807c4311f6d403674f8c752017168421a43898cee0e22778cc111de20a740c2801105191b2636480b8a0132f5c2708bd29ff332842708eea9e0b3c1416882d318e61ba463e4f059fe6310c62386e91e093fde3d1868e9fbb3c147ee4eeb8cca3baa7fac66518e631e474f84e118e93fae2d08c749fbb310c1698c7c9ddb3bb46384f179ea606140838f169f6b034c05f80c50cca19a405580210882112a7d4c2710c153e6e05c8f7f8d7e1ecc353806c9eeb01440af81428243018c0908f7184e231b2779c0511de53dbe2598bd29e8f018c7f980b31dcb068c7728bf69e6f2ed45de84e11e27168421b4f0585a2408a779c0b91ddb1afc3d986a700a2307601d840d00d9303e28b8ff4980b1ecc3aa848e882f1684782421785a2004c00a8185085e0a4a090cc530166018c7f98f530366034c06880c500a219943338669042e179c2f18c810a8615a42f486150902105c16581210396073c60280b90d861e8c3a18c0f193e2f647bd84b3192a0fbc1e48440981f02cc0318ff31ea60b2c0d9805101721b043da86dd17da322c6238bd1020e061459184e1054221cc6434c05991a119464f4121842e018c6408121181d212e0288f9a882f085c0318c810242303c10b80631902073463d4217824202cc0318ff31ea606cc02888010d32307410b80631fe6200434c812101663d4c0d980510cd6199c637884b017230143618bfd07861e8c55187430b42105a425c463109530160e78c6f0cee31aa10bc0631fe6200434c812101663d4c0d980d3018a0144332821717ee30440e581cf17b632840838eed01721b0436187b50f461b743a1818509c2325c74f8441191e0f2425983e9081a321210bc0510166018c09088011fe61a647798f530366085c79b85a1109602e436187a30e86105e42580d3018a014433286770b92105c0e78c091d3e110460383c907d61034602441781a60314028866519263a7c2208c8b0792105a425c665109611a478942179ea6068c10b8f3797fa3c460e786758cee313210bc1b30cca19d433b8f11042e1bfc3da86c10172212c789c467039e107a148ce9f1925085e333866905260a4410b821305f22bac30685990b222bb47378ade9e231994782c4df15993bce7f98f53036630767898c0317d231f46218c7903963de45e680b9020e1b043da874f1efe06cc7bc80b90d861e8c3a1866518ea3cdc74f835518e613ce25980ac8243018c06980d10242178c40084f30242018c06980d10bc62004333866b03be0f0c60e8f051fe61a640598f530366014433286691e8e3c4434b8a9b15460afc77d8ef3085a32742228c969e2302cc0318ff31ea606cc0288f109e8f02cc0318ff31ea606cc0288c7d1e23171c77d4f0585f22a8c06980d10bc6307e2df8c6e983b199c33581df00c6034c06881210bc620041e18aa509e70e94631412183be018c7f9866b0cce19a40908c1d100218341e1869909e609b415d4bc382be3f9a365cfa9191e117c64b44f38d9617a405980631fe63d4c5e18f0509e6076401b8c1f05421a5c5f48bcd1e22065c7f54c1f816607640318ff3036601445f18f75178d2f0e028803900d21aac3d1870f0606307c14f8c4289e7018c05981b3017e014478281d91ede2f0c5ef8ba71e8e13ca7b7c26d00c53c161368c249def)) (q (ReplayFast.packedGroup 6 0x199c33485a11f7a2b942e18fa915d53ef62078ab30c4e18842c5856c9dab13740be847518ce137423e862108f2189c2bb8c6f0b423b54572417d89ba11f435a817d1f7a3fcc4008c429f7b137423e846f0cce19a40be861118de11e431386210aee3e542a5854718553e567ca8ae69f2f0b3416b8c2a82fb404435a84dd08fa31bc23a847908de115406a80c90106018c02886270c4215dc841908502fa3fec6218c291e420b5c7cb8fbd1f4d05f635a8bb102fa3c840da8ba4a10b19a4048844ea10731245b38c75052e3e541ce831f15cd05f626e847d18de11d422a8bab17520b5c0be508186b241fe2d08a56a0fb11bc23c8c888d6b137403186650d6a143283dc05d05ba035a35ac4dd08ea1ad283cc665176e39ec5d25041992232742d0904097ff19945ff8e7b18b541de33290751cf62ff47fd8ba4a0eb2edc7fd8c4aa0e731447fd8bbca0cb189c31090648d6b1ad407384dd08de137c648504187be189c3109041186d1ad626e80630cca2e9c35a505b85d6416c2f150718822123281dc08f0cca1104012866905ba3ecc81d80d6a0df320c25e8bd08dd30bac37446b589ba415435a506d874a2a8a831c6270c420b842f185e720ae418a82ac66500c6115428646b589ba018c33286b509be41546434f4185d6178c2f38c8d0ab21e247a0506b8cca018c5d785110972323a646c2dd0dd2178c2fc8c8ca06b1a6c5ea4f4f80a20482641c1bf0106320a5f2c05117c92ebe23c847d191d1ad626e80630cca143435a82d1010606fc02880b91e9e137c5d786bf0f661d5426e846f1922103c81a8c5920d317ac247506780a200240364baf9e9e0f7c35a82d1010606fc02884df186a2d9c5d7505b8bce156430a4f4f89ba018c332905b1e9e325a832c2e10bc6179c831c5f90ae5416e35a82d1010606fc02880b90d861e8c3a186c10f6a1bfc36e84dd042e416c03186650a1a4186237847d1939416e028866520b51ad626e905f0d69258e1d28962a0bf19940318ba788ea143235ac4dd00c6411c35a90570d951ad635a82d9037e1374041806300a2199405c86c30f461d0c5d38ff31892417482a8c46a0bb3fcc0288665079e41142378c4b20b7103c82cc28b07d1411603186650a1939e67f98271189d2e9e35a82d9010606fc26e80630cca414c5d38c3109be321c7bb84791cf22f4a618c0630cca41546194ba7811a0b6404181bf00a202e436187a30dea1d0c35f87b30d4e018c1ef8ba7186a2d9c1298257041e0054003835506b20a6c1f7806917a603342569044974f020c02880b900c619945d38c3101aa1432618c08d0d7e1ecc35380510536086c609803900da10346184ba7879e023402880b90d861e8c3a180630cca152c1f784ad0a22035414d820f179d05f6046808300a202e426e806305b63fbc7fd829705360a74107817d174e415e332905588f2308625c8510974f1afc3d986b3010640e45d9417d8106014405c86c10f6a1a2c35f87b30d662e9c01c884b186a2ea41e7817c909701444254ba78d821ed434586bf0f661acc041805118422e9c1e7803702fb05f404a505385b2020c0df805101721b0c3d1874300c619946248c291f2e311c7bb84791cf22f1a7cbc06300a219941e7854b07de40bc2568c4b08de144235ac4dd208e0e1c03186290c42314464b808d05c630f435a86cb085a3ddc1bb8bdb06b2295a35acc51011a0b8c61e838717d606fc041806300a2199405c86bf0d861ecc3d186a70e861ad46478f7708f22f6c73cc511020e0d6425680ac8d6b018c33283cf0d6a103c73c8c9c8d6b023403180510cca0fa403684ad006e00e42888bbd184e03547cb43918d861e8c37a86bf0f661a9c628808d05c630f41c38beb00c6014435a82db04220e4414d825102ba008c016835506b2054c5ed50518bce1564627504fa09a321c623845701663222826c3df08be116462480b31921412e16582d518554126333866905ce178c2f385571e2218527c3c0511866311c04682e71f0d411e33280631e9d320e08383590159137626e8c6a99030854425c54b179d21064258083037e2102425c0db01ce3202420cca105a6320c3328e9f1916119c02880b90d7e1ecc359884118ba212c2a38c99088a40f45dc45478cce19a424085eb0c22151a420c6651d3e320c6508c8b08ce0b4c02880b90d7e1ecc35386c30f461d0c37a884104e2327a420cca105a6322c233806300a2189c3108c390aee08542a5825910820fac1f6835506b200242568bd700d641160ae81589907199474f8c8b081a320a821cc391942189c3108c8b208315dc81fc54b15c93fee16d8ffa82fb05f400b503d854240e27d9c08f0cca3eca81dc0f308a53ece23581011f66110260ec051191e30746425039806e02625fcc051011a0b8c14d8c35004600c4107821b05ae308405c80390d7e2f3c3d9854317f22d9a81bc0511dfd40d61388c94a047023c23b86650882009481185e2a067137426f8c929d330c1c74c8efea05f115c02883cf205d40c6028902f881e0faa816ceff0de23d64815c7b30a861c2c7f585de984b0144171829b1872086c16a80af18492eb607280db175940a628b883aa04f3ba418a4f11811a0a6c0118f108d2f2ed415f82a10d2d408e0478f3a9e2319ac334808d052e0a6c06b821b1e21407e256815d02a93fae2f483069f67) (q (ReplayFast.packedGroup 6 0x11d46398c6f18ea152c1e790a1205d212e3a084378f6a1d3a090c02500c6048422a845908ba115c8318eea824300940318665024214448318beb097210da220c08d05b6035a21bc66500c614442569063010606fc02880b90d861e8c3a1843520de30ca21ac051081e4292090c1bf004a020c028847908fa11d45f580b90d861e8c3a1812118663ea461a4121810606fc02880b90d821ed43a786bf0f661acc23a847901aa03240be8121081e2ebc64384350862168400484408243020c0df805101721b043da874f0d7e1ecc353862108fa189c23c857708ea033c0be8121190e419c2184121810606fc02880b90d861e8c3a186c10f6a1b7435f87b30d4e05f40318665030a2b2c0828013000a041c2a583e900d6407c5ed402582fa020c0288665004a10dc5fc884b18f230bc63981c100be3a7c63a8c9517d602e435f86c10f661ed4353874f08620f2400a90670812048264ac2e12146178a5fcc66508b6115c20f484b886e00944258beb176642bc3328e9f010606fc02880b90d821ed43a7817d17f2325478b90b3037e020c0be86c10f6a1b740c2810500be018c856901502de13040aa4f178d821ed43a7817d0106426a64ac40900be020c0df805107920054090c12108012fe63328e9f0d821ed43a7817d01063c5c5fc90b318dd2fe63328e9f0d821ed43a781bf02fa020c1c8900f05b610c45fc484b8cca419417085e30bce3a7c2fc8543109630ec0df817d0106014416a80b90d821ed43a78431192942de02880b90d7e1ecc353806d000e2f3a425c84b187542d6046829706430c8406b500b81fa0812425c015037e020c02882d5179d10de012817d0106014433280c901aa11544258c7918e6070474f847b18ea2fac63780b90d7e1b043d987b50d661d3c2188009086e30968058c42886f3fec14b84371761212e22a802502fa020c0288665037e212c5f580b90d821ed43a78bb31d3e41e4612909b21673c4c149509b890219a4218909b1f6d3096012805102fa212c22a8083037e2fac05c90791766018c8578c2508121b0c3d186f5019e0f2400a90b3095a100c2a18252a1671154641867717ae130484c50798d821ed437f86dd037e020c7758391042e41e2857cc39214f19dc61e4c258cca3a7c36087b50e9e3c5c83c8677037e115406a80c902fa020c61250798d821ed43a7845502fa020c2188eea984b30946498f1318993c5e35f87b30d4e419a5d9cc8b0cee323a425c1bf08aa0354064808308ee11ec6438c3305aa02e435f86c10f661ed435986dd0dfe1d3c2188009042e11066238ffb052e2ecc21bc29d013100960be808300a21994313862107be1164207884b20ca2fac2bb802518f230bc63781c10a9602e45b086bf0d8616fc3d987a30eaa1d0c24984f7214900961ef884b20ca2fac207845902fa020c0bd806300a219943148621037e02e436086c30f6a1e8c36e8743214a12b421b80fd214e023c2208025005e035c16d90791e2d429e36187a30e861b043da874f07be11640be8083214e40c4857843116cd42c66148ffb175142be22c817d214e1b043da874f010610c464b50a7879e2c6221bc05108b2103c1ef90650d861e8c3a190a50d821ed43a786dd0d7e1ecc3aa86a7037e188431385770cca42b421b808f08820f2424785c3206110de207845907be05f404190a720622d9c2a5843718722fec2de8f38a15b05f43328ca121573044854c517158d429e0be808300a219940048013079e0f940358181181207ac5aa50a587be0fa41f683c9079e421c5b38c969097103c22c83df02fa020c02886650c4e18844258c79185e07048528c6f17d615dc2a580b916c21afc36185bf0f661e8c3aa8743092613dc1f650a581aa11640be808308ee31d41e790a1205e150c2ef90a38bf231ea850c741212f1ed43a7843097b32ec47fd8c429097103c22c808300a206fc5ec8beb01724284256884b019e018c84b484b810606fc02880b90d821ed436e80d5019205f40bd8f172032309414d84b3041e212c5e250a18d861e8c3a186c10f6a1b740df840f08b205f4041805109bb13741f4509f8c5218841b78158a13b014436086c30f6a1e8c36e87430d6a0fa25ecc477037e1164240808300a219a45ec80b905a20b54614909b9ff6113a5ecc0d5081e116403180510d821b0c3da87a30dba1d0c35a83e9206212b42a185df0bf2426464f84b317b1426606790978c521884086907986de056a35ac1bf02fa020c26ec013030905f603184dd0d6a05f406c80e301ca036c073908d17fe41e416f8f210112302c2379082a12b041c7ba4fa198de0bb4031839d0cca19ac3338fa08ea712e46238bd105a61d4a849c6e918c93d7e33285110c52188416f83a1097a0dca799c0b91ebe050a37ec06300a2199c33482ed073a0e842f185e707460d542f486150a86155c37e8f3318654246031906282fb1374332806302fa1432846c6652119423e3138621058a178c2f385730bee30dc1648c5aa11b31dc73d8c029f1b05ec0da8f8d1806422e1b383a0a113199473d8f2118ed421e3329085811e1102841cee901ad3b563aa848c82fb137423c8c6509ba11bc63486b509ba11f423a817d1daa200426f8c74a0b33e542e18aea9f7b1b0c3d187431f53103c0288665079e41620bec4dd08ea319c76a84dd08fa31bc0be847908de) (ReplayFast.packedGroup 6 0x21c4818902490e30a2c646802489bb0a2c0128ff302fa020c0318051081e3bb44388fdd01721b043da874f09ba310c6378f13207631d226ec6c30f461d0c36087b50e9e1b740128ff302fa020c03180510cca210428884ad09b921060be8083194231344208f13192521c620783df004a0b742f185f910e13bb60128ff3010601447b18fdd01723bb4818c28b004a0b7402e817d00c619947f384f10cee42b280bc089011e113a7b1c02505ba0a2c2f185f91ec53f9e07e883301ad3d8e20783df10e312040be80610cca10a4555428b804a0b747f9806310e20e1c79083a11f1a0d541b3828b17ca05146374bcb97a22f0c60346b580a21ad460641458106014462082d301721b0c3d186cd179605147f34be588f63192145c871004a018c16e83a106ce0d541c38f211f1a3fcc04180510cca103c8188c6f1ec631ac23a8be505a602e436187a30e861b341458f7a9e270f3c7894f7b87d2004c1e7814717a53d8e20783df02fa020c028862109e2405c26382d301721b0c3d187431ec619947bd503188fa31ac438802500c60b741d083670c420f7c23e84c702fa407a810cb5709ee2cf280fc6652041405e31083df098e19945fe8bc70a2e12cc59b4871a02e21c40df8c1f08f231ca438d017004a3fcc4388fdd02fa020c028866501721b043da874f203e4096621900d98e64034637501f804a3fcc4388fdd0106014405c9017090205f433286670cd241e433b901f159a16842df85c9159e2b2c305855d191611d4643501f989a11e46235017a02e06fc631501d879e10c280bc0251fe621c4807cfdd1fa3020c02880b90d821ed436e86bf0f661a9c2078fbf82fa0614002806c9f533fcc62684750d861e8c3a18ff320ba31227bdcb3d0b920fb2779c0831de619dc6424871804a3fcc0be808300a211f423b847b183e21c46398c47190e0b447afc0b90d821ed436e86ff0e9e085a60fc1bf038231e2438c08300a221c405c8be505a2318a5f2d011004921c6207847708fa009416e86bf03361ecc2a187550bbe17a42498c6b081e318c27b909c8d6b2f0c5eb419b8d861e8c3a186c10f6a1b7481790310d6a31d2012c0630c52188401282df07420dcc0cd845510e2307c8328f7717c9307e16f8c6f2036119c231869b1f661b2c7bb8c9290e3115422c8f5f17f1066e01282df00c63ba40be86650336307c4388c3702023ecc64a80d7186a31bc04688770b4230a2438c02502fa066c60f8f6d18de0b7c0318ee90cca21c46328c691d3e040463380d7011a409443b4f6d992a31a2438cc1f0336009416f80631dd205f433286270c420f7c8328c6f0aee152c63488710202035a60fc19b004a0b7c031839d1e4205f43328f5f1eda2fec61c851716ae21ac81385e3183e2d627b6cf21184a0b7c031839d1ef63c5e63783250bc5066e0128f2103363c5c0da8c2508de302a78bc19b1e2e31942368c68833700940318f211eda066c0da8c2520ae301a0cdcf6d004a066c6378c2d00c63dec82b8c649ef7300403182df07420d547bd8c6a98033c846004f7b8106014416b817d0cca145c5ab85c909f93db60128f211e2e06d46004f17833631bc6168063004a0b7c1d083550106014416b854b09f9066e238819b18d113f627e80b883370094790847d184a11ec0cd8c64984b07040da8c0c833730b423e819b18d50a461678efe8337009423b80c905be018c1ce808303360b3c6128c67079e0a448174c258a86177c2fc831f052e313a148c17d010642820cdc40f00c60b7c1d0835500a202e435f86c30f661e8c3aa87430dea066c818801504b1066e2dd8f2105be150c2ef90170bd23ce2012c17d0cca00940cd8c770522115464a8fd107223db2148c025033631dc0be808300c60144332829118f2423423781b5192a14445f58391095a02e463986c31eee1e8c5e686cd21290a46012819b18ee04040be808300c6014433281c1052232545f58c6f01721b043da874f072231cc02f8e9f18ea3b6c06b82db18493b6e332808d1f7e21da1c8cc6f185e1994313862107be0e4264ac2e11db50a46012819b18ee30bc0be86650c4e1884236847118e615dc637854b16c216fc80e8b62833700940cd90550cca2f9480d8ca108ce118c1488bb297cb1154332906505c2178c74f85ff19321184648419b83360094822817d0cca189c310846f08f211f4830907d186e0e462bb8f7a833706fc0128083192a2f9485781bf010601440128c9517ca2fac05c817d0cca066c1ef8e9f07223c5c1c48acc9e2f017c03184418cee3264626810108810e460df808300a202e436087b50e9e1bfc36e817d0722085c775419b97d600940be86650c4e18842bb8bb31ef61b043da86ff0dba06fc0be8083193a0e44080821503060a34778829d03363d2c5de4be580c6419417085e300be17fc85a8c3718960b5410a8be4992b009464a8beb1e2e2ecc2368c990cee327278bc6270c420f7c2bb90af02fa199478b8f7b8a962b2a78bc1bf0106014405c86c10f6a1d3c37f86dd02fa32741c8846b18ce085e10b8430992b03540df80250106018c028847708e211ec6488c99186e32241e782d501721b0c3d18743192a3dec1f78bd5193712b484c4c958a86177c090c5f919350096012812108aa116422e845721223baa090c121185e009403186650a1a05f4041847908fa))))) (q (q (q (ReplayFast.packedGroup 6 0x484184c50d183d066e333866920b504862078025010601440908fbb0335048601281211fa2412c1648c2e8517020c028819b81721b043da86dd0d7e1ecc3538fbe8243009462a8c3f18fa0b9c823819b18b902be240802502fa19943338669015e3fcc09088010c220a2c18481bf183e31bc62184750bd6174663a85a116c90c260be8025015e3fcc09088010902199c334861105163f74207808300a202e435f87b30eaa41a4637428b8cca318456681458b7e2b3a090c0af01aa018c23e8121183e422c7ad412188ee11f40578ff301aa103c1ef802502fa018c02886650c4204841d0835506ce131c0a28309058e0a2c55c4309881e020c02880b90d861e8c3a186cd1ef631ac1848f6e851731742598bc8828b0f7c6268c49178e0f3c7a284b30da61d241f4412188ee03542078025010601440a28477015e3fcc012817d010601446218c3f18920b2c05ac3cf051502be20783df090200940be86270c42199c33480af0c2215dc05a8121037e31bc35585eb0ba23152355c66516ca17245b145d180a230ac2e8854b1eb1048601280af0016009405780b50106014405c83df0c42189c2bb84810cce19a4308840f0d56048461c8c3d08ea3ef45b38f948d57009405a8121214e30ba090c083216e152c63740b59f2e31ba057c0d5081e0094031805108fa02bc05a81c1183e30e462e839d07420e8c1aa8121205a3132090c0d501920a6c14b820f053a3cc2057c47d01aa0094041806300a202bc1d08355024230e462e82c901723df43f54121804a048414486ab1ea21cfe1678c2a8d57048403180d5015e0e841aa84770106014405c86c30f461bd4184903718690c26041805101721b0c3d18743081e05f41e783e9095a407a090c0d500c602bc1ce83a308ee0324207802501060144090829b052e00b410d829d0fd621c41648c35182600e403686a70d561ecc3d1873f0e1e40bc18485431fa921c606a80cf004a018c0288c59182e0f3c01c806d0d4e1ecc39f83e9095a12cc5e4816b02a91fae06a80c9081e018c1ce83a302420a5c14e805101721b0c3d186f51df6174603180d507420d540648f43185504860288c3f18520b2405c90b720561afa057c47d01aa103c0be80830cca02bc61c8c7905aa42dc2a185df193e166c55540af88ee0354064840f004a020c02885d102420a6c10d819b185e315460d82c9015d066e20780250106014482580b90d7e066c84e87b30a861d542ef85e909ee124a2e8c47701aa103c012808300a205167dd80b90d7e066c3d985430eaa177c2f4848e82430094041806300a230fc62182cb0172427425684b321322f1a012c17d00c61994178802500ba0b740908455028a17447858c6f08c605ec08080d70b9e21da2e8c14508aa0b741ef845f02f63ecc64a86ca82f740ec648414588aa116422e84571dd61ba481d8c868243009416e8063028a04840df8f8d1e42422460f4121828a009416e8ff300ba0bc40be808302f6018c028866b0cca04846468f21073a0e841d1835506ce17447858c6f10e20b4c05c86c30f461b345e181011f66035c0448877036216843f58c09032e2ed2438c06318962ff45e3810102be041c06b8f650112065c5d545d1810601442e8887105a602e436187a30d9a2f0c2368bca978701446058bc317a932360908145004a0b747f9805d05e205f40318b3d1e163b6c6468f189db731dc63781011f663b6c06b4b3da0fa13744388b3d1de719dc7764b3d98ee11b4639487189ba32742368c8e8ba3312c2368c4689bb11c423d8c888243051401282dd02fa018c09083a106aa0d9c26e8f6d18de2cf42e88f8289bb0484012806305ba0e841b38355028a3fcc0be808300a213746378b3d0ba231ac23784751896324416988708d6b1ad405c45d187be188427884c70ba12cf6090802500c60b741d08367028a3fcc0be808300a22f545e38fb305a62f4c438c0b91e261ad621b86c08ba3020c332810709662cf42e880ac89bb0f7c310847d10e21d4a090c145004a0b747f9817d0106018c028866509ba04847ee80b90d821ed43a786b51de614344204ef3804a0b740a284dd024201740be8063191b1994419867701ae040464e41218bc6325409044dd828a00947f9808300a213743a98fdd0172323463b846f18f1323636087b50e9e05143a980251fe605f40418fa9108211bc23a90611e2632423a9c47d08e2326226ec145004a0b747f9817d0106018c02884dd1fba02e436087b50e9e3bcc35acc4318ee31bc7d98f1318e91376041847708e2324463b8c4b079e0b44145c0b9212e1b020a2c02505ba01740be80630cca0a2c0a281bf1fce3e320a2c28b004a0b747f9808300c6199426e8f2107420d541b38c8d028a424c63786b50a2212b43a946b58106014462686b505a63da20a2cc8d09ba009403182dd07420d9c1aa839d1e420a2c7f9817d0cca051463786e90bc6301c813851710d53236031828b0cca3c3426e83df004a018c16e83a106ce05f431084f110e3131c80f44dd8516009416e808300a2137478280b90d7e1ecc3858871191a3c6276dcedb18e93c667f9817d00c61994776851120d640ec78c8acd0b42415c6434f198972311a776c665191631346508e9f1e32324a646c6e91e82322a438c08300a20a2c01282dd09ba3c1405c86c10f6a1d3c7f9817d0cca) (ReplayFast.packedGroup 6 0x4160378435010605f40c28005020a1994417806300a23bfc7c2806906aa17440ae8153202905ce184806f086a020c028828b17d602e436087b50e9e05f4332817318e63a7c63a8c71079a10c20b9c309051605cc61e8c310b4505ce184806f086a020c028828b17d6042c0be858302e613f406680d50a8613142e8c6650b922b32262c08300a202e435f87b30d4e3bac64784c500da102437484048b070c24145817d18a23edc21590531de513f604680b90d7e1ecc38584fd179e0d5410781dd05320a7417f4173811a05cc085430980de10d4041805105162fac05c86bf0f661a9c1ef86210c4e15dc0be8665159a2b2c2e48c1c82e70a6c0b98296851701bc21a802501060a2c26e83091f76160c2e88c2f042a3d3c2ee85f718f51746041805101721b043da86ff0dba01bc26e810b02fa19944198185030600440ca828d053a0a8414f85d100a202e436187a30dea1afc3d9870b1dfe3d3c1c58fd68b0701bc21a808300a200941848fbb01721b0c3d186f50d7e1ecc385828b09ba042c0be8c3718ee085477f8f4f06aa17740ee8fea861301bc21a828b09ba0094031830918e64124621430980de10d414584dd021600940be808300a218a431082cb01721afc36187b30f461c2c37a83091f6e30a42c185e9060e0dbc0ee45838106014405c86c10f6a1d3c03784dd02fa17744408f4e886b06fc0da908d183d0a2e1458435004a3eec085817d0106014433280b90d821ed436e86ff0b0620cc0c2818300220654146829d05420a7c2e8cba91dc6304a2c1c6c30f461bd435f87b30e1611c40288eff1f0a0d542a185dd0bd217dc18381dd18f510d6012806f02fa19ac33286290c42199c63b836f077e077454d428b87be01bc012843508e202cc8478c43037e31141454435821601bc61b8c4b18ee0b5404682e705360a5c0df8173841e0a742c1412185ca3c42085c02518a501be037845908ba115c5fc90471dd504261ac8a4e815f199478f406f804a02bc0058481004a199c33480af0c2205f433281090d2a02bc0858ff31fba020c028817d00de120401286670cd2184408485d1037e02e436087b50e9e1bfc36e8172821710d40848481004a199c33480af0c2201bc0be80630cca048437e81bf037a042c60f46fd815e042424080250cce19a4308817d0cca1a540578beb0106014405c86bf0f661a9c0378eeb098a01b42088c848dd312b42608c8317b51316041805101721b043da874f02fa002421844358212120401286670cd202bc308806f02fa13147f98fdd0ba206fc21a45d18cca31bc6398c430bd63a7c2e844358106014405c86c10f6a1d3c37f86dd1fe6120401286670cd202bc308806f02fa1ba423c84348dd3199464786958bd62b3a262c109090200943338669015e1844037817d024211e460f866502fa01bc0578481004a199c33486110212048474f8beb01aa03240418051098a31bc63a85eb16ca2c8c2d0829d052e310a262c17d00de02bc24080250cce19a4308812108f2035406484c505360a5c107829d0b0642ba2d1c6771871160e041805101721b0c3d186f502fa3bec128835503b91316041805101721b043da874f0dfe1b74057806f02fa10d6776867702e73bac10b8c508243189c3108c8f0aee1faa084c025015e01bc62a8c5718c204242c180630cca3082084c02508f2160a057c06f09020094057810917ca066a084c0250212018c09086fd1ea20b248248c328243018c17683a106aa020c028847d08f630cc64582c903823cd405c8f7d188d04260318c5708f6412437486fd0e7e30fa057c06f090200940be808300a202bc0848ff303361a6423e847708f6307c6438c731ebe311a084c06f015e018c3328121021206fc0de8c1f18e6042e2628bcc821301bc0578121004a05f4041806300a204246398c2f20920b2462180b9042a1b047a787b50bce177436e80c7018217a4591829d05420a7c5d88c1b009602ac0ca81828213120403780af0b7600940be808300a219943338669059602e436087b50dba05cc30a8acd030a00440858109086a2b2c29286390a9a1e743bd44358aae3d3c619430980c60b9c82485e70a863e1a0b9c08300a201bc05782cb01721b043da874f0dba04840be86650bba061400980111e9e10c40b9412182fa020c02880c901aa11f423d8c1f186631cc16a80b90d7e1b0c3d987a30e161bd409085430bbe17a45918307053a077414b83551dfe311a090cc3300a23e147c340af8b7600940be808300c601443328c5518ae06fc74f847b209231643748c3f1856412c10a8acd1e9e02e42d18acb0d8218e43da854d0dba1dec0c287b70216042434a406f890200940be86650c4e1884333866907be0484308806f100231bc2bb87eb0d5630ac2a585bf16c101be05780630cca0c24090806f1fe6403a037c481004a199c33481210c2202bc1ef817d01060144313862117d615dc03780b9037e31bc3f58c5480df0f7c31086270aee2fac24086670cd2184420780630cca1afc36187b30f461a9c3a186f5086a12b428886d30fd6406402d806e8fd717ac355406f895a018c0288c3d203201b4037800702ba09441aa81588da7315463085838cee3172090c0af081e1204012817d0cca199c33485bb02420e1c17685e30bce18542c1858107362c92090c025090202bc0cd80630cca)) (q (ReplayFast.packedGroup 6 0x1b742708216898b00945c380eb17310e2607c81688217042c16882cf185d042e0858c42860311ec7c7847d08aa02bc7a980b9071213141808be708fa009427984fd972609ec63d44f386aa40cc0a044dd89c231aa180c45508f63e3c05c86c30f461bd406482e109ba0c045f044dd88aa11ec7c780b90d861e8c37a847d0c5218841b78eff185e30d461c84e102811316333866b0781110639285de87131b143c5876308aa31245f18c4b189a2ff4270851719361402184c47d03350b8e23e906485171684637419986e6401a031c19917b50096031802517cd07762cd861480c7022c03141938cee0c22031c66500c6064a0ccc5a1178d05f6628854b185105ee334901682170b5461441058172301435f40b79e4e1a9a057c471192901be0e181c717ae200c5f9402580c6009406c80e501ce01bc0578bad18b6022400582ed08e2420a057c06f004a038c600406f804a039c07280e300de0414631806302fa009407280db01ce01bc057810b05ba3ecc05b80d90cca2b34419907b08de0e24037810b04e2328a085c0b700c605f401280e501b6039c03780af01c60364332810b176231bc044844518ea168443a817308da035c18583130622276c5b28b0307561cc439987991cbd05ce6178c6f0cca189c310857718e6152c5b041458f32048639987310759042e031802501b219940be8833105e039c03780e501b602bc09080d70c52188408541218cca2b34313862108da15dc3b98aca816f009407280e700de038c05b810597fe1b4a05bc02501b62f6473c802501b642c407180e720ee01bc839806302fa02dc0828bb300be1102085c31106de0502082c6650c4e18841ef854b0aee21bc22040b780c605f401280e501b6039c03780af0cca189c310846d0aee2ecc2a58b610b7e19dc39a86aa815f1994313862118b631dc64e90750cee2b3464c85a10b9232445658e9f08ea05ec2bb406f80de11c464a802501ca05f462a866b0cce05cc031806f08e23254012817d0cca03645d68089105e035c17582e280df00940738c68804b0094057800b015e041422a806f004a018c2dd82ed073a0e842f385e307460d542f4810b0242408c13180b71f4205140cc8fb9187106660288e98828b31642308c5c8243009408280af08aa0bb42f185e70cce19a474b410b85da16ec22a8063021605140909023189211847d08c4c815f0414012817d0cd6199433380af2036066414581dd159a173c6508e7b0786304421ac3a51535077608280af2036415463c40af820a0774057805d05d611542f1806302fa19944198f3a815f041422a80630cca02bc21a8f7918f23084639443582fa009420fc66b0cce05cc171c6290c420dba0b9c3bf028102be0ee80af02e60414232845f004a05f482a82890cd619943348c93088a0afc5dc82a113610776082845500de00940be80630cca18a43108c77033630dc0ee8c891d3e324423090350d360d641bb8a4e83bb0414037845f08ca324482f8c98815f041422a806f004a018c62d80af05d63c2c811845f18b102be0128c5500de316c082817d00c619ac33286290c42199c1718c57015e118462e8e7b1eee0f0c1bb814183ba0502171c105004a117c2328c5920be31720b9c10508aa05cc80d82e308ce118c82a83098cca107a171c0630cca1434650428b820a406c03790551931066679f8c6082e704140128063028a05cc7db8461208e31320b9c465209a417c626414588aa31f4824904e8217316c61f82e71e21041601281050216002a090cc4b05ca0512085c105021601bc012806305da0e8409082c702e60a2c23885e704c60414176802500de018c1d0810b02420b1c0b9828b08e2178c2f4839d074616ec04180511f4230e40e0819885170d540418c3706ce066c5ea84dd0ea6041c0de84f282e7042c09082c700c6041417683a106aa0e741d1806f0106014477f86f90de21d943d986c70e1602e418381c10bd21d4c2f1412180c60414176810b00de00940a284711e7a0484627414580c60e841aa839d07460144625808d05c63c0c14d8c37053a083c1648f30820b042c037802502fa020c03180510cca10d40828ff30d3202e436087b50dba1bfc3a7817305160c248068699086a020c3328acd106606140c181450022041c0ca828d053a0a8414f8873098a404c33b85a11dda3ddc6434309851605cc0378435010601440858025020a3fcc34c80b90d821ed43a786bf0f661acc0be830918ee31bc7898c75088a40f45d84309851605cc0378435010601440858025020a3fcc34c80b90d861e8c3a186c10f6a1d3c37f86dd02fa018c3328acd106606140c1801300220654146829d05420a7c0a28309098a19dc2e4884107de12b428844c5977a3b8c61343098cca05f44198083018611bc23588411e6e19dc055804d184d05163328acd0cce19a4308814519390a2e808810482e701bc21a808300a2042c01281051fe61a6405c86c10f6a1bfc36e817305d60174037802502fa020c0318665106606140c18011032a0a3414e82a1053e0a2c23885e701ae156407a8bba85172edc611819b009a030c055417385d63fcc625847120a1041603784350216020c028828b17d602e435f86c10d861ecc3da87a30d4e1b7437f86f5061205cc0be806f17d610d40418665159a0614008828d054221cc08285491879) (q (ReplayFast.packedGroup 6 0x2e0402a8463007a05f606e8fae828f018c7fd814680c7008c0c986290c4205f41bb817b0126034c065862700c60a2c20c827b0ade12e4202428d8b424012145c0630c4e1884333866904f6182c2b78c4f0516328a0c9c6290c4205f41bb817b01260f7c01180d1018a189c0c98ffb053600c40a384c5042f09ec2b78e7683271c9c216866514ae293c2d08ff882df0c6c7da410b804a19944028b9b173242a45c340938126042601284fc8127188401180d320ca189c2bb8629012630d464b8b670216034c8328c9703b20a4a049c02301a641945f586210c4e15dc3658f8f010606cc06880c50cd618a40be83770212073c637809305123fbc7fd8297053606c414e820f0326085c6198bc517f642c460983cf020e065c01e80dd002e05bc04a421786b22f445e08ba10a9603745e74193804a064c5c5827b1875064e52a819304f63ec20c9c025172a2e045c3854b032e2522049c6210c4e15dc031809304f60e2461d41098c5218840be83770046034c83280d1018a04242628fc704f6064c14b417d8c42008c33586290cce072c0ec836f078213740a0410b86ee0fd45e94093a0fe05f2031c025042e2e32011cbe7004a13f4031808d05b60a6c0118ffb0126051c080846d01ad024e031808d05b60a6c0118ffb0cd215241808b1900c6023416d829b00463fbc7fd8297053a0c0404181bf0126188413d810b0c520ddc0c9c545051a064a2a2c6210c4e15dc61d8621098e199426f8a7f14da3ec480c8c8e81271b2c7c780930a8a1312085c063011a0b6c14d80231ff619a40858549889e151608084f388de035a085c30100c6023416d829b021613160128b9f085f19dc5cd430180c63fec3348259815e113a0c9c317028105be7fb86b6828f19a4227410b805a008c314862106de05c40a94093804a2e2c5cc8b8917020b5401e80e100df3eac04c40638c4e1884031806f1dca06fc0de8c1f18ea30bc6218c6f179a3ddc2d08577207e31ca037c10b17d2070c0378093177d042e0df81bd183e2f34049cf7705c5018e7a9802502de05ec7728193060213f4314862106ee042c3328063186a2f4c64b8055042a041c1ac8a570cee1724649825908f2144437c84ad0eca1b440a3406387be18a431083770216199410b80f90126137c56680630b420d6461e442d851a3bb433b8c6e851b138480483591871024e332880d1022293c52b842d09c2018c2d0842f020e30f46508baf042a14442568c83028e1b3c366878b0f461a4c38186df002e0a340bf803501260a740ca80ab17790c0601284fd0c4205ec31385770c5205bc1bb8301186a2f4c64b8b6707eb0d6452a4301832605ec314862102de0ddc180439192760e2c4a74301842e0c0431086270aee30b41c4c35917a22f6c031903e8603295c2d0827b1945085e0128b8b170642045cf4109842e04220c9c17b1dca18a4310816f06ee042c0128665171a310c6248c29178e314402a810706b205f433a84790a2212b40a386cf0f161bdc13a8c15042209420bec6650c4e1884623857702fa137c53f417b815e05ce334844a821318a43108377004a19945c58b8317262014084416f988205bc772817b02e60e440c984c10601064e620816f1dca05cc1c88f7707be05ec0c98c751fea31bc2d0838918f2300c3328c770a2e2d5a0c9cf7707be3b941fa81930cca105a1facf7707be3fe41fa838988320e221fac3f51941122618880d6872305ec33284c518ea31cc1c884e1091231e2262c6210c4e15dc07c805b098a30d46438c970a963e54422831301ad13163328217091312f42884217842e168433b9042842f328413d821687eb0fd464e417382de31040bd8173060213040bd816d0186082c1928c670c42189c2bb8c6f0517168482c4173988205bc0bd845502163d4c0b98f7708de3e3c1458c35190e15246408c96851705bc7a98c4102f605cc7bb846f09e2042c7c78455018604d4332828b09be2b342d08c1101d602e436087b50dba1bfc77881828517410481a417382e60f7c145848909be3bb2244c66509c22cf41fa8c0318de145c2d08b5687eb199433b90aa82e709ec0b9828b963231d20b9c17319421684821417389c2085c1458172842f19dc651417b804a1994313862117162e5c5cf85a1159a20147bb8577207e2e520b7c05b05c205ec07e816f20ca179c06b8f770036085c07e805b02da0c041fa807c842f00943328805106505be0bd80fd05c20094313862108f605bc2448b8482df11f46338c6b08f63e3c22a817b01fa0b84620810b1ea6189c31082170f6a1b043a086f30ec202e40b7848982da082c0b48427064a15cc2ef430182da016c84f416f89c211ec7c78455015e016c0128b8b17322e541e783010a0212b40b7854502b10c0627b8488842f138423d84550e9e085c80e8c72842f115410b417b815e0b8402d810b004a13145c28bf117ba03e4075830102f6035a262c0af05c231040858f53098a41942f38f770a8613cc61c8c93181a326402a821508ae03ac5e744f3815e3ddc170805b004a13cc40284e101f23244604902901ad13ce260901e898b02bc620810b1ea6115423e847b060213cc2a484c5181a03ac3a94549992203ac60444c5898a3e3c33284e1042e2b1c3da84f70e8205c446681f1180e302c1e7848989120fa2279cc7701d6300a10bc74f0dfe) (ReplayFast.packedGroup 6 0x1be040806e895701545e744a9895212aa2a9c05f0aa51b6e02b8f588db3039c83846d788b63ce2369c1b71ee91b460db8f1a8d9f020481c46cd859e3d5a365c025100901b6028806c80d30144034406b80a201aa0bfc08302fd094602a82508133020404c428f810a0a3a0c0c08303010616041818487d7015c1f54095810202521f4c05707d10fbe02b83ee87db015c1f641838106060a12ac05504a9095e02a82568287014c0a14431810e10c204bc081012d026e040809a8d8f1eac36c46c58f561df2361c7ab0e451b063d586d68d7f1edc38346ab8f6e1b9200bc7a3002d1a6e3d98ef689cf1ecc27346998f661d3234bc7330e611a56399871c8d271ccc384468f8ede1db2346c7970f091a2e3cb877e8d0f1e5c3ba44fd8f7613f233ac7bb0ef1187e394878c8ba31ca43b345a38e521d722c1c7290e7915663c587628a931e2c37644e98f6a13a22a3c7b50e6d15163d0861e89fb1e6c30f40178d1e005a274c68b002d139e3438016842f038c02882168523015414844e5811a3ab226ec08d1d4513160268ea084cf0174133429b811a0a6a14ac08d05290a5e04682968533023414c44418cca139a21ac66509d110be33284e48803017c200415380b6054a0acc05b02b1056e02d815a80fb016403e40ab811202aa0abc05b02ad055602d8154831b022c0c6418b8116062a0c8c08b0321100e02f8402880b017c20243ff80be0ffa057c42b015d10b61e88e88883f017472e4417804a2e7a203c02517350fd60128b9687bf00945c743c5804a2e321dec02517110e260128b86861300945c042e3804a2e12149c02517250a36346828e84b316d433942179fda01a2107c1cb00b6059c78a420d8d0a19ca0d1c37b0575066e1bf85b9057506661bd83be83273d9c37f417b8b72112a0b4c1cf0409042602f8406816b0f1433783bc815f008c3148621015e200c0cc40af80460b7c05783a101a60e6433286270c4205a405a8063064a09ec2f18b650ade042463740b582d2068c01182df015e02d20b4cbe7004602bc16f83a100c6034c1cc86270c4205a4192827b0bc6064a0b9c4f713a105a601182df016b0e840ed84dc815f008c16f86290c420dcc0eb839d015e0c5c78140af80c6008c16f86210c520dcc0eb839d0c4e02d405781691eee0b8c2bb8c6f064a41620b4c1a305be075c1ce82df0cca189c310832504f611042b78c6f193e138435581098b862d8205ac0f900461884314837303ae3ba416f808901ae05cc24a8168815f008c310862906e6075c7748f2105be19ac3138669036202bc7bb82e30aee31bc77285a118522ff45d58c47032e152c3f98548815f19a405782591dc902be0118f2105be1884314837303ae0e7405780c9016a2ff42d08f16816b199405a84e1106502d60bd8bb8815f008c7908c2500c603e4310862906e6075c77482df010e035c22a810917f630345fe8055059e13842d08c6f015e11ec1c480b5180d0426011806305be1884314837303ae0e741aa862702120c9413d8441032715bc63785bf0d55042616f8f21184a0e742708c3902122ee402a80af01ba3d1a0bdc1970fd1051e24d844a82171ecc36d4023804619a47e08450821305ec6264063804a2e42011cbe718c6018c0118ff30cd618a431086670cd20424085814704e609ac1df82bb18ce064c0cd8c5f041a0dc4146420d8cce19a43328e7b0c2a073c31086271eee15b46378c690a8e3e520cdc2eb0f11064e3328c5318d613844d8829f1831051e085810900c6008c7f98025028e066c7aa8025171e19ac332866917120aec0c9419b804a20141068308828f00945c78b970cca199c3348b9f041e39ec30882168217404401141099ee2008a05cc1cb01ad018e63186670cd6042c1e180231fe600943348063172e316460480b9074a2a8c0848147192e16fc2e48aa515421614306414780860174175847d03360f7c2f140638046042c333866b0786018c0b984230cd6008c08586670786018c0b9814701f60174149428d851a31ba1efc0fb09360a4e0bb807c828f19a4021845080c73fcc0128b8f00c6051c175847d0336178c2fb8b9c8217008c01282930216008c1378ff3004a19945cf84171719042e01182dd021611f42f185f904de0c021c4c389181603845d2438981d603745db4301804a2e72085c023004a042c1378b92852709bc5cb410b8046042c13784c48217008c057826f02150a2e0468e7080472f9c0118c6284a70b9c2f340238046319a10bc025171a3d845cc420f804a10ba0c9c29f136105ee2d08ca08047008c26f841e82df01541294147804a2e7c5c68b870b4241b2084c6651536324c27a8a9c8173312462c866b0cd21a5a049c6c50171018e0128665171e2e1c40284348047009401180c501a206cc0318be917de2e145f0808700aa0b540498ee517ee3fbc7fd82970536118c5ef8ba3053a007c01e806f01c203745f88e8717b9024e5f082d500aa2fbc04381b301a6034406280af0bce2fc42a1845702123fec14d8ba3041e024a084cbef015e2fc422b80d101a6179c2a18be10366042407080eb17462f740d4814682130b5402a8bf480c7018c084414781a603442f180af02dd024e0708bce80c7319c0bd8beb0126008c06880c50c4e18840c981cf00c63fbc7fd829b0062051c10b8083004a2e2c5cf8b871712)))) (q (q (ReplayFast.packedGroup 6 0x1646654c7185ae0b2466b85f9198d31be2058cca87d73184666401580b23352003c015000e0faa633c5af0a7131361bd831f078d312e62580cf0196132c267850f1042313402c840f19a504ee02f8e0c826f04ec09b8f2298c3103c2088e0c98bf1a9c79383e898bb192460e4c598b6e19ca62ac64718391c76197871c8f6f0f2c3db47778eee2e42628cfc30605313e2e18ea69897033c0658c4b00b2101c2678c4f02ba033c05e805b1c52128c62a867f0ce631646288d5d18b7057c6cd4c59819602f462bc20b06fa081262ac0cf017a16c42514c53819602f4105820506fa033c30084a298a301646694c4f89a61f1a626c05f1c39312e265850e98930e2c7618c47874e311634b87c29887017c02d80591ab23334620c15f1b2d302602f805d0a4e15ca3a2c0cf017a3022004c6ad0e8a103c1f4800900d50036164800c89570b2425546db8db605ba0b8c4c102e2055261fc2d702dd1bfe24686ff0eb1010e02180ef00f930f622b8c3b88620f6c39c8750975f3a3420046fb88f61002371c2e921151b3606180c10bcd05fe16680df1f45004615086e302fe001400886cc8dc71b8c37087050d723f8400380948d9b0b1c5d7461387aa18b20b3c16702a9183e307866d0c25187e0d288808baf10ec3d542fb8a96021c2d08215095605bc36686fb05f6187c2eb4c3983e61a4e349865a986f069c4404c3580b6055401380d698671e9c73585349863193c31647198a4214d230bc42f1702131a190c3210d0e14dc30b861b1f3d0c8638c87ad06420d22617c5a51e0e19e22bec5270af930ae2de85250b4930a61c185b901520afa613c38b075130961df82f10bdd308e70b8cd7081a3882610ccbf1b8a10346e34c1f8c8a3076340866296c3148429b877796c21dda60dc089011a16dc12482c0982f08f415c4c15982a20ea3b1c76300d930562758c1397ca20ca608cde11a5a0a846fc457d8afa14e2606c4a30899302e3228662981317dc2514c078d0216743314c059cca19ea601c58504cd3006192861497ff14dc5fec6870e312fce1bd8089011a0c7c5f94bfb85460a7c68e4bf99a0a0a846d74bf58a4214da3cfc6430f3d15462a8862c97e30dfc5f84bf38b660afa5f8c23d05810d7631b835c97d73ae43df435d86ba1a8e32c86a30f612fa613a83c697cf128c2274be5811e022c21a4bdf8112022c0d84bdd804e03140a984cd02b52e2e1bd8b8a97b713d44194bd99f4e0fa2114c227045218b25ebc085058e3a6a273c0550422139a5eac463079e152c1f74bd3820e2e825e8c44121092f3e04384610d352f3616a81c71f452f2e0e9818a979318e433d4bc7839a035a5e2c0fd1787073c06b4bc188f61012155c2ab10892efe023807c977b14847374bbb9cda195a5dcc5ef176f1a7c3d64bb58d2639823dac7b507d12ece2d0878a976313842184baf854202547ec8fe08dd31ba403645698ad2099a5cdc03d17352eb67f48094975316d429c4ba5822e399a5d1c4e90d512e860298f32973f0a8410a8fe0973b14b4326862c83270b1c17f81931fc12e6e15280991ed60c0a5ccc5eb060d2e5e25c847988f210125c0c47317010e5e0e982e5072d2e56759872c97270b7c1d04b918a3e14da5c7c54f171b19d43b84b8b862e0f1a5c4c23d06a52e1e3408672970b16fc33d4b838cfe1cca5c0c3d108012d9e33f867296c31a541a24b3d8f4e3b1a592c58f0a712c6632784c69607193c1b84aa58d060c943064aa3865e0e2c1ae4a7f86f219ca440c10f031516a62df85a890ef1a0c19283c690eb0b941ce48738d0619ca438c52b0a5200ca190c6190cb10c3e187832090df1964349cfcf07510a9e17c82a685531a4c154484584360a52420c087010a2012417c65510231ea43c1480d862e0efa402c5210b551d1e1728fcc801b01543a38f991e123e8c006816e9007021c231869a8fe7022407880d68fd719c422547e98fd606f43f447eb8fd635040e28d868fd7070c0df81c71a851fa60e081bf1ac51eee5a8874087d70fac05b806c89e7073c07f84f28f6f00ec20683eb0f6b02dc03547b388e217823d5c503085d1e8e0e8811303151e862dc84508f37030c06085e28f33045c0c54797821e07240d0818a8f1b038401f80988f170a7c109828e8f131a9c0364785839a082a3bfc1db0a1d1df605481b08acb135c283455f805e0444084855f0aca18b2288c4d70a211de6298862c856f3d2c15b83b88eeb0344105477385be0caa3b7c3d30c591db67a581a9056e0ee41034767810a0b44792476587020d4a3b1cf0f02dd0ee61dd83b90ce51d8623684008ebb105420247538982055a3a7c6230cc51d3619a83528e87107403e473f832e07d239ec45b0d351cde01b84110dd201aa304c3171f3902e602d80b88c07182430186728e6b036c01b80688e6716c4339473183b61c92394c3cb07d11c9e0aa802f07fd0dae1b583630c591c961768e848e4711b41ff471d868a1c5439583a68c03181430086728e17030405f839c8e1300b41254707817e0e82381ce8b04951bfe344806c8dfb0bb42f242bd821a054a15cc2bd0ce20ae237cc49b0c290a3e1638f8b051d0a36042829f04260a3237bc0ff04091bd634b83a88de3070434d46ed8e3e1c4a374c6a916a2025a372c15506eb193c1b7436d86da18941ba46dd9f220faa146c2c70519) (ReplayFast.packedGroup 6 0x355c32c4eed823a00ca775d08508d6114a774c31b0c1d324e649896a9dcb034c1cf489783da225a59cc4f716713b8e0f48eac9db70dec5c34eb9821e04ca430c00d10c13ab61c58bb4855f0abc156827c9d4713440994ea1805a00bc14d80d5210939c606880d31ce13a6e1728e9983a60e7274bc32f06913a2624e80d69d0f3fc432c4e858c7a0e2c33d4e7987aa421273bc47705ce39c614d8031210920be319882f1855397607f84a29c8f1c5c75d4e2788ee178a3c1c7830f531ea432d4e258c2642123e3c57b0f8d36be3c087910bd9364631c85c30cf1361e6fa8d910a2e37da597c5bf0b922cba6b1c13f1ac12dc62df85c916e1355e2ba87a6968b13ec5a24d4392e625b42e4839a820b03b40824d41892e11dc4014d1d87c615322d6c5250b9216b2686c31705852cce5d68b329a0b15fc29d4cc38b7e0e6a655c49d08a5328e34687c10cf5327e2e18bc8993b072406b4c9b8b861a92403c00d100d32664088ed6992f09042a04c958c6239ba649c1eb11bd16a640885a8991f121c2f94c8b8b1615c2442c1f31109320e21084150ae131f618c82c298e3172456a4a458b92291261ec2e70bc51bfe07386fe80230b2c0084767837e1d9a43cc63910f10026073800897f70f3461e4bf997f62fe20bfc08102fd2e660768b98979b01545e6455f88f6157a0d6c48103591c960448724989b00f47d64c1b81c2025a5fbc1cf0a1d1be62d886f88e6f038439b4bef85a23f8236bc0eb0dad1f5e22b87d68bbf07542ef4bed83aa1c125f1c6831899059e0e581668dc7075c371456985d615a25f0c38b1d851b3e06d86ce8feb020c332808717de3a7c5f6808517c63fcc5f08c7d17ee189c3108c708fdb19940c8802f031e034c84281d300451f6e1bf8c1a8553020404287f50fb60aa43f64c778b0a166c20040078a96001a639c59b085131c62a5857710851e1e17883c28553210411882a90f0d314e2df85ec988718ac2b946db8be62edc32d4007800e1b6a61fc47d1867076c2864bd79c4e38cc2d08de0835b103c0d64bad8b8616fc5964069806e01a2392c05901de1c925d0c1d511012e3e070845d00dd202e29780328d4b18c435248038d0618423ebc3cd086113962ab86fa884b03ec212807c84430884272406981b62eb403445df88ea320a10cc21904cd17762ee80d50bbd1f1628f8b910b862e3a3afc6330a3e30cc32b47498a9630fa352c6a50cf11d1634e865a8e0b138c0c646c99fc21c145eb43ef8102021c68643079c6238942d08dde85f70714259814285630be41d641ad9c8e104472840bd835a19ca027c1b7042d006631a875f0969003e2dc80aa801b033c05e84090d92128c007800d00be017402d8059009e018c6668cbf195a332c2328cd5038a12cc1e587450c0e31c46118cc70a960fbc3a48307195611143008ccf00320bec1588cc28d93003c02f80590fae3332183c0810592037c364413b8cda114a012cbb70bd9003e02f805d001e371c405813b001e0094204805f1006365c0ba8c528277033c40580bd0812128c2f4813b0076003c006805f009e077c07181bb1006310c3a2860700d2388418386a708d20b5c3e2869a901704ec208800f00be386a09dc00f02751f1e2938538801f003c207840d02ba0094204805f00b6323c4018d5718a61f1a007c40f081a00342328409019e02f402f805d00b2013c5d081c50966323c4018dc509461d143038c231be2152c072800f10152e8602d8d5690fb084412848798b861532431c5c307162f22405c0e505921a6c5d086a7000a01a200cc0bd0032322a3ecc6370f9f3e4c75d476b9efe0f1200acd99081e365a006c00d00b61dac00a887907c6218c3ec840f081a13343e78c7719211f6602c8cd5001a005443c876b0812017402c8cbf0a96335c3a287d798de334200ac76b002a1f5c20480cf017a0164665840b0fe2334200ac0150faf017c401840f0812033c05e805f0b0a128c647476b8fae0034625887d0812033c05e805f00ba016c3ec8175099a04a46308c8f1006371c6ac8d9710c6202c25186070c6a37cc32a876b0da11f663e7805f18c231dc62147d780be0164666476b8f4e1b0638a8eba8d5f195427e87a4801b1abc02f8059199a1dac6258c730d5e1b0420480cf017a017402d805919a232fc65684a3036e135466a84ad0e8a181c6658cd7198e0f2c233854b01d200341f7476b98e61abc20480cf017a017402c815d19a232fc2518cd50e8a1f5c66b46c18a361dac36081650f52016432d87d902ea32d23ebc54b0b0a1f5a0bec08302f91fc62c284a28faf1f5c09184ef0fe115d638a834a8ae315d431185708d5f31cc357817518ef102463b805f191e314c40146af80b61abc621840d1923355c3e3c15f1b291abe35784cd0f8d1abe02f86af100738542068e1e8d5f016402f840918e6323c3a28c23019e02f425186070bd2032c183850f1c250c1e02f805d00b6013c206803b1b8e35646cb8df305ae038c0db80690d4e1aa4357880316a21c4470c8307088a07b404b8d24991f386c646c40d1c21003e006800f07dd322e0d780aa99131804301828498e7017c02c8c7307d5321e30e86190969321631886789907138c2864c818b7202a422944ab842212aa63cc3cf08612f4e0de8bd298ef033c06580590cca14342034c758a3e14d2639c40b081e)) (q (ReplayFast.packedGroup 6 0x19ca83cc315200e19c43084f3d81fe3d72757c3831cd10eae17c83aa98130b845e2453d8c9a30242938ff50a7a40da403c0d101a6178a066c12f1f2e16bc2c88f3d1d5e41b42a08539045a18ac311811d20ee00cc02d80cb019a0e741b88806a0ef022404784508ec32e043b0844aa0eb19bc30a5073829e0dca0a4c14906e541c618985db0c1d3abe2c885af0d063abc29c506f8c9a098c7b4506d8a5214e2008c0df00213e5e2d78f96a0d718ac31183709e5f3cbc35450678ace18b2832c1db07391eae21784350f56075406b50638c9a15ca403c80710c200347688816a0c3048c5ef477581821dd25adc1c91ccd2d2e19e8e6696832d2c5a08b5a971f00fc5c7505f8d9a184282ec3351739416e6de8d2d05463782058c3df01620c2282cc6cd0c1d415e337860c9e6f125c79b505587162672829c46f0a1d414616d8296878b07440aa40b19e0602c415083c4983700fc60d504f84360a62826c1d10226054a825c1d31ccd412618f82c2a08f0b9414d476b9e061daa822d0870045410e1b9836f03ae055238bc7170689142605f85089f1b3e3421a504185da179a551c43d08951b96372836c802b005465a46fb8ec21bec30746ed9d2e1bb4551503f830e110281ec64d206e18b2818d031154d40ee56d84f71589046e08d8032a0730cdc19c8032a06f0cec19e8032a06b179c3074f0f8cf218e457446d19b9a334c6fb8d5d0da2366a5a0c4f71681288e7878a22a0672bb42e48ae88297193c0a54a4d8152113a47bc38b149923ae47588f709f623b2818c38b14b540be0c38434a05b054458c46c38d861efa815c649204940a6088862ca01b18c480650278186034c1055025867a0dba811c32f14a1407e75e8678a03b027c0d8501b8946114a50ec231143940661c5839aa02b110c339501394c2238c09f8afa8b570a2421585aa873f030405f839ea02314842d2500f850a2efc13f478799863ed41c387869a3b19342b74a479fee0d4a34ac5bd1a3912467ed84908a8b27cc1188a4689b308c431e8f131f7e0cbc34a84d90a8919ee17c867aa01b18ec31e8a788deb0e2c37a8e84a01310dc3ab50078d060c541e350058c9618b4405c52d1015051e2d881469f5314bc7d44ffb9e9e00ca7fcc2cb01da3bea600c5b10936300278dc6831e351ea67e987a90f7d146617c8e5f0a320eb2759ceb306953fde11b824300653fd632682630a5a0fcc2b94ff1845a3a727f7c2ed05d215c27f6c49b1fd716c42294fe78a5a3cea7eecfdb09193f5e07681929fab1a643594e6d9cda196a364c2c70d913f4607685eb059a2c8a357c6370d5d39b67368bf49f9f19142c08c1c980b30143c74559812615642804fc9871629ea7ddc2311f753f1e2cc8c1c9f871d2c5fa4fc185f23e825fdc04117f52cfe27a84f7167d0516243814482e713d40b94fbf97c23af474b48eb89ea13dc4754ca399463ef629085a696c308c45b04145828a17ca5cacec1172a0d1a36ac7150da93a2624a8e889f770cbc3bb4fb98ede04227dbc0c30a1d1cbe34f872e9dc310ac7704fb58b7e2ee27d9c42b08953ec627b8d909f5f0be42f747c38b26307233ac6750f1d048609087c2895706ec2554fad8cda0f1a592c5af16493ea612e85728e03084c00b87011fc13e9e2d785409f4307cc1d64f978b223e5612385409f2716d401080a51dd53e3e197863706b53e3623a850e97cf022404780bb01922f9a7c5c15506d93e1e29582390a7d3e1629285bd0b4d28ae27b84f514552f7e05d80c504162f7a284c0c30a113e0e2438e5e9dd73bac2284f7f81ea128a7bec2db052914f6123853c9ef718d431b8a6e9ef30f5c0194f0b8b5e3c2a7bbc5bf19093dd60ef80b49edf193413185270afe15ba623c61d068d19ee623867a9edb13ec6424bb997723b1a7b5c5c30bd93da62b9856f08f60ffa7b3c5b50af900960128ec69ecb13ec33c4f638b6a1f1a7b0c5890cc53d7e2c48c1e9eb73e742144f5987c621e2753c4870c72170c27b8ea69eaf08c41904f559f920d2a7a9c04901552d5e0a984c693032d5c277898096af2d5c276898a929713bc4a54b3989ea2ce27a8c38b1fa5391e0f48e46960f048c26a4a8195020e2c5834f4f8c9a14bc3164f4780923d1607980aa969713ec27a8b4a930b26145ad84ed131d261627584ef13093d0e052845294fb2a0c2758a7c937f270427589be92cf259c27589689e8313ec5a14f3f962213bc4b94f3d8a5608e429d45798b5e149c2bc85389e77192c3164f398c9a098c1bb4a1d97fe0d2a49cca4109de24e2495c92b09de287279bc4770c1d12ae07484aa9e0f0e2c7308ead0f4a14547328ec2979317247888f07179130063418c008d3b1a7432b471d87161c725ddcbbb0e31326664c8f109e6b3c447838f329e63165c798498189d62602799c5c90c7219e2357c32f0d5d3cc6192860e9e4b13dc33c4f238c920dba790c6750f4939be28f86331cdd3c7e197864109f93c6e19283be97fb2ff41a54f198b22185278bc64d06e53c561188ed19da23982764c67f1d91200e1928802916707b40f488b29d9319247644f1384623a5a788c5250b921692787c5c91441391e1c58e469e1b0f542984f0b8b2214e237ac6f50f853c2612082ba9da30cbc7684f0585da184277fc46b09453bde1a3832f14a53bce0f681e911f534361bd8d0c9de3) (q (ReplayFast.packedGroup 6 0x1ebc38a86a1160e04bc204816102c6283c071832f0d460d241ae82d5042200e43b151398c9619142688b06a26f10ac7c851358c9a18bc09789fd20463b4a899c66d2263112c897c451225b03d40554a4d8b722932895c62b0c460dba682c5b704823412894c45b038e1a6a5e3c2ed178d21ce1be8872a24303a489051279a7e065c67b4ddb916a0e2c4634db186fa0f0a3a1c0450e8536b66d68ddb054636c26d6c2a5054236b239ec0eb0e7900160718004a24b150c1f64fe18eb212322aac03b082215527c0c039053e084c03686a71f023f82891c40f0aa944861668fa2a0f31a0c83c511f81b201b288ac5570bc13d7607f85f708e244525e7c1bb179d1c9e0808f5c8ad7130439345638ac615ac31650678ac2419a607c1bb181d447601d86fe9e9f0cec7a74f5d85c23d7288dc02100f9446620587288bff17fc251511789660fb288ac4210945444e0eb815aa2231dbc20041058bd60412887c1150c59303e22d8c0e860717ac181510d83720b2c34d510b810a0b447d1510988e2143a883c1d902a91556073806c851f17ac14745518aaa1542193c3270c2a03ec14351058b660c6c8734aa1953e0e2c5294a5595420e2c52a5103897e18b24d5d05513550a3e076828ea20308641434d4b914613ac4524cf199e20a8c14f8cf499e333c41508d4aa1ff40dc5814ccb9922332a87ec01307d143ee1c58a50a1f303ec83f50f78716292a87ad01f0695338e207840b19c543ce1318284988b16d483b4bf1811202345f8486d8112022c852419381da064a3f7c86d09da1fba5f0cc4517c1364e3378bde997b0c6c30640b7806e02dc85b4ca98c4a18ac2b64ca79b26057c6aa4ca5994e32f4652829f195132f615082a31979310e3128c4294ff1a0c53f4cc1818e03141ce4cbb8c9a32ea406c37b101932ee13185730c560dba653cca719760a9466041dd8cde19c418d81dca1e300c4017833ea1df098c18d858504fd2d9e2d98b66a13700bc21a909b085d43b68768955958e13bc4aa50ed89da13ac4ab496792ce13bc2768afca1d710f43d050e98cca2b3211dc52b04762f52873c37f047a0aea872c333068d438e7f486cea1c303dc5df50df8c360d1237cc59b06361be20b7c2c902dd4376133827c8013039c004481d87162072189c31304be0a1286dc5db1e793f0e7e18b84a1b30bc434350d7897210b286ad0290065434e21a8ba1085d43462bf90cf8a4e2ea2866c0f70409302623e8c08a197192433150c9806e0f3a657c051195d32de07280e901da32da657c05300ae32ba863c51703f1024e02880e5058e024a862c6710361430e3328672a18316fc2d350bf83263ef240bc45d102d42f63798b510f6942ee2da8540a173043c2205083887a0f5a6b9c085010635ca7d4c64b1f52420c019400788ce001a85bc0db00d942d6173829aa16711b420250b184c609fa622cc45184d42be1bc83c6a15b0bb42f150ab805a04ca854c1070285429e8148132a14b0df40d850a384520a52850c2a1058e0bfa171c7ed05c5427e01b806aa13b10ac217509b83aa062a0acc1d902b133f6042808319f9064e109829f032542662c186bc9313262444a81f312d914ee293857b0a750f1608983c4a12f05640ab80bf003a01f246dc47307a20422447c8db03e607b444748db91b607ac4b2485d8b5e2172682c5271a094256021827c834716cc0d15093821a055a628c0e518a201b2100c20106fa21da247c457091d1d3e122909306a619c4337874f0a75424e312862b0cc619b429d508d8ae2106414250838a5a0fec2b950698c66172433c4ff98cca2d9a5dcc39b1f362ee27e9cf9b170930962e18b910e9639ac1c3879118493e6e1c390829a6f39046fe8d3709ba0a846f444ff89fe024a77dc45b038e3fe20ffc1ff1b5f0e5405a4c4b870e09341b74beb8d161f02434c3790e99217634183250b221832427c2450e990666192868303311d2e64f874b172120de20f827e9053080405a468d81da116c77d46878a421a1c346908d0a6d16966d785a48ddb18f4376481d8c7a2fac761481781da41a21e7c0511f35033e22f83cf07d1032e1db83b10ce5016e414884f106e398c3d28e65019e032c287885d106e033c065850f1cc61e94732800d00be017402d84f71fa61a9470e8dcd070e16ec84a836d103a322c40b485d80ba13dc8498fd2909f20dc427885d10d1213e625884ea127424c6e6485d801a2172127c24f0a9d316e6ae8c5b19a51b7623382110db9139e28985ec8917122c27350958a961a92849c05b06b23572348c0e303ea1a440354e4b881a392a42ec4cf09ee2172434c4f710d142463418732976f17bc5db8656a11f017402d8ccd8c56188c1b94789997e152c66644e78072139c3c44ba3974601b2351c32f0d460d7a002c4b3000942367de822d05120aea845c5b30d060c7c30650898c9a418c3158376a1070bc41df50818b5e15f2838c22905351f1631c87c497330b345cc4ff58b0a41c27c8c0a90f413a3e1bc8876989b162c7fa4c018b3630025eac5b50a7d1c960ed87248f6b037c6264167821a059a09bc053026d095e2a58bd51f22095a36ec54b0dba1d22004c411007601aa002c15f0012103c74786d3002600143da4bd381062f4a18ec31b047a0a1a186c31d061a035a83fc04500f92e261bf8b88a0fb0dfc734507b86fe) (ReplayFast.packedGroup 6 0x195c3d38781176e0a7c2d3496183d62582147c59f050d085610a828ea1ab0da413e4b73838a1a323ddcb7116e51e3684f87bb0f191bc604186f0817b111c05e501b83a61e627c2c0bf01a6128a76bc4fb1459204676b88111f09379e7268de70b42392202cc059008a4352082c45d02093d3e04282c71f45212e08084a2819f31e442580ce9e6b1894315856e9e0b02a42dc8eea95170e0c4b04a41930e13b45a9493b84520ae249acd0512691f962778a0e80bf017c1c190ec8c2f022415c4563873a0b7c782450386f63f8c80d430f804e04ca0c5c235047e00ca02fc37b0706132c1bf805f0c9e062c281830f09de3c1c49d430f861e140a282c4ef1279140e1bd838300be193c2828503153914161bf8a0e8a07255c5288e47099a233a0c5cf4f1482263c5888a8b1c8e469202fc05f0706132c8d4405f8316017c187c37b070613bc4a7418b80be0dec54e405f86fe017c50791a700bf017c22085050a0613c421a842b07062f940c584ef0fca466c4ae86a50b7616fc4af8585061d062e02f844109e2062c87d87b88317017c22084f1086a10ac56b8f3515aa18c43528ef10b7e08b48778ad880bf0e0c5d084c907061e8c30b91a3085e131c1e8805f17ca062c11f90370ac546ae2778958a3532b6c7a7c4ef12c1062e1c187a30c2e468c87791a30cd60e0c3d186171e9e10bc26383d108e6017c5f290b90315406e43a82b883170e0c338818b006602fc053901a8ac719ac2b151a386fe468c50791a787060dfc8d051a386f60e0c26591a315b6408c3188ed2a34b133448151a389de2584277893b09de3c1c4a751a189de24a2187c66f0ce20c3a8cfce051bde17ac705519d8f323ad40c5519b92ba3cd44ad51998842112a187c30f0c19465e0f981e912ad158e2b183729b1309c47f982b885ab0b541688dbe802b36546cb8cb51b12366400a83cb0082317a8cac6711e1e010c229498b912e2c344c581e911fd464e48088e503da22628c8c59104823e9a8b9c4bd0f4611028b4c6250c5241c2889c1152225454e31586250c5208a47f990b50add453608b8190801f133426883ff085a030c391800ea23304640938032801f049c091844d001e112a88bc0ff22d132f62cc8cbc973f0b245cf510983b6442278cc5af1e31428623291169e4b18ec792509b887a426a0dfc0df2141024e0428092802306fc0084c7988be31e22ffc1010bfd44062dc9172a16f1a0c8a9509f88b244622b6c64b0ad91d0e0bb874281633cb4058504981b6427a0d1c31f03453f4601b90b6987b11dc61e4cab8b6632aa787c423229933f60408cfc8e9f164c3a74c85990a3c3a6a0c45d1fa12e6e06f8b9a84af0b5c12b4cab86f64122590c5b11a81027604e8caa963b2c7427b8b20a15344041424f8989c63e22762c04d1d8940260de90a88db3118428b87d720121b628c7c66d089546361d783b50ce50b9e173884487d70fac70d518b8c4618ac313915091c704b408e880a912f225c0f581f312dd225e44b88e28be70bc424085f2a31316cc73a4eed8b6a41b4633852b025a3bb28bdc4f722f5461e09f9144a30b0df41918203078d460e10d90b48b0f161c60f518186fa1a0c861517f86fa0f0289ec1cf227945f61c18b66a2f707b45f04f958b2a3e528bcc25f04c617828bbc52717a945d62059166a2e7165464b51718b2a42ea8b7c5c30c7230128b6c5c3180945ae0e9818ea2d311c45e351678a3e1532784c5b706f60c5c7844b7f84621dda5becde31a5e0a846fd4b7b96f62df42e48b7e96f716fc2e18b7a994f329c66451659b3e35840af8cd699e710f422845ff88e217fa678c505207d2fae28f8d9117d621e2602cc050bd902460488cf119e5458e07e820aa2c343c43b7515f849a0bc413f4bfd97fa2e428aec59318b945666c58d4f02be32fa86fc27d21330ba4133508f807e0f6c84c8096a00f08c47bcce6b0e2a437c29b4731a25615ba18ac3150d0636c223ec223067d017617681db22b2457c1be805d0e62022c23e90070f3521860968f7880bb45748af805d211e0e1c2dd858b10c1423e7af915c80bb017c02e81db05da11f41d0908f20c641028afc2ed20c921861cd8860a2bb11f4820515b836e07da398c1db05da1cc40459159a14a0e72027c15f009d3e7e68b85311d62007c0994cbd8cfe32f2285c5950a1535463408379078135263198f9e812302446788d49054a35428abc76f07fd45562c490caa24716fc7de505d955a07cc54b4bb188c22ec262fd12308b2317a104c0bb018a08227fdc33520ba3fea8a9c37b0b66430a124c87104920d7236ac1610daa3aea8a8c76f0805453e6638df5082237c28a6c17721f13e5629c8f9510e1452e74b8ebd1d09452634185b3063e18528a3c04d10d11a4e0f48692a28b196c0b086a10f5d15b629683fb0ad9052e19a814a9b5b0dfc11e874c908f0de419a8869108e0efa68fc67108a50eae17c83ab0e5e17ba68bc02f004204ca5e1c08f08ea2f0a683cdad1a3e341c14f8d1696ab19b433883be96772cec27b8b54a2872cfc5ac5141839243327c4c1d51f1144fe0ea8e66a27b3a4c287513b84e202d289cc64906e13c060e88f00a26b09c41df4f7382023a0a3b1c5bd0bd90d0e30d851d06862f52351cf7307390d762db853e8693192c55d91350c96191431785432272233c09f8e630f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48be094922e9f37330c7cd8fb4a46307a41c8522fa45e194c91884d4a46725bc2778b0ca46304bc9188be521d948c687689a50cca3cec84d8ff0934b14b429791ca924713bc4914917922e13bc4d24ff1866e472a4a5c94b150d3f4e2df87910f7a3f4c2f7451d8a3a18ac7f88536a45f04bc2c590ed17ca426c098811f239640e47fb880b04ba08ac828828b050210742b84a3b8b7228ea916c4c914e2398c3d387151ded3c962df8f24a45723ec2778892a45304fc914898712d607cc0b0522989de2c247798160a44f25642778ad2a10714b41f99082a03316fc80c52258cda19bc15d52238b924062544c1db172529165228a1494770de411e83171712454c15d494d951213bc4a64933926613bc51d522189923dee9108a3b15063dec3e7522189de24cc3ec894696b326342768b5892ff13bc4bf51e3865e2962846c8bf0716237a83dc4710bc52d4e55083911bb640440b1816503d2404a2fdcb3916a502ce2d9831b047a441464e8ff3083215c405985fb20f5416613f841f0575327664e828094e718cc5394b45823a21c259dcb3b09ea2d127adc5b1093613240a3845311b63d6a025c04b20b108661928287050a086417582e923c504ae0e98880823704ac11b811a8ecb076c263412b8eca04ac81c4ff5864a1a0c78d83c7039a0e842ed8261211a3fd218ac0c1017e030c10183a10629487e0608204a43b07a445e521b809a00ca41bd105047a0c6c41b4a738c6a18dc5394a858b6246024a4c94909de2a1290cd00509a9485e32984aaa42b1f6450b521380860a02908c94709de2a0a907c807074148361d0920b81820984807520984d60dca64bc5b7192d481e2948ba8a40b030c1954a3f89de28fa901c4ef11f9480685d822d1de147fe08e8f94a3fb10a48fdc8db0895091e06180aa8473091c11c8032a3f3427478851f78a5214ac8e551f59d1247d4214407b80f60a1a82cc0ab086641628fac8db089947ce4c481e903da23f28f8c4ef161545268459149222e06628f7c49f092e035a8f6ceb1205147ae24d85b1028e1be446d84531f3a31ca7a0c5b10c292d4e7a08b52a3d3059c1b651e79f3e429a8f2c1fd0781478e3418b550c19478641083729f6f02fc7db51df8cca18b283ac67120e9477624c84a101ad415e3389056a3b7017c16051cb8262472a8eccd5b02be33428ebc4c118854276278909ca3ab13c42208ac6a3a72c24277896a92eb13bc4ba51d183b6035a0c8c10f03212d8e2758b62a39f1a8c82251cd825a40da8e5c11f00653fee2768b5e82930c8c05a41258c9a098c0a481251ff51cc632682df05c21cc20a4c33d02914726096811d0065471e332804d0e0546ce74484289f1f04341b94f15872a035a68dc25b046e0a0a5dacff710d12c761168d1a955712ac55b4795839a1e5410244ab8956353234ec3791e3512ae34e84ab155e2ab40978f15216e13ac555477d963a13d427d8b1e8d3b43dc5258a97155a1ea455484cd119241745da45c787061df2255cab71a9a471c2558aaf14123d5c19091b3135912ae8e38aaf1d8e1e9438f8e6521ee2ad44118a4b14122a5c1cd863706423e3c3dc8c9f176a1a742e384aaa38f04bc6a651c5862e425468650d98b7e436287bd0f7152d08a611482988aa71dbc2a94a2589de28928e1c4ef11d1354e09f8d5e927f24fc2778a649a9b25442778aac9a3b387c6968e2f1c56357c68e8e1499ef33dc6a682a31aa547068258db0a37f10e442545f38be63202357cc470d5d3ace158872d9d661cb278aca4b135a3c545044e6d9cda28528d8c383236146f62cf91bb850609fc8dcc0f900f928d601b869089130c8c244400d801a28d2762c00d1d89062e006818aa233003488c48e3801a238a88bc00d222d3bb60068eec90c300344304249801a09225e1c00d1785202e006880aa00b00348024ffb801a3fea18ac00d06293d360068f4c8e4f00343934bc7801a2f1a87fc00d21fd40f6006903c90e300344384489801a12227d4c00d1f51436e00690da861b00341864f3d801a3cf283cc00d20f130260068c089f2b00347ca47ab801a1eaa81cc00d207140de00690369d1300347444ff7801a3fda5e2c00d17891fce00687f289e7003427940d7801a035a019c00d006546ce11691b2a36f0df45c151b59d92292a76dc5b91db546ce18b8ceaa36316e405482c0a1b31a7c86c85ee997b16cc65e510f8c9613527ecc7911f5d291e0068a468e5f0ac43978fae97df00f41518213012a3f645f74d1d89661e3208dc00d0256046a132c2651a39208608681548d2b443c0aa405b8a4a1a52006c05b001a20828d7c3cb07b51b761e586dca35b0ecc1b651a7845a33aa8d2c12909a929fe2d88a7ea34716f47d74fdb820e3f6a80ec0370dfd3f6e26b81809daf07cc28d4e4b87060aea6a2c6331a89391618d8cea9a8b16f45db4d1b85e233ae1c180a90b720b0a02dc4c900b5339e101901c835b06b46758e4b1ca1338e5bd8e4485cb0b948b441ad835a338c6734cf583de3a1c0728164800b38bc70f84651c3e36747158d5f000a335264ecff3057528d60458c9c945728ac76b8a3481bf037c69480ed1a35037e06f80e11be933be6cd8d2b032e360222bc46707d9026622b848d1fb6026206ec0dd1a8a037c67740dd81d2037467a449388ba17ac2494d8f9b5236942a58d8ea337) (ReplayFast.packedGroup 6 0xa24402842b21a6259a252c00b0045122e1fe86370caa1ec434b848b11a22b4c5508ec089171abc7838a0e87fb18dc32a87a70e2a3aec50343e7881a10446cb8d9907fa128a1d4d0f9049f103466a41ef863616cc2c28c9c83c30c6c2d990948337164441b413d85ba099a09cd1dd0c29005663e80150b2a07845248139040e221c6ce41398272078400a8c7d0b2a04bc4578a73240100560f080151296078400a8139152607bc53986550f621a5c3d38e6b025e285454388c303e62a3c72083ad05e2469c5c8401583c204f4908813d002a07bc0f08c7d027229cc32a87a71cd62fd43d886970f5a1a7c3c089490336245c44391a3075a0a7c402842b028e25320cdc37f053a29cc32a87a71cd61c645fa8041045a10243d886970f5e1a843c087ad110e16e41d683a905e20b2c0cd8687051216f44028c51085605940a388c4827b04bc00ac1ef03c231f4204813914e619543d886970f5e1a843d6868b0f4e1c54127801513fe251c40d88bf14e22a340f4869319ea0f9c1d68165069605841658039027a0f3a00ac24f03de078463e813914e60f9400a894887cb249c27789fc802b081c32a87a71cd61c645fa8041045a1e04420852108121ec434b8715045e22dc1d68d9d188e106c21084270f3a365c65b8015196a0ccc1f28a60849f07bc0f08c7d027229cc32a87ad0d3e294c127899d115e28044cb859b2346280a127c13914e6093a0f7c1e11491078e2cd905883c331f409c8a730caa1ec434b81e103c6165409791010fb2281c71d87db142d078e0f0812f03c607bc54f86af140d093e4c3865483df078c0f08c7d027229cc32a87a5162a2c5c28f885915f6404c58684090e3e04bc8498a151abe0cbc78f859b0842109c6a4835f094e129458d8d5b091632b20f1c1e118fa04e453986550f5a1a2c0f7850b025e305c12783e70a4a1ebc35087a70f0239ac79788b114222fd438c88410082078a285cabd025e282a0f1c40903c507c629085aa83df3e9c0f0cc7d03c2081c2ca85b50a161f644428d9c83cf166c7ad41e1827231f447881e112d9079649784ef145907860f785cb23a6102453986550f4e1e047358bf50e32210402081e1111613bc46e41e18caa1eb434583e7049e1ebc35081e5027e461c0b181e103ce0f3a0f2c13f12d2461c0b181f103ca0f3a2e5c96509de2bda0f7ca730b9a07bc91586550f5e1a8491441ef94e619543d6868b07ce093c20487af0d421e9473287a70f0239ac5fa8719108201040f181ef09de233a0f7cf511121078e09f918702c6078c0f783ce87cf14942e583e70a99173644784ef1575093e29285cd049d25ee3ec8a1492db25b44c5895d230e13bc47f496d92fa13bc5a348f1827223c44bd896d11c2461c585c1eb161525ee09c88f123e6461c901889491e32be44bd8ee311e10d762db824106ba3e1c29491c894171abc5054c17982e1abc5094c178fb2290a11dc2410476305a84ac2bb0586107c84a4fa7827229cc32a87a70e2a04bc7c0cebb14293d662c890ba9e5f1e9c38a87a5188e3c7a779c2451ddb2f5462291f692f31804225488f92f2223c756498d92e207cc4c64249823e04c41244c9387c6387a584c51f1eb1224e4498ef319262c2269bc5bd22ea1d8a398c2dd0e61339e1bd8ce6892703b4249493181d624c22c7c58f1f4d0996297826498bf1a044064ba386c6444a53ac29d1a6d29860288ba293f70b1c7c04105859a04124fbc40f18bd03a6074910c8e7b06ec39e400785ae001a498c1bb218d14f62c5853c8fb7311477642498fb6092202dc63f00b504e663e8f67016624c463e858b241a22bc09c89f7245a26767ab899c93ef36249164139926231f42c5920d081229844618a7502722a1a457c40913ee27ec45789fd027307cc2758d9d0cb61ebc3508195035206848a281651a5a360c09c813d1fa23cbc0c0520d816631f43ec858b14160e647048ddb027e424c6af4fc1863616cc5fa8687045a16ec14384230c1d39067ab89b89c7722c44cc8fc1141d362632d89878f4e1e04735896b8a422fd42d5c22d0a4746c42d58f9087b30f642918534912725ac44981f3130d24c60598c7d0b16081c6ce8f671316221445bd2210d5e22ce44388b7127a07ac52e4887910e13bc90e4887928a07cc4434885925622cc442893098fb194c26a46af8cb61e9c38a85210d5d0c2e03e830a9477385470f840b1c5512ae51d858b02620c5c25540b3825202ca185c261061609f2051c5b9014631f2670c021014e3baa2ffce4119c2103471d40b3a45e08f4059858b0bfe0c5c2558049008a362413e51538c9618ac91b903897e30b0c5f882c0982f46c46758bf186160a6a255c23d03363fcc25545ffa45e02cc32985850b720dfc5c48629041912ae5c4823d04fa010c03e8c17018245a2059d22f047a02cc6d68d050ca612ac2dc8bf1171204c48a990392376066c13784d507f615b42ff81ac993b32745a9c043058502ce9178a3b245e36b41bf823d099234143298631025e48343429105063602cc0a38ff30502183c21580610b7619543d387af0f021a845a9839aa41b41f43148b8898f716e41cc837f0d0a41f48618c7b12ce43ec27783909feb3c6c19285851fea4832918c3ad074e48c46ed5239a0a209fa47cc8f909d6240291bc3fb0aed48d619a864d04c60dcc0a78b9d1fed)) (q (ReplayFast.packedGroup 6 0xcd432691e0922f0bb49074795878e1e541df45a199d233142d08cec922b3d1422648f99cb637ac2d08e5691e3394c72785a11bd1230e7158cd50822385245cc13100f922ce2df8c049123110c1eb43eb87d622446468cd082df084485e816e903722cc7af85dd0252206c55a8bad117225d458f48b9a12635844618d511d2644f445c48c383b6223c45cce31080a22de2598e20916722dc7af85dd0252206c7af868106f222e46a883bf1d2610144618c1d0c4a0d4c87088b291733d7c3408379111e101445c8c1d0c4a0d4c12188b31d222fa245cc3790d0204a445c81cd078e230e13d88b2913b2cfc44e48b997260e8490f83c6916f22dc4bf8b48916f04a47af868106f222e46a883bf1d2644f407e8311080a081400681cb088222dc19a9138917304a47af881b025604a484981db111e110420288b791f2296409f8d5907c62b9a459c5bf184522be4258e5d078d22765a484fb228522466308c6e911f03547d241db83b61dfc06a83a09117023c22648878822365242cc50718d5211e7498e5c90373174324833510d21a04423839504da478240cc6451ec11fbe438903718611f8679086568fbf1e047d990108ea318c42df919a8e032f943f745cda13640da253cb9d101640f2218cceb23620b6c83843e5900a3ef41e684631875066e319863515f1016e788909d1e65005602d801514ad00662df85a4802b0054094801900b600540918119045a066c7aa89fc833713bc7aa8926823331145ea8119024e21c200cc0150252006402d80150246066a00cc05b002a0a7432d87a71cd61c543c0812324220f942908c951082129c1178233103225142668c4709da439453784d1127e0f6400b81e50ea231e421884610031129e27784a70c6a048c2668940894f13ac277865b0f4e1e0438a8e6b0f4a0a74091921107ca1f7c3f089430a42325411784d1046624fc2668c4707b2250427e833303ca005c2158751085e31e4278801885a73d5c50a405b90b2016c4bd42c1811a0224160405b80b6133400a41e59082404440282d30e01016e42c87d903ca18dc2e686570f5a1a7c34580151036311409184a709a221ec08c812710e22ea44438a2d00b615fc51e488789de121c72f8763126a245240dc1e5002a311408c812710e23c2a357cffb1321079640d85cd03ca1f6449941e58d5e079450786370cae1e947328f5090f7289449645cd8b9a216609480148b9b206c2e6483785e2323a40dc1230029205674b8813845a45c23fbc39918c517ce0f589c08b57149c79d450b90f613bc3fb450583d22632253ca3f126d107e5ea812d16890ff65ea83e7825a092608e8c4510e107be031842718d9078e2f98cea802b0ff452b81e31de60ff4285801503de196c3d886971166092448b82b1129909260f1801507fa142c0f7865b0f4e1ec4735878111661a5c90889170b622fd41d6829f100a04c421584510896127c05541e3802a0ff428582070cb61ebc3d886a10d2e066c4598d9d0b2216542bf8917127e16d46ca8d170ec2365c524840d05620594462419ba422245c7ab83e4802b078c124819b03c608f4059801500be0ff4285865303de196c3d88697110e16e41d682f121ce0b0c20f84c90b3e484a0cdc65b07fa142c00a81e303de02cc0cd82070f4e1e04882828900be16cc11e831b0586484444384c9100a20dc021842b071225e20f1c01500be0ff428582070cb61e9c3d687b11cd61c5434b881303c6129c68281ef2422221c2dc80a309921c641d6921705e20f9c16180431969129e285801500be0ff432d87ad0f4e39ac38a881303c61ec434b84a70a0a16dc02f888709920eb417890948a0b196c3d28e650f5a1a7c14e85aa894f0ff4329850b040e00540f788870992167c6ce41ef8a0a29720f1c20703c607bc6828585094e224c6ce4813845a09045fa834b13fd16ae40988150fb6298a285c12f0b56142c1fe80151492132432d87b10d2e1eb434f8a5914a2206c45c8f831139206e0f98c39056241522d5c5ab0a160ff4529899d13e9142e00a805f17be0d7400a805f17be0ff4285865b0f621a5c6c488bf150607cc53e83ad05e202a467590eb023a062a0f7c1ef03c5142e00a829d07fa204c40a850b14c6196c3d687a50d3e39943edc5bf1f6a330c7bb8efb0bd91a36165868c8a17017c2858a5f0a42196c64a87a70f5a08b473581e3094e07ba3cec3cb13ed122e4ae84ef15ad0ff61fe87db0f3a122a3edc3fd24661e76097863707fa19543d387151f01122e4c58eac87fb122c779848b0fb60ff486886370f3a19521fec48b0b22433c24583fd0fb616441038d9d244647ca3cec7a51cca1e9c80c87151d761e723edc3fd0b9b18dc32a87a70e2a3aec49543fd825e0ff42e6901924291e765228e8487fb04bc1fe45cd891616ae2c887da8a170904682805f03c5129e2cd8fc083c70c6c2d981e303c1122e24580b3094e142c09785ab0c6e2ef473087a70f021ec434b923121da434c2159011100a31c414f84ef1231142e059812f12ce194c869842b0a160e446a1450b993247c2253c4a70a1604bc2d5c8931d59142e00a80b30ca604bc26485ab0a15172e342907c8b5718dc32a87a7025e1e048828289100a10ac86990ec894f18dc253812f23a5129e32a80150166194c09784c9094e142e2cf8c7a894f1e9c0978781220a) (q (ReplayFast.packedGroup 6 0x23e61cc820721ee329c446459d86a60cdc09888f904fa15742ce82670996030406a84a3080a0faa2aec28706a618ac31480590aba16241eb83eb0d0a405247cc62b0262245447c492781aa481248ac92b0872212a47cc3eb07a22452478c39921260af48b984cb09823e145558937072213b4540431d889a2e041f541e1847a07842c2831c829722e402180f90182052a443c8871969206e06880bf06551eae8f988e08d5f0cac86e467d9a0e26aa2cec59f12ea46ea2c3d09b17ca00ca28ecb7b1c6101660948058842b07146c04059823630040978058825747a405a40af8b3a317202cc11f015e08544938059048a046c267812b0c5e161c116851d070e261432a87a70f4a39ac732898117ea17ec33e458797ca426c5da451d8a0e14745a0858706da09b434ec5dd0d39161e0b38155016a034406982770bca1a7228ec22d0caa1e9c3d28e6b1cca26045fa85fb0cf216fc357412b815e085402c834f0b0e0e1c1ca812b02aa0de41b9826d04d6141c02c8245060218b428e8795968238ba28ec6310caa1e9c735851d14822ce43dc469d96f6396a2c3c99702ce0dc2057c11b180202ba1eac1a908a102be09780ae86f33e3422040af842a161c08d84cf0ca2305402c8237239602bc1a7823d04860de43ca86670c5a0f548994587982a016411b91cb0236161c05990831309175e22089848a5b2db42778992815f04bc057443399e225043d543d387764292057c059182a08dc05791ca855733546ce815f1abd02be02c831105560164121811b0992133c1a78275086602bc11e83790a5902be1f988db07a61944057862c8a5b09a4188827704ea10a429686510bae41ec86982772266141c34e8b7b1682396a34ec50713023e6c44e88f88baf0f54255c0630c59016608d837910d23a7419b80591d1e0c9434e859b039a09fc7fa9098887310e41eb405980b2206c2eb8ceb04fe3a7419b88690956251a2ebc5d7084e046a40dc12f00b20de443485d71f3a1e543368f0f08a50166097811b1d3a175c31486250c560cdc60a8059180e0bc484d8765930a26047da8ad909de257a2ebc11b0bae0c942cd82868baf046c74e8869066e175c143827d0b1604bc4a345d7825e046c74e8625180e175c3cb8869182a0c447498bc50eca264408d8e9d182a189460382f1066e18ac20d91cb08820f5c2158981130a3ed464c8b6315b11d9608d858b0ec9175e2eb876590d20c444c88e9d066e305408d91cb07e610a483d8ca88baf3a74434811b06f20c5c7a382150bae0f041c3901b03b611044c089850f72330c44e45d78cda095e2108452842b132408dc11b0c52199c2eb8e9d04ea3be4857414ba0e20ae208dc5d7103612b41bc898702360d544349147066a193c13a826b1df202d40a58373070e010c03e827921f2053c6d682370176030c52384dd246a1bf43b786130eca095c4788de91baa394c6fe8a750429095e12b909f08161d044a28c7f1bda37646ff8b9f1a79095e6e98e4904ae39323b2ce591bae395412b8e508237261c3b28129182a046c01085d71df201f406080bf06460e8405a49879d1e3be42eb47658eca175c1bc8edf048a18ac0bb8ef9008a01f41918fad0a7d1d9640d85d70eca09e462a8275045a3be405a89870252192c1c390f9097e28ec90b8b3516621d2c59549878bae05dc2eb8765008e305411b834f06f243e48e58613130d1d9640d84cb182a3a742eb804520720cdc3128ef9103627dc4fa827f016a426417486e307420fec3b249f58bae011407c89f493ef3a742eb80451df2206c139827b0b3e454c05a82ed074202fc4fac17700f926764a28b7d13592526309844c915f121c28d45d7825e018c2eb43f58cd2114a057c02307ea02c413480ae8baf206c26589491b5a0de484885d6909f022404780bb019230322ebc99d12920de4427859f10d208dc40d8335228e30c47869133130e0a6445785d7130217745eb499d929221a440d9235011e434c4ce455d850e157413e49878896113433685b9122a3f124a4c9f514fe206c60a84bf023e261c4a48ec5069e1dba4a4c1291d3a3bb419b859f12920c444c8498787f6261a4faca7f0252206c60a811f13ea27dc12282371fee167c4a48311064627f47c28e8302a63d34263862307ad27f60d68aaa93ef30540948e9d1dda18ac19b8ff11556167c1eb8949237e06b24facc151036261c84d899d816626124bfc5dd12fd265e1b7826901690d666ad8e0506b2372a4c8ce9d05060cdc1334987934a3fc479d497f928a38ca4a3d099128e099a167c2d7059e37b24bec19717dd24de4be8937081a104471e497d9c6e33642078e3492f718f44594979928a45924bac13d050d25b622880a1094525a631091b6903704bc40d494d8c060a1a49bccdb0816337240dc129103622e419180f7126e13524a5c1cd0741252614290a92132251a499c93317c5250621f80d6926b250465f492784c6249a40dc12909aa206c7e78599126922468598890903704a426a881b0915251e2b880b4928b2cbc599494384f609bc62142a39b760a8c6ef49419b8e103c6e5493786f21a041e3493598ba0862499cbf32291221e4438d98925f36ac68482a31b7d24b66f98df1081a331a446d1c31119156e2ad91568ae3030406882048a5b14b42b88e2707ad24ae236884a924f0cd4326836f072a) (ReplayFast.packedGroup 6 0x9b43e9c70b06dd0bbe327833500b200cc523825b0cde0dbc17783728f97182c09781e70ca646923e2c1310f95158e303827c85df05442b140b985de02e23cdc2ab11d51d2e74c906508811abe3a58c4b0f89184640d90511fc644ac115460b8166182c09790ec8c171e6c11b822d028204bc02c83350d5e18bc32a87ad0d3e182c54f8add0c222b823cdc12f0f3643b22cec59d050d1f2e33585870ef11e6e0a08129023e04c409783350ca62f9484d91cb04b646f426490430c4608ac14b8f0301a21b923b2c27f084e09f20f4c1f303d11abe8ef8f0d21a5161e33886130b0d18462e18faf1369182e32a8bbd0f4e39ac5c88ae48bff1d8c770882e8bf317b424087de83d307a4490437f914a13bc4414351a1f62a72193cfc915f9090e121832703e6263a193c8e7048625ca18ec1930bdd0bae2778b7485c7035413342479d3e3e4211ec247113508965e090b30c150506094814082af10bc475414ba0fe04f20a0c141047a052c1bf838105c63d6c02c8015028219bc11e867106a20b8c1938381040e04c408f8f59069a052c1cc866b237601f409e8031044a132c0ab840311f20c742ff4225844a0e64555903109aa440c2ff42e38262052c11e81410cde19c42cd82e321f209ec82f807c85c701640a0823d0b3200541a88f5906fe0e041cc90310b362aac1038131069a052c335866f0ce20b8c1758611225a114424b842b0bf2329c26184d48bf324445e4890e898745cc2618e2485d7181c7a38fea85c7166c2fc82e304fa0bac112826685c717dc49b910317810b7620e894282970504337837f047a16140a583810ce20d44098832701563fb20a5c1410cde206411e8585070219ac3388059069a0d4408f8131064e01f40a59218847b0b8c2678059073208f402c814106fe0b8c33883510b160e0416e8f9d0cfb108c22942dd850e0a0c16e859c8cbb184c01945d7873208f22c3d12f0fd50b8e0a0835105c515b677f845085c70b8c2b68141069a01641cc837f070219ac3388129040e424c8d285d70cba329c446820721260e6465385871f0a42cc8298881088219f232ed0f71bb617748498207063a197c316918b07d645947c290530cee316a2ebcf9d0b9743e422942e38ada01641cc8eed099600542ee903105c515b60a0866f1032469402c81410cde20642b6459d9e8e0cac08084528b0f24dc202840301aa030c01886ae8adb00541a6866b1e7604c408f8853101515763b78e8d1f71078665a81e11b2914de06a8ee48977227464f8b3a8957147c2a68b8d0a6d0eae8138bf6828304bc0a043918182030c2f2435391ee2a62184c6550f5e1a840b142e38b3e338a09ec287027a0a0a0a0c12902810916489890f0e96242a121c1eb03d22c420a0c141023e01642678245048608dc2c380151309091e48181ed11cd09161a98141099e0914123859b063644147f9827e848b0d4c31481410612108c2108245050e040417143098282133c02c8309084e0ce61cc833785263822184c1410992133c1a98337061202ec06080bf1f6e472c3cc84410722166c19c439188520a0c1f9826686730cdc2c5826704fa0bc43b24309826202ac7f582e380b20b8c141828705ba0caa171c3530282133c02c813101561324849820707320cdc2c586af01a20354287879908821d94178827d04420a4c653892a85270054818423d8bba00548188b7b1c1507862068d96828301640a080bb1172052e5f28bdd01920314103850d0296316c5ed883a82971f4c27587ca828305045c48337239618a411e86250296078402c839906720a4c265815711f20b8c1f583d121a6141c18488eb1bb6390c71c841119bd0c2614984cb17120164103833902ae18a4155866120f90b8e5c48629047a18940a581e10c5624542dc855d21290a4e5c482478c5201642e54141848e08dc12191cb005e050402c82931f3a02ac77785870b62127c0a9844b11f23a7c1f54293848e0d3c11b82432396050402c8207075643e414986010c060b8c1848b8309a90c261cc801509960c7465388d885c700bc0ab8153200a0344854429387320a4c17183890612065c1c843ab9fd6050218ec2ab1bb5091e0a082471172010c07d8fea848f0d4c19b8629026209147f58f4701560a1c13e80c118050916300894c8283091445c80bf110215b411b91cb01f609e402c80c3002a0d3c0a0879b048e10141cc8e09147643da123c4cb0976175a0a0c39902823822122c0590ada091411b82430b3a23e48e584ab0c42188c3cd83ab09961974339889107d60c7412384048f37191488744ab8ada0d3c02c8245046e167447c91cb0732081c25583ab099605041498ca70ede184c1f590d31f0a414c33ec8eb19be38e42068e3e82830e4427684ef0282184c8698fc912cd0eae10383ab0b3e0aaa255c9a5095516768e5802f02ae054c2618f851dde0d3c1fa89488757376c00a8911115a226c489890311ce16fc0f683aa8adb0d4c19b91cb0c5604c42ce88b917aa010c3148625045202fc3cc80590f3603e407d83370ada0e643cd80bf0182099c8dd859f09963edc1bc867d11e124ae6a588eb17f2379233ec207072226ac677867716f915b602180bf0f3201641cc80f901f615b426a8fb706f2162433e88f1a33e2274703456da2a609cc2b6459d86a60cdc8e5862b17aa016400a88f10b3a)))) (q (q (ReplayFast.packedGroup 6 0xf0e016833b04b6410a1d0c6851d5d0d267f48fd0862b0054005c029001508ae2bb841b0add068e78e83c08017068c005822b01520df4341831f0e663cb40cc422b834608ac0fe800b0cb61e9c3c085b91f22320483b842b08d6397418684c9185233ac144822d100a2854372890f0e9d08ae0d1800b0ca632047c8846b0456132442584a3185233ac0608f288457320478781230152429482683a3032a2c1c20489210383367466a82ab1abe34b40db8a348017068c1be8653001607042d8868323021a1c2d881a9041e3fb47f58451160e39ec74f84c683830e8c32d81c10f4d085627886a48383085447c890a835b244c03e400b8016068c0d681c1099213341be812d10da1a0c18a873300fa12920e0c65b0f4e07041c388f9073608542df89ba835b18c40d1800b099213341be812d10da19543d38e6b093a06b434183150e6601f419283c30ed60f7a0d6c00b034613242999217099a04b4329859f0692223c773822b00fa128c18081ad220643c420043498c6219540e0c1c10f4d08ae311862b0c4e223c77384a300fa44440d6400b8016068c1be822b0d06104a115c65b0f4e002c0e0c21503460df447c89bb0b7e2452005c6530346002c6008b068017245c32986310caa1e9c781800b034621b408e812d11c608545de822d03821894583834907420ba4115803307e6322a1a4c6530c6219543d3821503460df4436800b177a07045838349122e1e9473287811e06076c1c381d3207e06c423e866d076a15342158445100a361c14f8b8513751536225842117ad11f631886550f4e08543c088410f4a39943d6869f03460df41d184eb0c7e20b480387db0c150706471811d122e0704400847d0c5907062b7857708362c1a005c88f03460df482081c10d061ccc192800a838318c432a892b07461d7c31886550f4e39ac0e0849c85ff06a4226410380f2040a0e0c0410a3e29cc3d6869f0d161e9c10a89370b7a35144088d370ec607042a682c701da46bc17f87110e7524de3d389bb200e285a495c7a71426401c4db4215942a401c4dc41c18f02401c14f8fbd142906f60de82151a7d06f60de81c11ab9249621d844c8e4f201c3938e27149924862108c80922b1e9c3d6869f0f0240442f685ef08561204178844b0cda0f0a489c0fb1db11a1e3108672893b2fd47208a1482070284191849d020512962c2830083470054489848b0fca0dec76387ad0b7243640d184ef15b1068e76387a71cd6122c5fa822d0fca0dec2dc87810f5a1a0c18f81a30d0e0a242dd880508561294399491389161f941bd8ec70f5a16e486c895f06f616e418f86870b761724845858512b524461c38f74921f13ac566490b9d8e1e9c7358bf50a421eb434f8781137626642df8fb5218208bc7eb85ec91f33b1c3d38e6b1eae28542908bf50ea2285a3f2c02911f21f9427789b28fcb3d5c3f248038b76200a481c90309d613b4490490393b213bc48f48f9923223de7ab89288e13013438481328e8b0e1c3a248f188560792473c2630a6122e61928585216110ce015843290033dc440047ed8fda4672456c05316e5218608e8860913713248f5470380521c0a448cfcb214503ae0758c0e8f9f0e8c8f947c581ca27ea3c3c1c908811d3e7688a868e0f030438383c28e9b0df4861409981c202623a4c6270a7d1b963cb837885373fcc8b4829b005a1b922c3c58723bd1a8e812910706d905b605a816d06d919760fe8dae8c830c5c005463f8f0e28e2308c0f90585182e3e78a588b0f1e641bc44c3a1c61cd224bc35321ee0f8c52a444f842242f43a442ef9676170c44e41419d12114a098cc111a3904a6226843b01ad0496745877880b3016453c863f152901663208643169d00a60a083350052098c092864b06de01646608029066a0164325826306de3c5c0a886a3029e04c48024125805204943228141066a098c78b810d02d6410a092c02900b204a43328141066a1934131836f1982049419a8f170c9a0dbc0eb8237878a0de2094c12f0c1500a601484cb025e05040148649066a36b43a7811f026204a4821825b0f8a1d3413690cb0cce1972058cb5909de13ac4c140ab924a13bc4f3404b887a10d4217902f034a414c2274029825e1844058889110a60504014874d026202ac134825f046e193c77985b1066a36b402591cb23de125c896845102a2179c309800b160502ae0a0864f1de616c419a8dad00b20dbc1b9870b19820544055804b0d46125c2618450805304c408f84cd0282193c7798dad03ce16c419a866b0f8a161c01482ee912304a40a086111b5a079c26a46118c2208dc305909b17ca472a446cca10ce5184677981310252050419a8dad00b2182c84d8be52396096c308876523791976336913320ee19721d4ce1f1c2a0ea451d4819a1f233523e9c26b0fa601f2176c2ed0e951fae05d807c8f9709ac1b64563888207641bc44ab87c612aa177c14105de43e42b1460b81622612175c2eb132902c60588dad028102ce7758049225a02ac22580c31cf102c677980b302820cd430580590f9602c4014802b018a032429891cf186102c6266812f03ce193c2d883350262047c02590f9225a158c01887c508a21d3430983010c0e09b4058836e8ac700cc7fb825b0ac6346a025c11f026204bc32785b1066a016417780310f8a3fac3a680ab0096) (ReplayFast.packedGroup 6 0x22b2098c109007200d400380af084e09fc116812b072a2084381862f0206141c28e865708aa38ba084c039006a001c057842704fe08b4095839511020de42838985076238ba01cc035000e01e4039825b04be00e41ca836106d21b8c06b862d1f3e0474019855d0846184c60085dd08fe040c283403984d609cc12d8b55016a059c01c865d0a9a06840d48423083a0de41108507026100e605a816704e6097c68b913d1d2645042208039033217942118e2f1c6637e471585eb113900e612f8221180204242f281bc800f00d4003864d04c618fc2c583c3062e0a0c400824a800f00e40a08035000e0e54410819d023a076413b8103032a0ecc1ca83a30a0e399c1db41d9828200d401c8007072a067408e88210506040c1da8e7309120ecc18883250a0e399c8528e89088e106c252419d91020de4876400786460c9418b82f1015e10241b681671042158c08680d303b239fc0ce882d0cda08dc8fe8481082a001c28e86db113908de204841b000e2d0459d889d038318c42e18bb6800f334c6cd8dcd1c6238740718006833b034c68b8f530266013414190850842113201cc14104d209c412d8311062e00d4110819d025a04740198039072a0d841b4876f236500e6096811d00660c9420481c101a606cc0fe882d1cfe19b402585071c12367466a8de11b7a38bc71982d101c6021401c8469079d0706096811d00660c44191848910420fc483588611e9a10a20cec31106460c5c7a9819d072a47d20cec323062e3d4c20483a3046e09142b18d9d038206746964245832238246ce8cd51bc236f46968d8301c625f211bcd17064a402c749913d02ce1d9473f8109037b421414d4141806a02bc11b82850b3609f41168141072a0e4c1c384091042161c0de810306aa141c12286d10c62195c22acd57145506f64108797040606a41bc80d70a0e11540de85fb07622d022fdccd31b9a37dc69582c901ca02048644587845a22041bc8387130a1ee41d8cb3b1cde17ea11bc1410dc60da41b0825b072a00d41d182370f0e0ec40ca837d025a0474019855d0c26466414384290c16414c795842f034a0ede0de879b042d0ec60a0836906c2261a122c5071682316c122423782820da41b0825b072a0e4c01a83b7076239a411b451d8bba141c5a0851c846f3d2c3058287130e04b4101811d01ae3a342108948828302d48f4823702810a6e70f8e2f1abe2f5c2598ac0846f02d432e876521d9050601a814106f6097c5aa80b5046e161c0d4829b057d161e7498d170dee0424214423784da34340d48e930fe505065aa80b51e960504069865d0392073c68b8bd108a1050605a8f4b04be2d540a041299b8e11946e6403589aa19247648f5f0b0e0e5409480350bba242c32082368ef3141c2ee89450efa38c211bc64906e63b247af85dd0d02461483f819507860e8c49b88051022141c5d281bd042e23ac59d889d0b86459210bccd31c26366c62d87c6806b3b247af85dd0c8204a43248587072a3d7c4858373067a0cb47648237031e141c1c38c5d07461de419183b304f63d4c0998035042e28ac1a38ebd0975085e0de8cd31b3633bc62d82168ef304a43bc907f0186161c1ca81290c923d7c4858373067a0e4c06b807102651de64a0827c8253161c1ca839318ba19241e18ec91ebe1a041b0827304da09c43bc918501ae11f42ee9151070e0e8c40285070c5a3c3423f848102520a366698df701ca0a324c3cf9f0c591de63248f5f0b0e0d841e18d170ef10a8e1f589ad128a1df41518d2e851b0c1c6fb8ddf051a36ea4c1c269057d25d61eb8ba7098d24461c180a91f22012c0d88b4b0c2520de41b891092e7199476d491f83160ae2489c64f122524762db82411e123fcc8e2457d923e13ec48e453d91b642cc225416d980205b2293c64d0a7a15f4293894d8cd218b20b6c5790b220c94341885d1e3211c42f386cd2082097c189816d201d251e4a3852b1751251e9039118928715fc293920720dd244676387af0d1e1ee448888ae8f8f00ec10b457b8c9215ec331866d0f8d250632484cb0786182a49bc64909960f0c096824a925747bc7f545f98c9a17e22d2d1370b4924868f78b21089924561ca815106d9201e32482630b120db4815912b197615bc260880702a9190662f86411db5244e19e9072921f05440e78b1892171a5475881548fdb1fb41bc45878996242c32483c318ba3d7c0148d170a62243c2b1858706da1d9489d490f92161a0462e8ec9015e141c48780b5078209c43388f2310da45347c280d317a2112a487c5711d263974842890f0396112c1b6827116a9243e24487f31a3e0efa11bc2370b0d242e340882d06fa317489a886c8f0f19b433883c68273166c09c4765a27a1e1a381c12d0e061d9247ccc4d239921b68158f8a846f08dc6664129967645bc44e41038992201412d836d07260e5474483790dca06940818128905b0df41ca91e4902346b413e44ab846212aa2b1c3c50ac52016096811d006610f42178435205e0694829844c9003162c1318073009a0a0a3b5c33d021a185a3a7c4f717d51cee21684508c7f162c879461784c63c5a305c04d049517e678b810d208515361bd82bb058606a482380b4894b177423f449d811a022415f423584b608d413f447da08e3fcc1b744138b7e17e2200c0d101a6179a1efc08d0c2d)) (q (ReplayFast.packedGroup 6 0x372415184ad097a353c80485df1ad50a8e8848f891b8635ac1d2873e81631a9c793808101d2370c15184ad221237340588d4f02d620820bfc0fb197e03d4684803701fe02fc0ae9159104212b426084bd1b8e04a40bf911f0d4e3c9c151c7291b8905fe07d80ff22b202fc0ae8821098230820bec0fb197e03d4684803701fe03640bf8dcd02fa3084151806b083b05748019158854705f46e3846702fe37340808dc1059a03ec65f805101ea342404080ff1b160364353841d0d3606d46b5417d82fe37340808dc1059a03ec65f805101ea342401b80ff1b1612e420a843f085a3724231817d1ad6107439a417f8202370416685bb01f632fc02880f51a1200dc04080ff1b16036405f8469037605fc7cc86891b9e10841518c211dea10fe07d80ff018602fc0ae856b22b10a8e65f904902ba456441084ad09820a8c6e3441d8d522d4435381011b820b3407d8cbf00a203d46848037010203fc6c580d9083a03a434d8dc3036e353c089c113012e06545e5441d88c637242718e9487f740a476243f9997e372c2088dc487e30af48ac43ed8a4202a422984810b490f76101800c879f16fc2738f76876f177471943b587660b8439343b399d6460c61443b1a40e08e485d4395a3f241a20cec19d232506f60de87aa86eb046426a4373a06e0dd2180c6210c4e18a4120830086cb44a476a435b9ce23b7218ec68323110c665c287c10d3e328c7e1831d11650c468ff80cc861318ec2df8f64860f38c445b8d608603253429f42fb879a2ec47ea809685a311bc8e842cf8b66392a15ac01f21550176392805c856721c45d442a38e520fb470b854b1b890a6e59284d4852308b48af428d870e317a137c63d06b61b0c7614269865e0e2c5ca41798b3221dc0bc8218848b16644994237a00e3f6211ac6c10f79085e4fc8231133d07ae00d87ea83c306ac1c241d9859221f20dec15d13121f3c585419d931a07ac2828b0e82cf0c540a0c64d026104d61908e6c82630c5432985b1026241dc47141318b0a098c83185b1025a048c0988301083a06b2098c12d0b0a098c83185b120ee18b481e88f907a20f5c1fd8b068257333c66984e11965042611880291409040e2ab8bc081633d2479384b308ca43f417d40af807601ac00480e31b1901a68138e5c80cb101420180c3223500d668b8133206e3e3a002c00509aa19247648035100e16242fc862b18863cd47b483f9215900d600284d5005a00d4022807d017e1c2c4364035805a001426a80350c920f0c764806500d22014757866d0cc20a141418319056615b451d877880cb00b400284d50c92019468b8069015e062c2628f8e815f1354141827d0cc216e473482b51dd501a632483c31d92182c13e881b1fc621b2032c6490ac60db41b9901b1d9a110201ac40501aa034c1ce886c800b001476484d4800b00d426a864904b600b42dc80690cc619bc032800504de09ac5a940658b721354324812d023a00cc6408f851dfa2442002c26309aa01a432486630cde097c01680051f0a208403284c5016101962dc8263014601942b640059a2e100c10384d50c9216e4229804902660434814906b20ca0012034c26309aa192412f802d04e609c41368ceb1a2e100c0578f8520a620840348049206e02c61ce837080d3208467582070b720a7416182b90f42140c61b8c3d06f201a46538c5b0efa19dc611406991d6334c6958cef00d102be131827104da33ac2dc84d50c92114c032c049016204ca01ac03500ca010c26a86490cc619b42e5406589aa1924331866d04be096c01680650c160a1c19581011db1019612f825b005a1924331866d0c161672027cc9102be10346ac403584be096c14a82630b3e1924136827104e600b40578661016220142ee81950c92141c3bc81030c5a0cb41b083650212013c0d78673088e112401a914f068e1c4c732888700ca141c2ee828d11d614548b28b711619013e3bc85070bba04ac7c290b31cce308c49687e903c204c41a387131cca013c032c3a50976381a027c507137e085c6528cf711d6019402741318a0e288c51583a51c0d04ae28385dd089a236c15141098a0e177481381a91cba10141514103a3160fac7c28821073a41aa058c33d1d6902be12f825b052a098c2cf864904e209cc0168d17080614c42ee862d206e01244ce83eb125a3e143f6896701620be44814035942a28ac183402d800e00d40168595081214cc1d183550a4e440460085dd007242ec6e78e151c66378414886f310fe151c38780af04ea37e45cc84231c5502be66a803b07b900e68279238806b001c01a827304d642ea01ac007005a165420485332176335470a8269007637e4072806d0d52151c1ee402d800e457426a4007806a001c039802d189a098c81b85f8805b00d40038073015e00e418b832504de09ec084836d072a00b408e8103091246341d983af06220c94283904b1d1206c420e85dd088e11fa016c3b3072a09d409988810c1200b41bc84dd0a0e38bc6c18d2d1b3a416c0cb857c821309d40308409026a20842b1810d220e034c73f841d02122d044758631061104266e68dbb1c62387436e8e12807300d46008035000e01e4084811d0072109c13f812b072a2084666839301ae0e8c098829d046a062c1f88423208e17744308475087e412c6e78e2f1bf2357c6b98e2b059e) (q (ReplayFast.packedGroup 6 0x372c0778d091b8a306c35c854901f2370402e8003022601e46c581b90c56189408180d9017e30b46e180b5058e0e9403b896503ea1a543518d4f027e24f202ec0790162017408380ef218a3b62083c05d1ad606546e28003022601e46c581b9020602c46e58cbf043602bc01d87370d4e1a44684810b014303cc6e083a50a12370c26b8ba30302041c6a7405d832a37140588dcb00ba32fc10d87370142342202ec1951b8a000c08980791b1606e43158625020602c46e580d9017e30b407c80ef1b82342401f8c1b031e1ae435d86bd0a921c442d188171ba201746e183a5059607e40fa830502ba121434a82e500dd0b1e6e08d8b1b8602d44b141b9837206dc6e18ba31a9d086e03c8113000618ac31280bf185a057434a915880f302fc06080c30fe6342407b8cbf01762f146e0800300f20a7415282a11b5636fc10e8294836b135c0da418f80061894060829d0542063a0dac7d71b91044e0da81130972371a089cdc501de342401f80b11b9612b484f8741086e2d4408941b5895a37140588dcb197e12e46e3803b0f39063e4488dbe82e332fc0818864822703bc68480f71b16036405f809702e206540cb84d701d3063c6b540038006044c6e381b51a12086c6e280e902fb109c6e740e98162372c07c8dc1020603a46e885eb102e2ad43ab860f16a205f2074c0570162372c22c80e91b860b1c61f40e981ee362c07c8dc1010203a4359817d1b9d0b1e1e5810309ae0b1c6b584e31b92033c2568fb6858f03dc6c5810301b2065c847421b836a34240898dc7197e02c46e58459020603647e880370d521ac45a885a3012e13bc246417181b202fc04b8c7902e106d6001811301de03c420e8dc502ff03cc6e080ef197e02c46e58dc708b2040c06c80c3018200ec10d87b700d6150c35386b10d12168c0bf85e90bd617846e8417f8162372c793909f095a03c46c580f31b82116402b810301b230b42478dc91f1235ac04181b501d244847a78dc31ba205fc6df421b81de03cc1424113985a030c0018dcf0972106c2ad84788007026400140fd883612fc2a940999b9a02fc06080c30162372c28b8d8b0fe6342407e8dc1088e02fc06080c30162372c28b8d8b0fe6342407b8cbf00f3040c1a486ce800737340018dc700f2342404c8d8b01d703dc1f740998102015c0588dcb08b6040c06c80eb013202c46e5845b022632fc07c8dc1058e36fc1fc875716a21ed48c18daa822702c46e5845b020603647f0806103be040c0588dcb017e3e64344904902ba456441084ad213e371204ccdd10132370407c8cbf01fa362c02b81030162372c08984550dae1d642ea821a88ab02646e080f9197e02c46e5845b020603642e28fe10437040c05f8f990d12115c8509049095a353c0ae88208227362c04080b11b96116c08180d901d71cf476a40998102015c0588dcb08b6040c06c82cd0bd6124c07587570eaa362c5a8869b22521bc407b81c51b8635ac65f8d4f006e044a03cc0ef197e02c46e58dcd0206371422d911c800702c46e58dcd08b6000c68480ef197e0fe43ac868900f1000e6e680b11b96116c00186bd0b460fe2001cdcd000611546e483d10176026465f80f91b820b1c6df8e9f0f6a36ac85c821b2435117e3448fd088ab02c46e5845b020602fc1fc87590eae1a2421b8b5108aa370407980fd01f2342465f904902ba4564260882088ab02c46e582cb1b8611546848dc50fae306c26b84e1032a45ac6b5445581de32fc0588dcb00f315546e240038162372c6e6845b00f2342407780f107f232fc0288d8b0162372c22d810301b21d5400186f102ba45646b584c107890fe608180b11b960364246400380a21d643aa86890e7a000c03540798162372c6e6845b0206036404080791a9e014c0e28e8080f302c46e58dcd08b6040c03c8d8b01ee407465f43ef997e026601b80b11b96116c08186fe80f302040588dcb1b9a116c08180c107de12b41fc873d00a2000465f80f91b8201e46e48099088f0a74152843f854236ac4228dbe80f3014465f807908590fe608180b11b96036476a43ef9b9a06ec04080b11b96116c08180d91d02040c0288cbf00f2130442d42e580a6353a0b8c2a31b91040e6e782e5081202c46e580c302e2040c2ab84c109720fe45c08d4f1b9a03e407780f707de014c6e08d091b1605f4359873d058e094c6df41719ba237140b88dcd0162372c22e80d9082232fc07c80ef01ee37046848d8b0bd605f428b849082e302c46e5845d05ca102406c80c3017e435c25c8dc51b920ffc2088087005e008465f8e9101f203bc0b88d8b1b8234246a7817d059a014c0db8faa85cb02c46e58dc7081637120bfc2e50aa21b320bec7b504f236aa058c0f501f6342465f817f0e6a05f46e880fb018603040588c211b9e17dc88a42a3832a065c6b5810f0e0902c60be8dd101f603fc6c58101054602c420a84471b9210fc6e684b902060a12223c10101fe362c07d817d1ba20a8c058841507a21394142443f81fe362c0be8dd10546036407a8d0901f632fc0bf86ad0a921a9c02880bf179e10fc0fa8195032e22046b5443f820237040bf80fb197e03d468482f309850a8e0dd81b9036e37346e18d4f097a4422058cdc70d5a15243538f4902fe05f46e880fb197e014407f8d8b01ea34240808dc101b202fc058845f0252) (ReplayFast.packedGroup 6 0x3e142d881990772370401e86cf0f6a10fa01ec0031b1600040ae80611b9600dc10281cd1b86081c6168079197e3e142d883b91b820b2c0b48dcd036601dc68480db00a20204359869b08d2373c7ae8dd0806f06540018d8b00c2372c03b8d0900f232fc01b80db185a06840d58d6b1b8a322401e84090dd100f603b8d0900f232fc01b80db00c2372c0008e8309463734235803c812710846e7407980c23c3c6e540778006362c0d480031b160574000820500f232fc02880611b9637140018d8b02ba30b40d981c9039e07346b58dcd1b86020c3b68dc1088a03941658dc9079a118435a8bb080c3024c03b8dc700ae01840018d8b02ba00041028207036607240e781cd074635ac6e68dc3010602547ce8609053a1a346e0409580ee371c0018d8b0002057404982050396353c0e78dcd096607246b58083039a370c0d98e93040e15c422c805700c212046168cbf126a039c7a582b70332370408282cb1ba23e8c2f28f992249024e03080030352362a03cc15d02fa010a03bc0610902000c6c5815d000206a40b4807707a211cc10281c917a101de0bd8f4a80db106c6e740619b8a3424070815d00020184204840b0822371c65f8dcf04f201f413d8dab0042370415287b509ca1aec6e88711059a0c0a030cd090902018403b888b197e00fc0018d8b00da155437f86a916a213bc60d407780c232fc6e08d0908be1adc3ac86cf0f6a205c14e82a11b5637441738dbe80c334240308021008e36ac6e7803f084e09ec6e087b50d6e1af439c85a3102e374427291af1b8d01860ae806080db117422d8dd118123732001c15d000632fc0228061800205f403e400383be05740309159021a10746e6800300da13043a98155078a17e40698d6b11b610146e28dc9082a138436c8dca80db01846e28c211b8e00ec071805d0d5201b202ec547235d00f617d8dc8800701840ef841d1b9a06ec8ac810d01c601440ae8001185a189431580031a12020401b807706c60cec19a8dc31b8a01e40498dc70252017401e8d6b01163c043d181d1078a10bc0ca84331e9a12b404a8ec51b9624bc3c6403d9b9a06ec07181970079017606882c50d2a3e8c2568f990e5100f66e180371b9a014402e809505aa00f204ac081052a42d414e8dd1012a0b647d54093821a30b42608155078a03146b5819705f637241e888db085a3b141158dab216a2fbc6df40799b8a00dc030840918421044260842d1b961c8c1e28dc91a2e35ac0ca82fa80ef000c684806103be10748ac810d02ba424c3a984ad1b8e04a4610805d9b8a003e1e580b707d1000e315806103be10746e681bb22b20434071805102ba000c0eb81d11ad6003c849875300ba13145ea84c909963084555405d8252371c25680831b8603440248089032a01741138033079230841f48f991f460b2c6e082ad052901766e38dbf0ece442c0098f9918420fa2007c1d11ad6020c0eb8dc301a201240448dcd0376043419d8335206e054409983c9032a110400782d5007a2ae42708dc907a2371c0948c2117b100f627d808303061b8427f400f855e0a52001c049011218ac312841d22b2057461683f10d2a0d8c19d8373095a13046e1861f0792371c0948d6b010630841f48f9922163e8c6df82d9216a3742000c0bb017e000c312807900023424077803d032a003c0ae83f1066a012401a400f800234240778cbf00a203cc6e0800f1b9a01e46c581bb0162372c28b807708b6000c08180d9017e219435386ad0d6215242d18ba503f61b5c6b582f50de100f60008d0901de32fc03c80b1020600f4375868900ba02bc6e2405d8006000468480ef197e03cc6e080b11b96003c6e6845b00f2362c0dd803d0a92024c6df822700ba045405f80c102ba0fc419a8049052a027c099403d8002342402e80f31b8203bc0078dcd00f2362c0dd80b11b96145c00180d9017e24c40fb83a502ba370c1b183f08003003c6e680791b1602c46e5851708b6040c06c8081091a1d5c3aa875b16a2152404c8931012e000401e80370e7a36ac65f82751b820bcc04d409980f2362c03b80bf032a065c0744079817e030406187f31a12003c6e6809901d501de00784d7088201dc0ca8003017e1e6203bc077001e026203bc0791b1601dc684800f01d6373203cc0771a1202c46e5800f1b9a116c08180d90a2e37147ee8c1a80ef02c46e5800f1b9a116c00180d9017e03bc07980f1197e37046c580510a2e017403b8dc3016a0e9416589310dce215c8944077822a06ec5d18363095a054c280815d0ba21bbc0fb405d8162372c0078dcd01e2362c28b80ef01b2353c8ac915b0dd61a240b8400f8006040c0588dcb022601e46c581b91b8a01dc65f821b015e00ec35386a902162d440838d6b001e306c34880a11a11003e089850901f2342403c8049000604446e28077043605fc08180b1197e02bc353869900ba372c05d84d70fae37241e89039001e04ca083cdc5020602c403c8077043632fc05786a70d3201740018dcb017e045c0c68bed036903e66e28103016201e403b821b197e02bc353869900ba362c0018dcb017e065c1518d6b1b92045c0c684d70fad01de02e80791b16000c05f80ef1a1201dc0cb87991ad501de6e280b11b9603bc684805d0006044c03c8d8b0372306c359810b00ee2e8c80d85091a9e3f6c6b540778162))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc29a89b31d52078c1e583cd12ae13b42688ad7119e40441f28693232e0bf425a85c1038e1b24743404f809e00dc03680291076165463684c9128e00b2036c029006e20ec87684c90cca1344003404f95b218c4083806d01ca0e6c0d08387009e02d2083c4c9006d039676387a51cca2aec03686a51eda4752036c5bf15ad013e1788bb6806f005c868801715aa013c56c8591006e2b6c31986550f4e1c5485d822d00520d2c507404f806e2b6c00b86330caa1eb434f85b50bfe2b5a01bc0170b26433c00b85930996041a00bc02915a6283c01b8adb155a005c4678123106a196c1908f570f4e08cc8768e6b0e2a1e041ec90e521a623c456b401780522b4c01b8adb155a283c0278a9d1eae196c4d987a70f5a39ac34f806d15b20c841ec822d046608bc0f1865b0f621a5c3d786a10f4e1c5435588351072255c8cb90e50d260eb40b08017038613b435b86df0f6a06140cf406d8bd22ab45698029141e00dc56d8315009e2a7432d87b10d2e1ebc35087ad0d163d5c4d98835107218c418d8f55045a33ac8778957232e2b5434983ad02ca0e3c1c680e51646174c1f09166809f013c0148ad3006e2b6c507806d1eae26ca036cad3006e2b6c18a85b10d0620ec5c5880d039a0e1c1c991ef10060e6a027c03715b605740148ad3062a283c7ab89b30b720c5c190822d238a34341318043051d00de0148a0f15a6013c01b8ad909a6233c03689b304623d7c56a8777065a408c071c6490d5d01b61bd85b90d020574071822d1a1a317c5c580a3015201b2071c973158e038c3b88e6515ae0c2408440e397ea2b5a01bcad31d9200da027c4d30052013c071883b22aa199c08140e395a600a45078a9d155a013c7648ad915aa170c11b89b301c604262658aba81c716e42e18b0901c61dec24087df15ad040e2658004809f134c0148a0f0996013a01bc1030052283c2cc8037183a191c269804e806f00a45078a51153a2b5c01b89b3197a0c6c1d989571c8e134c46740378a4200a45078835107208c401b4103862a2b6a027c8cf0206013a083c4cf155a2aec41d8ad507c6041c4a388ce820f057470f80652166230a027cabb14a204fc0ae804f02b2355408383510212255c89e8d47078202d41bd8ba11e8e449a084c04f0a0e294455d813f02ba05646aa8351020e0df41e081fd0dc9041e3408350809f2aec528813f02ba013c340835121263552027cabb14a204fc0ae90230682190c2678aad020e3aec36a87130e36077c38f86a12126345c1af81631922013c12684110e460d62083cabb020e2b1c27d90931ab9041e2b18441085e35546ae842d06a219dc183837d08ee0efc1e082e107b9040e81188cf14a22aec1c380fd8f3e1b043904091937a024407ccac511b204fc52d40f39b4a36842068cb881d7165403c40af815e26a2012c4d1099e236426880eb004a235a075c4d101d6163c11680291eaa22c2075c4d111a203ac26880f10936196c3d384d1190203cc803889e81d71344467402589a203ac47f84c911da398c3d28e650c6a1f443e68409004a3ddc7da8b8508b60b2c076836481e700a445840f189de2222075c4c909a203ac47986310caa1e9473287ad0d3e0f3a075c6310caa1e9473284d11e4a2352074cd0d0d09039e220804d1d71038e2e18b090cea17b2070c58d00f1036e1768376816f14a429f40b1818e03242f340af82122a42050c4cd1a2d027e2df85b907d9026e2df831881331d1c15f4097839a15c486690a8812b3074049c623175101e61f38ba8804b16fc01240778092043c0d2813280db0734102406b8c661f842a7406180620084125405d8f12335a01ec1cd219900ee8268159088100de78987150e5618f4197871309fa1c7c26c914b0e3a1bb47df8ea5184e0b5c17b81c5096211a428a8558802717f412982ba801f19fc2c28c0a801300a4099400382ee41fa000c00f1b963714000800302fa32fa001c037000600ec00486a90a8e46bc0368dc68003003c6e58dc5006e000c00084cd02ee32fc01d80090d52151c8d783db1b8e0f342168dc88003003c6e58dc5006e000c00088e920fe32fc01d80090d4e1aa47a48547235e0f6c6e38013079a372421690d7095a13046e684f90286353a01bc001081610446e38743197d003e0078003000230b47878cbf1b8a00ec02e8037007a371c61091af0b061ac4824806b1a1203943b68dc0807b10542368e5d0b621ccc0d58c57040e05a40e481cd023606642208d171e963baa01bcdc51e1e32fc0018001185a362c071803d006e30846e7846d094618042fb86071ba237041668061095a12e407e805f1b9a11a403b84c11ad62f4c6a74077869a069c80d80b50709018626a8581216501766e28f0f197e00040ba84cd09a2362c01e8c211b9e11b43f890b2801f003c0ba805c801f003c02ecd8b00023c3c65f8dc501c600dc01e8c211b9e11b430284a2807b038c01b803b000601ac35386a91e92151c8d783db1b8e0f24009846d07fe12b426086d31a9d00de01d8003081210540358dc700ba1aa2007c09321f219bc3368c2d001e322472e400f88d60f54749400380ee342403c8cbf00c2372c0018d8b02ba000401b820502d2072c6e68d4f007a102420a8dc702523714259800e807b01e465f80031b1600040ae80611b9600dc10281cd040e15c403b8d09185a) (ReplayFast.packedGroup 6 0x8c325880b013246e40318f3b067e0874218409980be00240d281a10046026400a839901d240c463140e9811604b408e880b0c9604bc0d280091e760cfc10e893a813302d43c380988047008c0d081a5025a1334004904d0116132414e85dd022e03a408591b91c66357c6968df91b3a38547158053036e0b345c7410b81d2008c0d084cd0012413426481a9021503a601181a1034a0474264800900be3e140748edd185239a43a381b48353132404580231186045e1ae859e821717744bc88c881d304042dc856c805f15b46404023863616cc0d2805f023a023415f802f00120e5c011867f0cce0e5c096811d011600cc097801521e242d48188fe72066382a011ce75022e008a017d0b70d060c7c017408d9ffa0b0a017cb5b2381002626484cd001203a4265808d0c9e00bc0d581a9037204943b7831d0b3e042a0dcc6671716438403141a9835600bc266800901d20234327811118623a2c7868f908217042c0d441ab805e133400480e9011a06ac0dc8c3100523e7a0dcc64f0223044403141ab805e133408d81ab0cce2e2c406803d00c506ae26680e9011a3e7c618402f801208fc1318913005e017c2dc808d200a405c24e860317cd00be00484cd009a06ac0dc802b005e018c13c826b1f5106e60dc80c3177e018a0ddd07f00c506e633286270c9e411461984c706ce018c13c857283570024046864f098248240314009899a13242dc8009003e017c0248bf0801303a4046864f035630c40dc80090446239a004c009011a06ac6668c30837306ac046864f0c2600a47c88d168357017c0cf806280130024096805f033e02a4327805f23b60b0c16d806320e100268b98ce1029e0022074c3010b6e132c02f824103563e5c62c804901d106ae0468301186214a402f85b704820b043f7814f1606244c62c81ab04e242ea0d5c2410a56411c912408d866a0cec19e808d0b7241dc0dc84cd006604cc1e88f90811b1334046833d06760cd431585b920ee06e4019813307ae171c21e81aa811b0cec04681b980be16e4053804d17e10236314805f011a39a20d4c59f12fd02861a28a16811b19b402f808d206e12741dd81b8811b0cd4050866d0c5202341dc84c90d06193c02f81a9057e41c406a8e5d19010236266866d00be081c0dd81a9011a03440a881cd22d2260c1b6408d8416458c060808c8377133410386290c9e10c20dcd061041106d605a868483570cf489f902d1ccd067e021861100f9065e121823c831f14a41eb408da2d20afa044c089011a30443fd418d816a315c1df4185818240020c1c0c101861284194903483030b245cd417f86f62d9a0bec403080a00c4171417b8cde19c43358e7506f6081a0bac2b91fe60a020b8c029142d05a61e1824a82c73d6c24d8ee882b3056444188a103da22920acc1e90be6246a0aacbf5142903c65b88b6e81c303c446880e1028200a47af88b1118e055446b8ec9116a0cbc0ac889f16c223520acc14101e22344070802911623d7c463815511ae3b2445a863d1bb6004c18d8cbd0b7623548a58ca3045a0a2427782cf111105560098143113e004c2778889013e23520a1d0070e561e4428c40f181c23d8c0a040e191a605640aa88d70b6218e4009814109d603c401284cb119a3fe407081431192232c1c188d1116212ac44f415991a6172446a4155802605040aa84f70996232a0aac01302aa009446441558c72121c62741538b2601e20a1c3811ff1050646c801302522352098c4ef002504a659e84ef0f02194c0988ec70f5a1e9434f8e650f92222409483cf11ae016c03688d302822342098cec70f5a1e9434f8e65079e0c5400a84ef1112234446b81290d0616bc3a6412989d62332090c0290996133c00241178cca0d6a08acf671285044e622894680b329cc02c4111808e1f4a085c409075100de5578109006e164c269915d0216325c2658aa9156a004c54b89ad1566232479282f920ba048201bcab702162ad476387ad0d3e43444a286a50bda144c01b410b9d9203346a64109955e042403c893e821316442c9857f156a29ac5338ec719361eb434f8f6b0a262992083cc6b0009039628f85c30f7a1efc3e08e6b0d8a1a7c63a8879081617b203dc38b0cf501b62d78310802700dc009807b15a5004e0098037062a01b203dc06d002629440148a0f006e18dc32b87a70e2a2052036c4cf15b5004e01b804f0b3600dc027883b00262b4c03685af23fe42047ad406d809e004c8c88ad2802700dc0278013153a01b456d8029141e0c840098a9d009e00a45078231126626ca036c59718b9004e0148a0f009e00dc2678adb00da2b4c7ab89b31d8e1e9c2ba822d063601ec326801280f700a45078037099e2b6c0368ad31d8e1e9c2ba807b006e013c2678adb0052283c7ab89b3063608b4009cceb0636166c2d9849b028e226c79b860f03ba004a03dc029141e00dc02784cf15b601b45698ec70f4e15d4116859b1eae26cc18d807b119e1c541a386190f621a5c2d983a3106a20e40988207232e2b5c24d886f075a0e3c3ef8d411b4d01b601b804f099e2b6c0148a0f2102163c56a822d0c663bc2027c04f15b6133c01b404f95b200a45078037081220d441c804f153a132455d86350cae3b4c3d387ad0f4a1ec430d861d06620ccc73587150f021a7c75b8697069608b48b88ad31eae)) (q (ReplayFast.packedGroup 6 0x13bc7228976802f1e04735853312d6005c27789508103048c040414597aa047411c413994f2275c7dd8b4c826f2b8c1188a188107020c50b412595c22b746158ade823333946b3815f1b45024e2c6867f0126198a074c0c50192143a035c5c30a3e0d5432d806b19360704737839b0f5a0764345869f10fe21e47b5845901da03a208bc9ad00522adc5578f571411044631481111831042e2da845280e301c43ed410580e2041207bc071026d03a60388bcc81cf01c427440ad80e202b206bc071095102f600484d4816738541278e1e8163065c0ac80391125028686885912322044c03c8f5b09a902561188bff1d2d023674b8a4e810f090408c40859f2609245ea408180520202041d1e3014101fe2da8541175201e490380e7016501c603f807110921e0c420407f909201c43c1807f109a020c42185791079020e04380850b590206004800680ff01c404380850b523b1a038c01309de1f9c428807100fe020c04380811a4e06946be407f903e025403f83990bbe020c407838b1aed01fe03f881f0ff201fc0468221012a177c04180b10e563b2442682f9074e0e1c7918d75044e3df2058c081010a1afc1538ec91099023604a85df0119025604a80bd034a03a204ac0bd00fe02047e5822105163a6c14b809501a2062411486470c9219140ad88db1086069405880d70cee342c2a58d3081af34cc69c8cfb09660d4a05ec07f017a0a5c14c80d500622f4205ec083010a35c405e86611ae502f667e87f5010602142228d6f0026145c05e8d68811b02140418d6c80ff3e44054808d01ae0e0c0408085175601fc5c183b481af02a467e80d71fca30a206bc0a901ee035a046c08d1cee042c43a809501ee02a404180811a02340c33b8cfe8217023473840f781520e0c07b81d5039e06c207bc08d015216e47ef850c81d302040428d1081af02040428d191a2a19dc689408d8cca45f4054838300fe16e426584cf21d602e4269812d031200cc04682f10026207c42680e1104607cc0a240b9836211040e783788163343c69d854b1a6902567388ea11ccd01c6009807109d620c2038c85100e2004c26584cf1056208c7538f5f10850226269802c80e301c404480290026199404a84ef02fe0aa43ee40958b1a0252044c50b00e3213433291b6807300a401c813111ed00e601c8f57025e004c2758a0c807300e47ab812f00263b1c3d28e650f5a1a7c542805b942e011e1e78a14807300e40238f571d8e1e9c3d687a50f021a7c7328029002613ac50d8a15079e0e5450b81671441011e01486310cae1ec434b87a51cca1eb434f87a70f023d5c01c801309d6146450b8167141a284c02d8a14807304c47ab80291251007e0ae80470072007c031808900e216142c883251e3606641be82b50c1609f42b882668113018c2c883250d0602240cc8b551ce63d2c15a8d170c1609f412f8099005a3a4c63b890f1255026600d830e8113018c038c5b10195011e00f8063007216142c883250d06057443b8b8b016a0df415a8f9f0c1609f484c836906c218b200fc0390b360c940ae801f008e02d4773907e808f00e42cd8ef8803f166c02181eb064a007c06a80d31241007e13c859b008632ac1928585008e007c14c807103d609cc044809907263c5204cc0b501720db2044c59b008617dc2fa8452808f07ac212807d017e030c07b80b5208241e201ccc1502ba022404c8579126600e445c8047016217642ed804704c61934030824b02d240dc297891506e6035c73e862c81633dbc132824a8073022404c83250d06057401c860d0c1e2d54058920b08323fba01cc089064a0264341815d0bb602c430a80fb007230048074039813205744998039064a0e8c1358423008603a204cc089126602641928683050e0a14879825d04c230540588aa50c2a159c2b08569021602d486d84f303960574263829b0c15042e031815d222e21dc1be8d1707f502c63c3894b16a90226499832502160a1c10c828504b6022400d80b110ba092a044c32502160a1410c831301120d9c1b4815d022e018c14389330d0600b4092885d0c1a183c030878701fe0b4437d84c6824b042c10c832506261a0c2f384711e81022649983251e3602d4044907520ae100479e411780c60c943418183022e3c6c0c6840120ad045e08b868304320c4c4998325039a049455280b102710496142836106d20a1c2d780610249042e600810a822f0c9443b80b520ea415c24c904082170c940ae810b177e030406180fb2069042e0ae8043126600e419283a301d337e46968de1037e1c345a887b51b790266192815d1d923f3c7658599048a191c10c8099212e03a46a9815d007226bc0218c1081d3010c0328039021603a460889a08217010c60889a681d3010c01c8c111926267a04ccfcf1d92166410c8c15064a1a0c0c184230c2a3cc43c38b55111e2f1a01cc2210071017e186808c8047002402f80230731017e02f80238b72132404c831d0046339c017c0a9005d017e02f84c9099a008c09680e9013204bc2658009002a40c47008cc9021610442068e051c0611b425f84b922c22f447c8410b91922bcc5948a6b04d228a2074cef900fa03bc0d840998996008c0048099002a40c43fb40998cca189c31080990b8e3c140fe820f12e9026633282468047132c097811d025a022c26684c90012) (q (ReplayFast.packedGroup 6 0x27aa020c04100d62792020c525192a1d7c020865b0f621a5c3d786a10f4e1e0420484eb07ca00940f98fa10f8a0592081c9c50336271c4e189c11392147c5dd8c9509d620bc5fd876281fb00e454f80390cb61ec434b87ad0d3e03f408180470a322dda081d1a315c103f601c865b0f621a5c3d6869f16f214645b540e58b16133c57480fd02062a9c2d88aed15de16f407241038b6a19a4267802909921344429800681fb16e426789bc81cb1cbc00981f309a22362071c4eb0025035e33881af02ca06744c584131125033e0218bbf01f6042a041c5b5045a434431886550f4e1eb438a869f01060d2c50a85ff1425028e39d846d1efd02360468029002e028c50b87d914b1028e06785bf0145033e31886550f5a1a7c2f684870025028e50a87d914ad02360468591192e005404685910b5e00a455285bb0226085403f408d802a002c04687d914a5026e57083cf15bd023608d800b142102162758081810a020454d408987d6005a040c08109962554269868102a63d7c8c2809b01463b6c5648acf01fa005c2ee811b141a022456580e51b2102264aa837d0112020426984cb21261a048108b3b0b7a30946b082310119028e07e8955025a141c2ee807d080e0bbc20b409b92d23f1a044c08101123d7c56580810c923b2c567808109962ae4044808122ba3d7c07e8029002e0f8c75384d310d60014334853d18c90226042809b15ea02043248ecb160a022458080fd002e3a9c57e4089810a0204044857b15fd02260408533005225542698088810b02140148a0c813f16fc50a4085810a134c0404089a2aa133c3338d930205021604280e10112004c0f98231013e035c56780811d92293a04fc013010a050c04440859362255401183a312aa26c41c18bdf010a020406780a3157203840678089013e07cc27b80fd01c6005a07ec4cf0101038e04080e31d922b3a071c8af1ef21da206bc32f07161c5a067c09f01c2033c1348a6c819f027c07081f309ee2f84527409f81c20e8c59b809f14f60c9c19780fc813f02141d1895513620e0c5ef8081013e028e1168383099e04843348063025a067a04fc0810c920e8c4aa89b107062f7c04284cf0222048204dc4cb010102364d188a3027e2742044cac9010b021403c8954810b164c040cad1010a00e40408955106601b4564408592aa26c4042823b159102164aa89b1159a3624568408192aa020411d808901022b4432d87a70f0239ac4aa8029142a02140f88a36811325540408ad10cb61e9c3c08e6b01122d944b58b5e81132b444aa80810cb61eb434f808916ba0c8411681e281132b4432d895501021eb434f8c5309023202040cacf15a22b347da8acf13620be4040408582aa28da040ca9b010a2b2456880390102276432d87ad0d3e2554044820109a213344ee801702e620da044c7ff0cb61e9473287ad0d3e00a41d188a3003e277403889da810320cc568800b0cb61e9c735808512aa02241168bf521d20202044c31719d62552042c09b15a225540448ec70f4e1c54042822d011a05b4567409b92aa0224014880900da28e2044cad11d8e1e9473287ad0d3e004c1e78acc808f2da401c89e0806f2bbc2df8aec805f16e40548cf2802f00bc00b8047099600dc3328b3b10b100de0178047006e005c04d8af10996134c42f807b805200b2023c037002e011c03d808918ba018c13c8c1880f7026c03d8037002e027c62e84d310aa048204fc589002d01ee03d8036813700bc55883a30113011c00b80370c92134c03d8111104a0482023c037008e005c116853b09a645542c482630cce46ec00d812080f715ec00b4037802e01ec7af8a970026292c04d88c903e62f8427b8037155101ee558802f805e042201bc4cb002d00be01b89ad00f635340448047005e08ec557402f87060cbc3bb822d014600ba044c01709a6091465e88c9152e16ec82e86f480f7005c03d91b5156901ee01b89ad1a9a08ec557809f156500de0848089156a01ec00b803716fe08c419680e31495022603d91b5002d01ee03d8aaf0a3e0254084407b8c72005c0498ab50b8601ec0448a968137134c00b4089802e164c02387c30c4614e2023c1090136011c54b8669002e19c40448b831569022604485b91359022611b85bf1565011e2dc80890236285402380171ebe02242da8aaf14d2273c7dd8b2c813716d45574089808e19c40448ab50236005c7af801f02f22322044c5e9002e16fc0448aaf1ebe164c1db4089808e022408d83a3002e3d7c5338a270c7a0cbc5b0809b051a2732044c5210b7e17a4023811b074619c433680170a8618e42ee8089070e317c61283b71fa60efc10b8e6b0f020bc413d82710e3230ac7de85ef19ae000402082130f261e3c02883570d8a1b1c732887901ae19e425780ce811318e404d40478b72005c08d86690996011c3fe8088808f005c32487c3155e011c08d86710cda045c61282311411045e00b8c5d0b122ac2023c0171d922ad200bc017008e0d5401b410980522822023c017155e2adc00a811b021218dc32b87a70f5a1e9438a869f1cca045c0668ab50fb2011c00941179d7621ea00bcab70cb61eb434f87a70052005c55a81170b72104c09a8b27045a13bc0f18976822f196c3d28e650f5a1a7c01c89cf079e272a00bc533022e2adc32d87a7005204d41168017164e) (ReplayFast.packedGroup 6 0x68400a8033003a012c5c98fcd122e0ba4641878708a5012e02884c9006e061c268812f00ee016428781a1032a009400e803b081245fc336813b0cfa012c20a811901f2037467c8d650796423a02cc49512490146019801d20620e642c58e08806f005409780331ece0074264844109e200dc020c3150cb62b843d387a50e2a399477b8f77142900de21a842b088213c48068aed15c600dc2908c2e802b007426484d1007616c48c0801520620e6407c8d548067009400e84c909a200ec014804101d600cc03b80a9088210d41bc84750efe10ac20080510b36300419b405180b201445748b7b00be358c0354033808203ac264801d0ca200a402c84d100762f943328fed00e2471c11485d706fa00cc05c844d030e10ac21d84890122014632c83150f4e1e04092403386fa04740968be50cca132424a8423084201440c39053091210bc140843d044600ca038c0410cca320401783a08083132400e8651005213445f286651a2e0ad40388041220216e48f684530cfa062c210813c80831324268801d0ca200a415a8665008247b47cf833f0c59010626484d1003a19440388fed005201642ca917100fe08b42788083008101c60148665009201dc8f3837922023bba035c0af15222ff4502405f827228ca028c0b9088a10d2017c0a906f616e483b8495099200bc09680b9023a061c02f80328097101c1dc83d3078a316a020cb7b21ea286200ec4d1008e00a40258073004a01dc00e9101053a01ac07e84c9008241dc016865b0f621a5c3d7868f0d421e9473287ad0d3e1e9c267840908821a141bc84f1218606cc06b801301ca0144277864d00e2253c0f983ad020a3212038c51b1dae0674038889680e7007407e80290096345c264804120ee01ac016865b0f621a5c33e84530902009421080730316004c0ba84ef05e21b6c7d0897080e701042298415004a1204014804b1a2e3bac33e801d053a01ac07e84c920ee00b432d87af0d1e1e9473287ad0d3e043485c8caf002613c42778ed712e201c44b7401d8082007412b804b099201040148d1700ee01247a98eef2262030c1bc9084803b0074014804b1a2e010483b84c900e602ac0248f9d1dde44b421488211e720292039c0410052012c68b8eeb01fa132483b802d099e1a141c290c2803b00a40258d1700821324039809d003a114c77584950efe42e200ec029009601cc00e82b5008213247ce8f47225a10a414380a5022a182a04ec029009601cc00e84c9008241dc0168207056a133c2ca858b084e1084058860b1f3e0e2422990a71e8e4352039c04b00520ad407e84c9008241dc0168f950266182c039809d00921dcc2298421050d03f6020859b18da051c014804b1a2e3fb424d84c920ee00b415a80491d46043407e86f90636183c79b90b50abe42149128c7305da1f2a07ec59b0992133c0508fed00523d6c7ce8f470c16098c140404b802603f424d84c9008241dc0148f43028e3fb408e8077010a158c025843b088200cc3bf825b06d903f607584c9008241dc01680fd002500b601481ef005903f6264806b0cb61ebc34787ad0d3e010483b84cf081213ac0408665025a012c012811d0d0a473425390c31cea06bc0d38453088203f424084f11dae040a06dc99b007228ba055c049206d0296264841523f501ae268806b099e2614014806b099e010483b84c90cca00b40cb8207014a193450c80db03ce02aa06dc4c901b6043c1bc8401022e166c0b141178d0a430c0988a8a81b700a475180491fda114c2ee8b7b084236a2052c02900d6132402090770cca00b410384cf032e434c21d82b50ac6345c052910101b603942298415084204d408b8ecd208e1d2c85c82df123d04d6131917916f6367a08bd08915d217746c740e580521994016856300ee012422085cd23ce3b3479c40dba20200a4264804120ee1994016856309363fb42cd831b0092183c2e691e720ce036a052c02900d6132402090770cca00b42678197014a3fb47a980771f6e1102052c4cf00520392035c0410992133c83b80a500d6126c7a18fed022e158c551811d034a00cc220825b1d9a0db208bc4cf0992010483b80a500d6166c2838794814b00a401686650a0e2d04635406b899e2364020907700521a1405286651d5e04747ca8ae300d62862052c4cf0d0a13242838b410082045c09a80a520ee04740d780330d0e0f0a09ac041099e31342ee8b7b035e223208bc4cf09922d04283804108a63bac62684210d3904267f6868481cb24e4055c4cf01560bac26780e502121cac1588f3e8213133c38a834b102614b2020c029099e16d42dc85b10082011c26884c90cd22b8c50c802917ca00b403588d881cb08c47598f3e80d72bbc0098aa7137a0be4118872d1f41011e07180808083134402082630c9a132407285b90b6a00a41e1860b050609fc16e85f8808316c42dc866d099216d4338806b008e0102035c5b90b6216d433484c900d603f2072c5b90cda16c42da86710cd213242c580e50212011c035c0390052134441f8006808f196c3d28e6500d6011c32d87a51cca045c2de8bb8822f27544f284f720d101ae4f689f100d627a2084c0e50b6216e42c585b501fa01064dc8409099216d42dc85b10cb61eb434f81030f4a39940208047957e011c79289ee8083196c3d28e65099201044e989df1f62)))) (q (q (ReplayFast.packedGroup 6 0x394004804d009216d4229917708a215b4029842b01fe05241c38bc880233e5c0724009801204b40254009801204740254009899a13240728029001204cc0668c450b6a107c03c8249035a08b4827823921a209b413b8025004201fc0c780850022042c0d7820c8023014c0ca814100d2128c7c280f50182021c2f080db06d600ec6f18dfb1b0a382c0088d2e81cf3844668809d1c35039601484cb000e00b429080090072287401840e1800606b4336918481bb132c02540dba2ca000402e854b18823562057c0af1c45035e01b8a1d142d030e70b80bd813a388205cc5a1013a379a059c01f028102c66948df5054a36e2057ce2909c235fa056c64b08de11b42668b5681572afc5b48a43120a2c4c27b832f027e2072054c39f0a6e128a053c09b1c5502960e78510802f0f8400b40a18816005a04fc483002d027620680168137103c00b40938822005a033c067002d02462438016811b0f8c00b408789ae399a040c4350101021621e808081071994040407f8c42044203bc093014101d604980cc80e711b43ae407181de0fd200fc029003d01b6213907e80d700ec2ee859f1ca500be197802e800f001c571405f800e04da02dc007015d0166003819680a7001c5744051800e214a027c0070a89012e00391a88077001c5bd4039800e286201bc00713e500ce00389e68063001c4de402f800e296a016c00715d900961fb8438804316d45c083f712da3aaa003c021000e3d64016802e8017060400040078016001c0169226800f009432d87a70e2a00842d7859120da3e5c116802d000e00a43298015188a434405083b102261d8400b90370c9e053c103920901e60d2c4424021804a00b4003802100520e14329803300621994342825880630204275804e804300b40108241005f002c91340218b7241dc01280150ca602f4012802104b600b488c801321360212010c015004209f403a80028043009400a85b9005a06ac010853d0062194c18d859f006d008601880250cb61e9c38a802d000e00a40058263007600e41968021206e345c0b5817704fa0d1c1b682f10e8a287a010c02500720cf4315865b00620054877803b04c619343d6869f005a06ac2dc8021014e1cec22884530aee120401785bb187a17c4178891e8073009400a86530072049c05e403b801600b43804039807200b401282630c9a00540d5800720863c5c1b7814d0e160c2c1ce4039804a098c0b58f16806f009401680150356005c32984d502ee02ca018c025005a00540d5865306e900b600a808d0cb61e9c38a8031099a008c0708013000e00b400584ad0f621a5c3d786a10f020d5401b834b068e2a7c4da8adf0c360ccc0f98fa11872058417b82f3053e0e3c2d385cf015900de016802900162842018c653002a2c1a017c00b15c1001e01b8031000e00a4005801f040200ba01bc0310067009432d87a51cca1eb434f800b0136013a018c007005b305432d87a51cca1eb434f865307fa01b411680131eaa00a402d40078262001c012816d00162562003c007004a196c3d38715001600b4027922709de0d0c4af895d12321d447aa402d8cb61e9473287ad0d3e00a402d8012800f009400980070062002418b800b157a1ea41c388292355001e0188009001600cc11f883f001200a4003802d0cce018c7488b8a80670dec18b802907be001c33486210c520aec1e1847c80634404043891c805f23ec09489068017005400b802f062a196c3d28eb70f4e1e0438a8e6b00160a7401883d9064208b411980330a42148c00490d3188e10ac1a38619066607940298057096e209a019c00b0cb61eb434f802f064200cc2454031806e020400a8017005e0c5432d87a51d6e1e9c3c087151cd60d54005829d001200c40c88575046608bc01c871907b213b41a38c470fc6254c19981e501ce136c26f86f31d9e321c12a895b081a098c6584039805e196c3d3800b130200c605483830b7215d41168bf100623baa01bc015005e196c3d3800b0b7201142ba822d006e0e0c091819e806f002c0178015068205dc68b85b900863baa019c22d19d60c6c0f18aea805f00a450a865b0f4e39ac0aa822d0f02002c29085232342004a005c02f0066002c01b8029003e22a44f18201124500de01482d3001700bc005865b0f4e39ac5fa822d10d200cc192801f007200dc481837f099a07fc01d4037840204a44524033806626ec01989b90cb61eb434f803718a5011e2178080806f00bc019865b0f4e1e0473583a313722fd489181931f6900ce32d87a7200e00cc01b8029013d00de32d87a7200e05c2019c65b0f4e401c0b8802f0052196c3d6869f0bde17b407687a7200e1e0473583a3142a42fc0aa402f805200dc019802f1eae285c17c8fb5142901062208080806f00dc0148a06806f3d5c019c02f0cb61e9473289bb0f5a1a7c00983cf137100be3f2803902ce196c3d28e65167a011c3c089b9072a26da012c015011900767098e0f09c235e200ac4cf008e007400a80331ece1324012831500523dea012c4c909a2005401b8025005e2584009403b91020de201bc7650dc900be00e84c909a200ec07c8d46802b199400a80a9190200bc0848eae802b009409780331ece00742648015006e0c5432d80410f4e1c540098ef70a2a27fc8c380da806f132481d8051025e00dc0c384d100ee) (ReplayFast.packedGroup 6 0x5c0118007004210b4322918f0cc50086003842d00422e5c0ab8e28804700bc00b80210b122e5c5c08e29000e055a00bce1b00ae38ac708808900863be402c907f04f209ec69482731b32356c06c8db9016237d401f8001036e0b240b7801700dd00860228015000e008421680e68043004400380211b320574103902700460684052808080430054022815d23b204340448fff098210b41e28020808b00bc267802f02ba016c02291b91bea010c694907f01b2001c6ad8e11007e38ac2c4827304f201940008db91c3608440b782c9217a0f2c00b80f704a1016e01784cb005e057463484cf03d6425c09085931c5501660178007099e208405f907e80a7134c0174051846a218a025cec9005d012631c863b157d011e2c9802e807b00bc00782251c3d0076334806318d2010c07d856c802300bc00884cf003a134c8ca4011805e134c023801d04f6004434083c7007a0efa00ec02f099e001c023858909a6046c0088d17080600742cc88470111007601784cf023600442698099000e0074031807a803b00bc26984cf0236004434080471716164c3848599000e162468b8403056a012c1918f47003a0f04338856d011100760178681008e2e2c0088589099e046c26982b50b261c24025802f008e134c267811b0022345c0248669075e001c2c48403111e00740444049805e0ebc5c3888f1512012404190870d95012e86f80b4808f00bc00884cf0236134c62e8f5f183a188c023804b00a21e1c05a85391dce1c2415a814a80a300bc26784d3064641fc0178051075e307462e80470c423d7c00884cf0236134c34082b5027a09643844051805e012c0238c1d0c463d7c62e8011099e046c2698681078219c429c82b50e1204f2025c02f1ebe004426784d3000e3a4c202804b20160c947c2804f9df20222025c02f09a600442b88f5f18ba133c77c90a8808f00bc7af8c5d0022134c34083171716025c406401d805e004426784d30d022e0c251884710961c1a008c02f002231741be84cf09a6001c3408c1f025a0074070804703460bfc46d8088808f00bc00884cf09a604b4070801d183e001c069840501110076017837d00962e0c0178011183e001c03986810cc63c3c1be868718ba133c7c2844320a6068c02381a1003a04ac04e8e1e802300bc34084d3230a01b4008402d9c2e38b40508e20802300bc34091850cbe3b2c0258e730b120df42678007009a00b4027805100e6128c221888f07820684008801c80a300bc0278007099e162432f804b023602248b08402809f00bc32f8ecb0096133c2698007109e01ea016c02f0096134c003802d182601ea026ce8308f20222016c02f0d020df401683c100920102025c02f099e134c340918503750126017868103a61e5c0d1403b89f600ea005c00b1c3d0046095809d002100ee27a88ec8073162401740378b3200ba01ac08d09f60462019c00700ed00c64108c5a805f0054017402d800e06841018041005a0202017c02f009500b60168bc2805f001c583402d81a23afa011c1a1004302bc023401f885a028c22540198256026c008ce1d1af6138470c400b814e3352004c62b0c4a15bc23d8c42800f132c01084cd099605040038009003e0ce400580110052132c13c80070b0a16c40a0801f00c200540048293073233243b080139c020274701400780521334265800b0022001c00a80090c16087c10e82b5003200c4009802f16c200b200cc019002200542658c691c563cec2cf40198996050400a80091f0a00647878efd05260e6401c400b8996008426580150046002c00880290062004c0038a1d0a4200b2018c037012200ca009c0130122285a005c4cd099602cc00484cb0bd2008c00a8293073236cc7048025008609ec1398d21001637ba012ccc901263802011c0290996012c01284cb002200540048023099a04b4018803500330044265803b0046006422281a501c6020200cc00708a210ac01685210032035a01dc0230022005426580090892110c0168f851e1e047401d8e5d01aa11b423880ad052e167c05c806a807700547c2866d0012431404380471ee63a0c7738db0806b002426684cb002a00440128023025a00c401a4039857a329a01ac00705260e646d9805b006a013a018c1410bd216c424f807d006221cc14983991c1236cc66486070bee019c6f7827d1c16161411080531bba2ecc5e4878a80630ef402f8030804b00a42658011000e36e406e8023004a00c201ac97b0059009611880388043008c02540118022164426580110af2014c31c84cd002a31142d780cd004a013411682b3240e319c086811f0ec2188c01a84c700722a94278834b0b76407a008c0dd0b6a311426584cd004a013400a824900f206b4031801100a6051413680210bba00ec061805c806b081c02c8d951b2e028404e80351e1e32d201ac20700b23662012c4cb07fa012a008c0090c9616ac8148e8b069e0cfa004c4cb099a00440a0800901ca00a43278049003e01440998099098a00d40a7876b04d60dc403180250076459403a80ca80a3039400881410012007c8bb80750a8202dc0288049005204cc04c814f122643fc13980cb004a00ec8b240758b6a0392028c6690e91012626480e500ea00440128f6f0076385c02885b5049206b40a28021017a335a012d0d10bb900462648011005a)) (q (ReplayFast.packedGroup 5 0x4c12080470066007c006800b030a0042006c0010026090400684ad008e00cc0be8405008a0a1200fc013019e0002009c001008e15042da80008023016c854400d80fe00048688007157e003400880290002014c003803314ee28c413488f48023000402380330b860eda006c001008e00cc5a48a6f0b860e2c70480a91c65000600f8029000e00540298001116200340088059002600840558abf121a017447e917b0122050c44a801d1d5e229a010c0130042242447d80a5012245ba010c0490046008402889008043147c04a838b004223d4048916c804302348bd84f70e9e22646248fbf163a22aa009c8c51176008445f4011801a00040298015000e007c00880230026231445d80219182008445e402380f60174030805f004302343a74013871601da008c02900a600044588007002100360148053000222c40038037001a004647788bf00ce23ec27b8074801b00dc006802900a600044588015000e007c00888fd11da22f428f808d012a00f44524011802a001c0088d9d0a2a38ba008cb9703b6387c0588e08801b007c003801500a6021420280210002003400b8087016900360108085004602b407f800d007500060298015000e007c0008085080a013c0298029002a01a42d8807d01321a1c0bd80a6800300447878007003e014c00a801100ca005c0008e1f002a028470a4001802e001c00f8053002a00440328043006e09cc13d82790002037c0098e0d000e014c00a8065008637c46918db5089e000c1c8802c802701540508d591b2e34946f98db7036e00fc16482a51736027c0374011802a001c00f8ccb0022005c0448093172e10145e08cd319ae223c33b80248023004401b82aa8023001c00f807300a600547c2818500221ecc829801322ca19dc018403d80fa00dc2d9803c80ff001c03d4075865e0e2c7df8c49052209ba02dc10100e9007e0298039002a01fc02d866d001e001c70a809d003e387a04ec0a1013a206400b407780ee382205ace010142380a009c013199102ce07885c30f7500ee02080870076381a054c88f0df9008677380208023004405440ab802202aa017d0cb005d02c60088496815f00440de40ad80221dd2007c00f005d029e00881e080d3004403440a580224232051c57b005d026e008881a81333b2c017409780223f8a043c0111bb50216008902681031924017407f8c8a00ba03ec67f005d01ee0088a9880ef00441cc407580220caa035c0110415019e00888de80c30044472405f8022237202ec01111c1016e331802e80b31984017405789ea2d0a022c011124d008e00883aa804300443c24017805e133c01784d3005e) (q (ReplayFast.packedGroup 4 0x16000800304c600e4003828321e6018c00280970015001601c800f000200a406281d702a2053404d80a31976062c1f9800480170004040836d06de44ac8eb8694800f0054001800f21a2002c24080fb094603240008029000e014c00e80048017000c0298007000200a40f5801301460012001c00700a60054000804b0022004c00b80030a66000404080290786002c002800d0116006c013802b011e07ac5d7801880270004333806300e201b401740118002120400e80030a6600a44278004800700440198013003e00540018091002e01cc0348f85030a1ecc4109053060e008401185c3015d008e02380788043365c6cd84b31a8d000e00a8013002200cc001808d15cd000e009801f09ee005400880330b6a14f470e8fb70006013200fc011006602cc00f4013802200cc55f80131692170c00fc047076d004e55f807b0066005400981f3158602442e1801700d206143d98d9e8027005455f803311ea02442e18017030a1ecc0238e328023005400888ef0faa23ec27b80010052002c083401195ba000404080290786002c0068011000a31ac27d80568023006c013802b0176031406380c903d6219c5d78c3500d600d2006c0010052020c020808b0009002e00080290aca03a404180048003001c0299093002a000486880530002) (ReplayFast.packedGroup 0 0x53000e000c007800104c600e48798731000a185c79a80090bc5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36067 : (runProg 6 (evenMask 217) (s36067,get4 s36067 0) p36067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h63 h64 h74 h84 h92 h93 h102 h106 h108 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u74 Z2166 74) 106) 108)
  have u110 := (R u108 (R u106 (R u74 Z2175 74) 106) 108)
  have u98 := (R u108 (R u106 (R u74 Z2177 74) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s36067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z796,Z5322,Z796,Z796⟩,⟨Z1814,(R (R Z6312 u28 28) u92 92),Z1814,Z1814⟩,⟨Z2916,(R (R (R Z7733 u28 28) u92 92) u98 98),Z2916,Z2916⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4709 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),Z5486,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2030,(R Z6612 u98 98),Z2030,Z2030⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z370 71),(R Z4886 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1204 u20 20),Z5627,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2423,Z6929,Z2423,Z2423⟩,Z3521⟩,⟨⟨Z621,(R Z5032 u117 117),Z621,Z621⟩,⟨(R u126 Z1545 126),Z5956,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2697,(R (R Z7359 u28 28) u92 92),Z2697,Z2697⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4374 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z5347,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1861 108),Z6380,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 Z2954 121),(R (R Z7753 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4771,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1079,(R (R Z5516 u29 29) u93 93),Z1079,Z1079⟩,⟨Z2075,Z6708,Z2075,Z2075⟩,Z3337⟩,⟨⟨(R u74 Z478 74),(R Z4930 u112 112),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1224,(R Z5680 u112 112),Z1224,Z1224⟩,⟨(R u57 Z2512 57),(R (R Z6992 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3574⟩,⟨⟨(R u74 Z679 74),Z5213,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6036,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2735,(R (R Z7466 u52 52) u98 98),Z2735,Z2735⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4402 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z5401 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1923 u117 117),(R (R Z6456 u28 28) u92 92),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3033 57),(R Z7780 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4808,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1127,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1127,Z1127⟩,⟨(R u108 Z2224 108),Z6818,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3384⟩,⟨⟨Z514,Z4957,Z514,Z514⟩,⟨Z1288,Z5794,Z1288,Z1288⟩,⟨(R (R Z2612 u98 98) u122 122),Z7179,(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3644⟩,⟨⟨(R u7 Z720 7),(R Z5240 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1655 u92 92),Z6176,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2828,(R (R Z7578 u28 28) u92 92),Z2828,Z2828⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4506,Z141,Z141⟩,⟨(R u84 Z950 84),(R Z5439 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),Z6532,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u7 Z338 7),Z4833,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z5574 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,(R Z6854 u52 52),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z4977 u29 29) u93 93),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1378,(R Z5828 u117 117),Z1378,Z1378⟩,⟨Z2652,(R (R Z7256 u28 28) u92 92),Z2652,Z2652⟩,Z3752⟩,⟨⟨Z759,(R Z5293 u112 112),Z759,Z759⟩,⟨Z1771,Z6244,Z1771,Z1771⟩,⟨(R Z2874 u117 117),(R (R (R Z7650 u28 28) u52 52) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4284,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z808 u112 112),(R (R Z5328 u29 29) u93 93),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1818,Z6328,Z1818,Z1818⟩,⟨Z2924,(R (R (R Z7739 u28 28) u52 52) u92 92),Z2924,Z2924⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4737 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5491 u112 112),Z1023,Z1023⟩,⟨Z2048,Z6636,Z2048,Z2048⟩,Z3318⟩,⟨⟨(R u1 Z404 1),Z4891,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1208 u20 20),(R Z5632 u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2449 u112 112),(R (R Z6961 u28 28) u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3534⟩,⟨⟨Z632,(R Z5037 u112 112),Z632,Z632⟩,⟨Z1558,Z5976,Z1558,Z1558⟩,⟨(R u84 Z2701 84),(R (R Z7401 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4386 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z5361,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1867 u98 98),Z6404,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u121 Z2960 121),(R (R Z7760 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4780 u117 117),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5523 u29 29) u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2100 57),Z6720,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3352⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R Z4938 u29 29) u93 93),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1228,(R Z5691 u112 112),Z1228,Z1228⟩,⟨(R u121 Z2541 121),(R (R Z6996 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u74 Z689 74),Z5220,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6052,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7488 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z908,(R (R Z5418 u29 29) u93 93),Z908,Z908⟩,⟨(R u102 Z1966 102),Z6472,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z3048 121),(R (R Z7806 u52 52) u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4814 u29 29) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5560 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R Z6839 u28 28) u92 92),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3390⟩,⟨⟨Z522,Z4961,Z522,Z522⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z5799 u112 112),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2631,Z7203,Z2631,Z2631⟩,Z3651⟩,⟨⟨(R u71 Z733 71),Z5244,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,Z6192,Z1659,Z1659⟩,⟨(R u63 Z2836 63),(R (R Z7591 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z3996 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4614,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z5450 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),(R (R Z6552 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z342 7),(R Z4842 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z5579 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2346 u105 105) u110 110),(R Z6872 u52 52),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3470⟩,⟨⟨(R u74 Z574 74),(R Z4984 u112 112),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1385,(R Z5838 u112 112),Z1385,Z1385⟩,⟨Z2658,Z7295,Z2658,Z2658⟩,Z3759⟩,⟨⟨Z770,(R Z5299 u117 117),Z770,Z770⟩,⟨Z1787,Z6260,Z1787,Z1787⟩,⟨Z2878,(R Z7671 u52 52),Z2878,Z2878⟩,(R (R Z4068 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4316 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z5334 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6348,Z1831,Z1831⟩,⟨Z2928,(R (R (R Z7743 u28 28) u92 92) u98 98),Z2928,Z2928⟩⟩,⟨⟨Z247,(R Z4744 u112 112),Z247,Z247⟩,⟨(R Z1047 u29 29),Z5497,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2054 u38 38),Z6656,(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3322⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4899 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1213 84),(R Z5636 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2453 u127 127),(R (R Z6972 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3550⟩,⟨⟨(R Z650 u93 93),Z5044,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1574 u29 29),(R (R Z5992 u28 28) u92 92),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u84 Z2705 84),(R (R Z7434 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4391 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z5387,Z882,Z882⟩,⟨(R Z1893 u38 38),(R Z6420 u98 98),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7767 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4785 u29 29) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1110,(R (R Z5527 u29 29) u93 93),Z1110,Z1110⟩,⟨Z2202,Z6766,Z2202,Z2202⟩,Z3359⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R Z4945 u112 112),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R u57 Z1244 57),Z5700,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2556 u117 117),Z7002,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3619⟩,⟨⟨(R Z702 u110 110),(R (R Z5227 u29 29) u93 93),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1635,Z6068,Z1635,Z1635⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7520 u52 52),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4415 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R (R (R Z5424 u29 29) u93 93) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),Z6492,(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R Z3069 u127 127),(R Z7825 u52 52),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4820 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5564 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6843 u28 28) u92 92),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3428⟩,⟨⟨Z538,(R (R Z4967 u29 29) u93 93),Z538,Z538⟩,⟨(R u74 Z1331 74),(R Z5811 u117 117),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2640,Z7227,Z2640,Z2640⟩,Z3665⟩,⟨⟨(R u71 Z742 71),Z5277,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z6208,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2840 63),(R (R Z7596 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4023 u112 112)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4632,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1003 84),Z5475,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2013 71),(R Z6572 u98 98),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z362 71),Z4871,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5593,Z1182,Z1182⟩,⟨Z2401,Z6903,Z2401,Z2401⟩,Z3498⟩,⟨⟨(R u108 Z581 108),Z4988,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1390 u92 92),(R Z5844 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2662,Z7340,Z2662,Z2662⟩,Z3775⟩,⟨⟨Z776,(R Z5307 u117 117),Z776,Z776⟩,⟨Z1792,Z6276,Z1792,Z1792⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R (R Z7689 u28 28) u92 92) u98 98),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4341 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5338 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,(R (R Z6364 u28 28) u92 92),Z1851,Z1851⟩,⟨(R u57 Z2941 57),(R (R Z7748 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4748,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5512 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2062,Z6680,Z2062,Z2062⟩,Z3328⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R (R Z4923 u29 29) u93 93),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u84 Z1220 84),Z5644,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2469 46),Z6981,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3568⟩,⟨⟨(R u46 Z656 46),(R (R Z5194 u29 29) u93 93),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1601 u93 93) u127 127),Z6012,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u84 Z2710 84),(R (R Z7448 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4395 u29 29) u93 93) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5394,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1898 102),Z6440,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7773 u98 98),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4801,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1123,(R (R Z5551 u29 29) u93 93),Z1123,Z1123⟩,⟨(R u108 Z2220 108),(R Z6791 u52 52),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3376⟩,⟨⟨Z497,Z4950,Z497,Z497⟩,⟨(R u121 Z1271 121),Z5790,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2607 u98 98) u122 122),Z7021,(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3635⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,Z6092,Z1646,Z1646⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7526 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z5428 u29 29) u93 93),Z943,Z943⟩,⟨(R u7 Z1984 7),Z6512,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7848 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4824 u29 29) u93 93),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R (R Z5569 u29 29) u93 93) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2296 46),(R Z6848 u98 98),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3437⟩,⟨⟨Z544,(R (R Z4973 u29 29) u93 93),Z544,Z544⟩,⟨Z1358,(R Z5820 u112 112),Z1358,Z1358⟩,⟨Z2646,(R (R Z7250 u28 28) u92 92),Z2646,Z2646⟩,Z3691⟩,⟨⟨(R u71 Z749 71),(R Z5285 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,(R Z6228 u52 52),Z1715,Z1715⟩,⟨Z2857,(R Z7632 u52 52),Z2857,Z2857⟩,Z4042⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4654 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1012 84),Z5479,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2021 71),Z6592,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z5620,Z1197,Z1197⟩,⟨(R u63 Z2411 63),Z6914,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3505⟩,⟨⟨(R u108 Z590 108),(R Z5022 u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1539 126),(R Z5857 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2693,(R (R (R Z7354 u28 28) u92 92) u98 98),Z2693,Z2693⟩,Z3784⟩,⟨⟨Z782,Z5315,Z782,Z782⟩,⟨Z1803,Z6296,Z1803,Z1803⟩,⟨Z2911,(R (R (R Z7695 u28 28) u52 52) u92 92),Z2911,Z2911⟩,(R (R Z4199 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4240 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z5324,Z798,Z798⟩,⟨Z1815,Z6316,Z1815,Z1815⟩,⟨Z2920,(R (R Z7734 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4734,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5488 u112 112),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2036,(R Z6620 u98 98),Z2036,Z2036⟩,(R u126 Z3305 126)⟩,⟨⟨Z386,(R Z4887 u112 112),Z386,Z386⟩,⟨(R Z1205 u20 20),(R Z5628 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2438,Z6931,Z2438,Z2438⟩,Z3522⟩,⟨⟨(R Z623 u29 29),Z5033,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u126 Z1546 126),Z5964,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2698,(R (R (R Z7360 u28 28) u52 52) u92 92),Z2698,Z2698⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4375 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5348 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1862 108),Z6384,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2955 121),(R (R Z7754 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4776,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1082,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1082,Z1082⟩,⟨(R Z2081 u112 112),(R Z6712 u52 52),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3339⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4933 u117 117),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u84 Z1225 84),(R Z5683 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2515 57),(R (R (R Z6993 u28 28) u92 92) u98 98),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3575⟩,⟨⟨Z680,Z5214,Z680,Z680⟩,⟨Z1606,Z6040,Z1606,Z1606⟩,⟨Z2738,Z7471,Z2738,Z2738⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4403 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z5403,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1953 102),Z6460,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z3034 57),Z7788,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4809 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1128,(R (R Z5556 u29 29) u93 93),Z1128,Z1128⟩,⟨(R u108 Z2225 108),(R (R Z6819 u28 28) u92 92),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3385⟩,⟨⟨Z515,Z4958,Z515,Z515⟩,⟨(R (R (R Z1309 u10 10) u28 28) u30 30),(R Z5796 u112 112),(R (R (R Z1309 u10 10) u28 28) u30 30),(R (R (R Z1309 u10 10) u28 28) u30 30)⟩,⟨Z2613,Z7185,Z2613,Z2613⟩,Z3645⟩,⟨⟨(R u7 Z722 7),Z5241,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,Z6180,Z1656,Z1656⟩,⟨(R u63 Z2830 63),(R (R Z7588 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3886⟩⟩,⟨⟨⟨Z152,(R Z4594 u112 112),Z152,Z152⟩,⟨(R u84 Z952 84),Z5440,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),(R (R Z6536 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨(R u7 Z339 7),(R Z4834 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5575 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,(R (R Z6861 u52 52) u98 98),Z2336,Z2336⟩,Z3447⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4979,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1379,Z5829,Z1379,Z1379⟩,⟨Z2655,Z7262,Z2655,Z2655⟩,Z3754⟩,⟨⟨Z764,(R (R Z5294 u112 112) u117 117),Z764,Z764⟩,⟨Z1773,Z6248,Z1773,Z1773⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7651 u28 28) u92 92),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4065 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4286 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z809 u112 112),(R (R Z5331 u29 29) u93 93),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1819,Z6332,Z1819,Z1819⟩,⟨Z2925,(R (R Z7740 u28 28) u92 92),Z2925,Z2925⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4738,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,(R Z5492 u112 112),Z1027,Z1027⟩,⟨Z2050,Z6644,Z2050,Z2050⟩,Z3319⟩,⟨⟨(R u1 Z405 1),Z4892,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1209 84),(R Z5633 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6962,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3545⟩,⟨⟨(R Z646 u93 93),(R (R Z5038 u112 112) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1560 63),Z5980,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u84 Z2702 84),(R (R Z7413 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4387 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,Z5382,Z859,Z859⟩,⟨Z1871,Z6408,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R (R (R Z7761 u28 28) u52 52) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,Z4781,Z294,Z294⟩,⟨Z1103,(R (R Z5524 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u57 Z2102 57),(R (R Z6721 u28 28) u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3353⟩,⟨⟨(R u74 Z483 74),Z4939,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1232,Z5696,Z1232,Z1232⟩,⟨(R u121 Z2542 121),(R (R Z6998 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩,⟨⟨(R u74 Z690 74),(R (R Z5222 u29 29) u93 93),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6056,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7491 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R (R Z5419 u29 29) u93 93),Z915,Z915⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u110 110),Z6476,(R (R u102 (R Z1971 u98 98) 102) u110 110),(R (R u102 (R Z1971 u98 98) 102) u110 110)⟩,⟨(R u121 Z3058 121),(R (R Z7810 u52 52) u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4817 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5561 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R (R Z6840 u28 28) u92 92) u98 98),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3422⟩,⟨⟨Z529,(R Z4962 u117 117),Z529,Z529⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5800 u112 112),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2632,Z7204,Z2632,Z2632⟩,Z3653⟩,⟨⟨(R u71 Z736 71),(R Z5251 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R Z6196 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2837,(R (R Z7592 u28 28) u92 92),Z2837,Z2837⟩,Z4020⟩⟩,⟨⟨⟨Z163,(R Z4624 u112 112),Z163,Z163⟩,⟨(R u84 Z999 84),Z5452,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),(R (R Z6560 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z343 7),Z4868,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6876 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3471⟩,⟨⟨(R u108 (R u74 Z576 74) 108),Z4985,(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,⟨Z1386,(R (R Z5839 u112 112) u117 117),Z1386,Z1386⟩,⟨Z2659,(R (R Z7322 u28 28) u92 92),Z2659,Z2659⟩,Z3760⟩,⟨⟨Z771,Z5300,Z771,Z771⟩,⟨Z1788,(R Z6264 u98 98),Z1788,Z1788⟩,⟨Z2888,(R Z7685 u52 52),Z2888,Z2888⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z5335 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6352,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2929,(R (R (R Z7745 u28 28) u92 92) u98 98),Z2929,Z2929⟩⟩,⟨⟨Z259,Z4745,Z259,Z259⟩,⟨(R Z1049 u29 29),(R Z5499 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2055,Z6664,Z2055,Z2055⟩,Z3323⟩,⟨⟨(R u65 Z424 65),Z4901,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5638,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2456 46),Z6973,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3563⟩,⟨⟨(R Z651 u93 93),Z5045,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1584,Z5996,Z1584,Z1584⟩,⟨(R u84 Z2707 84),(R (R Z7444 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4392 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z884,Z5388,Z884,Z884⟩,⟨(R Z1894 u38 38),Z6424,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3020 57),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4792 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1114,Z1114⟩,⟨Z2207,(R (R Z6769 u28 28) u92 92),Z2207,Z2207⟩,Z3372⟩,⟨⟨(R u74 Z487 74),Z4946,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R u57 Z1245 57),(R Z5702 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2560,Z7008,Z2560,Z2560⟩,Z3620⟩,⟨⟨Z705,(R (R (R Z5228 u29 29) u93 93) u112 112),Z705,Z705⟩,⟨Z1640,Z6076,Z1640,Z1640⟩,⟨(R u126 Z2813 126),(R (R Z7522 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4416 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5425 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R Z6496 u28 28) u92 92),(R (R u102 (R Z1976 u98 98) 102) u110 110),(R (R u102 (R Z1976 u98 98) 102) u110 110)⟩,⟨Z3071,(R Z7832 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4821 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5566 u29 29) u93 93) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6845 u28 28) u92 92),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3430⟩,⟨⟨Z540,(R (R Z4970 u29 29) u93 93),Z540,Z540⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5817 u112 112),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2642,(R (R Z7228 u28 28) u92 92),Z2642,Z2642⟩,Z3668⟩,⟨⟨(R u71 Z745 71),Z5279,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),Z6212,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2842 63),(R (R Z7610 u52 52) u98 98),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4633 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1006 84),Z5476,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2016 71),Z6576,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨⟨(R u71 Z363 71),(R Z4872 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5596,Z1184,Z1184⟩,⟨Z2402,Z6905,Z2402,Z2402⟩,Z3500⟩,⟨⟨(R u74 Z583 74),Z4989,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R Z1391 u92 92),(R (R Z5847 u112 112) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2663,(R Z7341 u52 52),Z2663,Z2663⟩,Z3776⟩,⟨⟨Z777,Z5310,Z777,Z777⟩,⟨Z1794,Z6284,Z1794,Z1794⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7690 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z5344,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1852 108),Z6368,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u57 Z2946 57),(R (R Z7749 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z271 u38 38),Z4749,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5513 u29 29) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u102 Z2068 102),(R Z6684 u52 52),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3331⟩,⟨⟨(R u74 Z472 74),Z4924,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u84 Z1221 84),(R Z5647 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6982 u28 28) u92 92),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3569⟩,⟨⟨(R u46 Z661 46),Z5199,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6020,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u84 Z2711 84),(R (R Z7450 u28 28) u92 92),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4396 u29 29) u93 93) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R Z5397 u112 112),Z897,Z897⟩,⟨(R u102 Z1899 102),(R Z6444 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7774 u52 52) u98 98),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4804,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1124,(R (R (R Z5552 u29 29) u93 93) u112 112),Z1124,Z1124⟩,⟨(R u108 Z2221 108),Z6794,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3378⟩,⟨⟨Z499,(R (R Z4952 u29 29) u93 93),Z499,Z499⟩,⟨(R u121 Z1276 121),Z5791,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2608 u122 122),Z7035,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3639⟩,⟨⟨(R u7 Z714 7),(R (R Z5232 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1652,(R Z6096 u52 52),Z1652,Z1652⟩,⟨Z2825,(R (R Z7528 u28 28) u92 92),Z2825,Z2825⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4477,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5429 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1986 7),Z6516,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7852 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4829,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5570 u29 29) u93 93) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2297 46),Z6849,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3441⟩,⟨⟨Z545,(R (R Z4974 u29 29) u93 93),Z545,Z545⟩,⟨(R Z1363 u28 28),(R Z5821 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2647,(R (R Z7252 u28 28) u92 92),Z2647,Z2647⟩,Z3692⟩,⟨⟨(R u71 Z751 71),(R Z5288 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6232,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2858,(R Z7641 u52 52),Z2858,Z2858⟩,Z4055⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4663 u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1015 84),(R Z5481 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2022 71),(R Z6596 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z4883 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1198,(R Z5621 u117 117),Z1198,Z1198⟩,⟨(R u63 Z2413 63),Z6916,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3506⟩,⟨⟨Z599,Z5024,Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5864 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2694,(R (R Z7355 u28 28) u92 92),Z2694,Z2694⟩,Z3786⟩,⟨⟨Z783,Z5318,Z783,Z783⟩,⟨Z1805,Z6300,Z1805,Z1805⟩,⟨Z2912,(R (R Z7696 u28 28) u92 92),Z2912,Z2912⟩,(R (R Z4200 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u112 112),Z5325,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1816,(R Z6320 u98 98),Z1816,Z1816⟩,⟨Z2921,(R (R Z7736 u28 28) u92 92),Z2921,Z2921⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4735,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5489 u112 112),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2038,(R Z6628 u98 98),Z2038,Z2038⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z387,Z4889,Z387,Z387⟩,⟨Z1206,Z5629,Z1206,Z1206⟩,⟨Z2440,Z6950,Z2440,Z2440⟩,Z3524⟩,⟨⟨(R Z625 u29 29),Z5034,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1547 u93 93),Z5968,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u84 Z2699 84),(R (R Z7361 u28 28) u92 92),(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4376 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5356 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1863,Z6392,Z1863,Z1863⟩,⟨(R u121 Z2957 121),(R (R Z7756 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4777 u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1088,(R (R Z5518 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z6717,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3341⟩,⟨⟨(R u74 Z480 74),Z4935,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u84 Z1226 84),Z5685,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2518 57),(R (R Z6994 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨(R u74 Z683 74),(R Z5215 u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1614,Z6044,Z1614,Z1614⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7472 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4404 u29 29) u93 93),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z905 84),Z5409,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1954 102),(R Z6464 u98 98),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3046 121),(R Z7796 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4810,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R (R Z5557 u29 29) u93 93),Z1129,Z1129⟩,⟨Z2233,(R Z6827 u52 52),Z2233,Z2233⟩,Z3386⟩,⟨⟨Z518,(R Z4959 u112 112),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5797 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2625,Z7191,Z2625,Z2625⟩,Z3647⟩,⟨⟨(R u7 Z723 7),Z5242,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1657 u92 92),Z6184,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2832,(R (R (R Z7589 u28 28) u92 92) u98 98),Z2832,Z2832⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨Z156,(R Z4595 u112 112),Z156,Z156⟩,⟨Z958,(R Z5447 u112 112),Z958,Z958⟩,⟨(R u7 Z1995 7),(R (R Z6544 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z340 7),Z4835,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2342 u105 105) u110 110),Z6866,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,Z3452⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4982,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1381,(R Z5832 u117 117),Z1381,Z1381⟩,⟨Z2656,(R Z7269 u98 98),Z2656,Z2656⟩,Z3756⟩,⟨⟨Z765,(R Z5295 u112 112),Z765,Z765⟩,⟨Z1779,Z6252,Z1779,Z1779⟩,⟨(R Z2876 u127 127),Z7657,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4066 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4313 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u112 112),(R (R Z5332 u29 29) u93 93),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1822,Z6340,Z1822,Z1822⟩,⟨Z2926,(R (R (R Z7741 u28 28) u92 92) u98 98),Z2926,Z2926⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4739,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),Z5494,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2052 u38 38),(R Z6648 u52 52),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3320⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4895,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1210,(R (R Z5634 u112 112) u117 117),Z1210,Z1210⟩,⟨(R (R Z2451 u112 112) u127 127),Z6965,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3546⟩,⟨⟨Z647,(R Z5039 u112 112),Z647,Z647⟩,⟨(R u63 Z1562 63),Z5984,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2703,Z7418,Z2703,Z2703⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4389 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5383 u112 112),Z864,Z864⟩,⟨Z1885,(R (R Z6412 u28 28) u92 92),Z1885,Z1885⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R Z7762 u28 28) u92 92),(R (R u121 (R Z2964 u105 105) 121) u122 122),(R (R u121 (R Z2964 u105 105) 121) u122 122)⟩⟩,⟨⟨(R u7 Z303 7),Z4782,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1105,(R (R (R Z5525 u29 29) u93 93) u112 112),Z1105,Z1105⟩,⟨Z2189,(R (R Z6754 u28 28) u92 92),Z2189,Z2189⟩,Z3355⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4940,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1235,(R Z5698 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2547 121),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨Z692,(R (R Z5223 u29 29) u93 93),Z692,Z692⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6060,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2745 u61 61),(R Z7510 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4411 u29 29) u93 93),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z917,(R (R Z5422 u29 29) u93 93),Z917,Z917⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u110 110),Z6484,(R (R u102 (R Z1972 u98 98) 102) u110 110),(R (R u102 (R Z1972 u98 98) 102) u110 110)⟩,⟨(R u121 Z3059 121),(R (R Z7817 u52 52) u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4818 u29 29) u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z6841 u28 28) u92 92),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3425⟩,⟨⟨Z531,Z4963,Z531,Z531⟩,⟨(R u74 Z1320 74),Z5805,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2634 u52 52),(R (R Z7205 u28 28) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3661⟩,⟨⟨(R u71 Z739 71),Z5253,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z6200,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2838,(R (R Z7594 u28 28) u92 92),Z2838,Z2838⟩,(R Z4021 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4628,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1000 84),Z5473,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z344 7),(R Z4869 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6883 u52 52),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3472⟩,⟨⟨Z577,Z4986,Z577,Z577⟩,⟨(R Z1388 u92 92),(R Z5841 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2660,(R (R Z7333 u28 28) u92 92),Z2660,Z2660⟩,Z3762⟩,⟨⟨Z774,(R Z5303 u117 117),Z774,Z774⟩,⟨Z1790,Z6268,Z1790,Z1790⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7687 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4319,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5336 u29 29) u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1849 108),Z6356,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2930,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u98 98),Z2930,Z2930⟩⟩,⟨⟨Z268,Z4746,Z268,Z268⟩,⟨(R Z1072 u117 117),Z5501,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u102 Z2057 102),(R Z6668 u52 52),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3325⟩,⟨⟨(R u65 Z427 65),Z4921,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R Z5639 u117 117),Z1217,Z1217⟩,⟨(R u46 Z2458 46),Z6979,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3564⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨Z1585,Z6004,Z1585,Z1585⟩,⟨(R u84 Z2708 84),(R (R (R Z7445 u28 28) u92 92) u98 98),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3829⟩⟩,⟨⟨⟨Z35,(R (R (R Z4393 u29 29) u93 93) u112 112),Z35,Z35⟩,⟨(R u84 Z891 84),(R Z5390 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1895 u38 38),Z6428,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3021 57),(R Z7769 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4799 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R (R Z5529 u29 29) u93 93),Z1116,Z1116⟩,⟨(R Z2210 u44 44),(R (R Z6783 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3373⟩,⟨⟨Z493,Z4947,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5705,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7019,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3632⟩,⟨⟨(R u7 Z707 7),(R (R Z5229 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z6080,Z1641,Z1641⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z7523 u28 28) u92 92) u98 98),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5426 u29 29) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,Z6500,Z1977,Z1977⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7835 u52 52),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5567 u29 29) u93 93) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R (R Z6846 u28 28) u52 52) u92 92),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,Z3433⟩,⟨⟨Z541,(R (R Z4971 u29 29) u93 93),Z541,Z541⟩,⟨Z1341,(R Z5818 u112 112),Z1341,Z1341⟩,⟨Z2644,(R (R Z7248 u28 28) u92 92),Z2644,Z2644⟩,Z3689⟩,⟨⟨(R u71 Z746 71),Z5282,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6216,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2843 63),(R Z7616 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4634 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),(R Z5477 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),Z6580,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u71 Z364 71),Z4873,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,Z5617,Z1191,Z1191⟩,⟨(R u63 Z2404 63),Z6906,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3501⟩,⟨⟨(R u108 (R u74 Z585 74) 108),Z4993,(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,⟨(R Z1392 u92 92),(R Z5850 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2664,(R (R Z7343 u28 28) u92 92),Z2664,Z2664⟩,Z3780⟩,⟨⟨Z779,(R (R Z5313 u29 29) u93 93),Z779,Z779⟩,⟨Z1799,(R Z6288 u52 52),Z1799,Z1799⟩,⟨Z2905,(R (R Z7692 u28 28) u92 92),Z2905,Z2905⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R Z5345 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1853 108),(R Z6372 u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2947 57),(R (R Z7751 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u102 Z286 102),Z4769,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1076,(R (R (R Z5514 u29 29) u93 93) u112 112),Z1076,Z1076⟩,⟨(R u102 Z2069 102),Z6688,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3333⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4928,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨Z1222,Z5672,Z1222,Z1222⟩,⟨Z2507,Z6983,Z2507,Z2507⟩,Z3570⟩,⟨⟨(R u46 Z667 46),(R (R Z5208 u29 29) u93 93),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6024 u52 52),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u84 Z2712 84),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4399 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R Z5398 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1902 102),Z6448,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7777,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4806 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1125,(R (R Z5553 u29 29) u93 93),Z1125,Z1125⟩,⟨(R u108 Z2222 108),Z6795,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3380⟩,⟨⟨Z500,Z4953,Z500,Z500⟩,⟨(R u121 Z1277 121),(R Z5792 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7036 u52 52),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3641⟩,⟨⟨(R u7 Z716 7),(R (R Z5233 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u92 92),Z6100,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2826,(R (R (R Z7529 u28 28) u52 52) u92 92),Z2826,Z2826⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4478,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R Z5436 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1987 7),Z6524,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u108 Z3103 108)⟩,⟨⟨(R u7 Z336 7),(R Z4831 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5572 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2299 46),Z6851,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3443⟩,⟨⟨Z546,(R (R (R Z4975 u29 29) u93 93) u117 117),Z546,Z546⟩,⟨(R Z1364 u28 28),(R Z5824 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2649,(R (R Z7254 u28 28) u92 92),Z2649,Z2649⟩,Z3696⟩,⟨⟨Z754,Z5289,Z754,Z754⟩,⟨(R (R Z1738 u38 38) u42 42),Z6236,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7643 u28 28) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4059⟩⟩,⟨⟨⟨Z189,(R Z4666 u112 112),Z189,Z189⟩,⟨(R (R u84 Z1017 84) u92 92),Z5482,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2023 71),Z6600,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4884 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1202,(R Z5625 u112 112),Z1202,Z1202⟩,⟨(R u63 Z2417 63),Z6920,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3517⟩,⟨⟨Z606,(R Z5025 u117 117),Z606,Z606⟩,⟨(R u126 Z1542 126),Z5866,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2695,(R (R Z7356 u28 28) u92 92),Z2695,Z2695⟩,Z3787⟩,⟨⟨Z787,(R Z5320 u112 112),Z787,Z787⟩,⟨Z1808,Z6304,Z1808,Z1808⟩,⟨Z2913,(R Z7716 u52 52),Z2913,Z2913⟩,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4266,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z807 u112 112),(R (R Z5327 u29 29) u93 93),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1817,Z6324,Z1817,Z1817⟩,⟨Z2923,(R (R Z7738 u28 28) u92 92),Z2923,Z2923⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4736,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5490 u112 112) u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2047,Z6632,Z2047,Z2047⟩,Z3317⟩,⟨⟨(R u1 Z398 1),(R Z4890 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5630,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z6957 u52 52),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3528⟩,⟨⟨Z629,(R Z5036 u112 112),Z629,Z629⟩,⟨Z1553,Z5972,Z1553,Z1553⟩,⟨Z2700,Z7367,Z2700,Z2700⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4385 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5358,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1864 108),Z6400,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z2958 121),(R (R (R Z7757 u28 28) u52 52) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4779,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5519 u29 29) u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),Z6719,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3351⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4937,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R u84 Z1227 84),(R (R Z5689 u112 112) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2535 121),(R (R Z6995 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u74 Z684 74),Z5217,(R u74 Z684 74),(R u74 Z684 74)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6048,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7481 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4406 u29 29) u93 93) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5415,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1960 102),Z6468,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z3047 121),(R (R Z7801 u52 52) u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4813 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5559 u29 29) u93 93) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2241 u105 105),(R (R Z6829 u28 28) u92 92),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3388⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5798 u112 112) u117 117),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2626,(R (R Z7192 u28 28) u92 92),Z2626,Z2626⟩,Z3649⟩,⟨⟨(R u7 Z725 7),(R Z5243 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1658 u92 92),Z6188,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u63 Z2833 63),(R (R Z7590 u28 28) u92 92),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z3994 u29 29) u93 93)⟩⟩,⟨⟨⟨Z159,Z4600,Z159,Z159⟩,⟨Z969,Z5449,Z969,Z969⟩,⟨(R u7 Z1996 7),(R (R Z6548 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z341 7),Z4836,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z5578 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2344 u105 105) u110 110),(R Z6867 u52 52),(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,Z3469⟩,⟨⟨(R u74 Z573 74),Z4983,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1384,(R Z5833 u117 117),Z1384,Z1384⟩,⟨Z2657,Z7275,Z2657,Z2657⟩,Z3757⟩,⟨⟨Z769,(R Z5296 u112 112),Z769,Z769⟩,⟨Z1782,(R (R Z6256 u28 28) u92 92),Z1782,Z1782⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7665 u52 52) u98 98),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4315 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R (R Z5333 u29 29) u93 93) u112 112),Z811,Z811⟩,⟨Z1825,(R Z6344 u52 52),Z1825,Z1825⟩,⟨Z2927,(R (R (R Z7742 u28 28) u92 92) u98 98),Z2927,Z2927⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4742,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z5495 u117 117),Z1046,Z1046⟩,⟨(R Z2053 u38 38),Z6652,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3321⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4896,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1212,(R Z5635 u112 112),Z1212,Z1212⟩,⟨(R (R Z2452 u112 112) u127 127),Z6968,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3547⟩,⟨⟨(R Z649 u93 93),(R Z5040 u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 Z1563 63),Z5988,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2704,(R Z7421 u52 52),Z2704,Z2704⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4390 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z5384,Z873,Z873⟩,⟨Z1888,Z6416,Z1888,Z1888⟩,⟨Z3018,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z4784,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5526 u29 29) u93 93),Z1108,Z1108⟩,⟨Z2200,Z6757,Z2200,Z2200⟩,Z3357⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4943,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R u57 Z1239 57),Z5699,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2548 121),(R (R Z7000 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩,⟨⟨(R u74 Z695 74),(R (R Z5226 u29 29) u93 93),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨Z1634,(R (R Z6064 u28 28) u92 92),Z1634,Z1634⟩,⟨(R u126 Z2809 126),Z7513,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3863⟩⟩,⟨⟨⟨Z88,(R (R Z4414 u29 29) u93 93),Z88,Z88⟩,⟨Z935,(R (R Z5423 u29 29) u93 93),Z935,Z935⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6488 u52 52),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z3060 121),(R Z7821 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4819 u29 29) u93 93) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5563 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z6842 u28 28) u92 92),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3427⟩,⟨⟨Z535,(R (R Z4966 u29 29) u93 93),Z535,Z535⟩,⟨(R u74 Z1322 74),Z5809,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2635 u52 52),(R (R Z7217 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩,⟨⟨(R u71 Z740 71),(R Z5254 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z6204 u98 98),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2839 63),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4022 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4630,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5474 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),(R (R Z6568 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z361 71),Z4870,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R (R Z5584 u29 29) u93 93),Z1177,Z1177⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6902,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3475⟩,⟨⟨(R u108 Z579 108),(R Z4987 u117 117),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1389 u92 92),(R (R Z5843 u112 112) u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2661,Z7338,Z2661,Z2661⟩,Z3763⟩,⟨⟨Z775,Z5304,Z775,Z775⟩,⟨Z1791,Z6272,Z1791,Z1791⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7688 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z830 1),(R (R Z5337 u29 29) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1850,Z6360,Z1850,Z1850⟩,⟨(R u57 Z2939 57),(R (R (R Z7747 u28 28) u92 92) u98 98),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4747 u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5509 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u102 Z2059 102),Z6672,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3326⟩,⟨⟨(R u65 Z430 65),Z4922,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),(R Z5643 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2463,(R Z6980 u52 52),Z2463,Z2463⟩,Z3566⟩,⟨⟨Z654,Z5193,Z654,Z654⟩,⟨(R Z1600 u93 93),Z6008,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2709,(R (R Z7446 u28 28) u92 92),Z2709,Z2709⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4394 u29 29) u93 93) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5391,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,Z6432,Z1897,Z1897⟩,⟨(R u57 Z3022 57),(R Z7771 u98 98),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4800,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R (R Z5530 u29 29) u93 93),Z1118,Z1118⟩,⟨(R Z2213 u44 44),Z6788,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3375⟩,⟨⟨Z496,Z4949,Z496,Z496⟩,⟨(R u121 Z1270 121),(R Z5789 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7020 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R u7 Z710 7),(R (R Z5230 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z6084,Z1642,Z1642⟩,⟨(R u126 Z2816 126),(R (R Z7524 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4443 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1981 7),Z6508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7840 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4823 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5568 u29 29) u93 93) u112 112) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R (R Z6847 u28 28) u92 92),Z2295,Z2295⟩,Z3434⟩,⟨⟨Z543,(R (R (R Z4972 u29 29) u93 93) u112 112),Z543,Z543⟩,⟨Z1352,(R (R Z5819 u112 112) u117 117),Z1352,Z1352⟩,⟨Z2645,(R (R (R Z7249 u28 28) u92 92) u98 98),Z2645,Z2645⟩,Z3690⟩,⟨⟨(R u71 Z748 71),Z5283,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1706 u98 98) u105 105),Z6224,(R (R Z1706 u98 98) u105 105),(R (R Z1706 u98 98) u105 105)⟩,⟨Z2848,(R Z7625 u52 52),Z2848,Z2848⟩,Z4030⟩⟩,⟨⟨⟨Z185,(R Z4636 u117 117),Z185,Z185⟩,⟨(R u84 Z1009 84),Z5478,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2019 71),Z6584,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z365 71),(R Z4876 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5618 u112 112),Z1196,Z1196⟩,⟨(R u63 Z2407 63),(R (R Z6907 u28 28) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3503⟩,⟨⟨(R u108 (R u74 Z587 74) 108),(R Z4998 u117 117),(R u108 (R u74 Z587 74) 108),(R u108 (R u74 Z587 74) 108)⟩,⟨Z1393,Z5854,Z1393,Z1393⟩,⟨Z2665,(R (R Z7353 u28 28) u92 92),Z2665,Z2665⟩,Z3783⟩,⟨⟨Z780,Z5314,Z780,Z780⟩,⟨Z1802,Z6292,Z1802,Z1802⟩,⟨Z2910,(R (R Z7694 u28 28) u92 92),Z2910,Z2910⟩,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4371 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z5346,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,Z6376,Z1854,Z1854⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7752 u28 28) u52 52) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4770 u29 29) u93 93),Z287,Z287⟩,⟨Z1077,(R (R Z5515 u29 29) u93 93),Z1077,Z1077⟩,⟨(R u102 Z2072 102),(R Z6704 u52 52),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3335⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4929,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1223,(R Z5673 u112 112),Z1223,Z1223⟩,⟨(R u57 Z2509 57),(R Z6990 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3572⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z5210,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R Z1604 u127 127),Z6028,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2713,(R (R Z7452 u28 28) u92 92),Z2713,Z2713⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4400 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R Z5400 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,Z6452,Z1908,Z1908⟩,⟨(R u57 Z3032 57),Z7779,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4807,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1126,(R (R Z5554 u29 29) u93 93),Z1126,Z1126⟩,⟨(R u108 Z2223 108),(R (R Z6808 u28 28) u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3382⟩,⟨⟨Z503,Z4954,Z503,Z503⟩,⟨(R Z1282 u93 93),Z5793,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2611 u98 98) u122 122),(R (R Z7178 u28 28) u92 92),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3642⟩,⟨⟨(R u7 Z719 7),Z5239,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1654 u92 92),Z6172,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u63 Z2827 63),(R (R Z7568 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4496,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z5437,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1990 7),(R Z6528 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u7 Z337 7),Z4832,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2304 46),Z6853,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩,⟨⟨Z551,(R (R Z4976 u29 29) u93 93),Z551,Z551⟩,⟨(R Z1365 u28 28),Z5825,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2651,(R (R (R Z7255 u28 28) u52 52) u92 92),Z2651,Z2651⟩,Z3716⟩,⟨⟨Z758,(R Z5292 u112 112),Z758,Z758⟩,⟨Z1765,Z6240,Z1765,Z1765⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7649 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4061⟩⟩,⟨⟨⟨Z194,(R Z4693 u117 117),Z194,Z194⟩,⟨(R (R u84 Z1018 84) u92 92),Z5483,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2024,(R Z6608 u98 98),Z2024,Z2024⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z4885 u112 112) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),Z5626,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2418 63),Z6923,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3519⟩,⟨⟨(R Z620 u29 29),Z5026,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1544 126),(R Z5869 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u84 Z2696 84),(R (R Z7357 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3789⟩,⟨⟨Z790,Z5321,Z790,Z790⟩,⟨Z1813,Z6308,Z1813,Z1813⟩,⟨Z2914,(R Z7732 u52 52),Z2914,Z2914⟩,Z4221⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36067 ok36067)
