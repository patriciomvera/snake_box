import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s33651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391869) (lf 7969930269934786052116) (lf 155653)) (node (lf 1026915284114751620) (lf 105560230330408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 125351037190220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 138001058758704) (lf 7315742797) (lf 7315742797))) (node (node (lf 1138699) (lf 9060433972) (lf 747687702794911780) (lf 1138699)) (node (lf 8707709976289488486540) (lf 94565114150956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 15033253984) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 1103509465611436106) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 136348502523994) (lf 8560289140584953397286) (lf 3422773267)) (node (lf 32439015923739) (lf 8456454196) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 1130484879725854732) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 7969732104954111623176) (lf 3326223) (lf 3326223))) (node (node (lf 10537361557) (lf 102265050841116) (lf 1044957171689521246) (lf 10537361557)) (node (lf 55531042054213) (lf 8412616123096857378880) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 1130494776941264932) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 8781695088973470040072) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335431) (lf 136348502523915) (lf 7010510428015306260502) (lf 1335431)) (node (lf 57727649128487) (lf 14227767336) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 868428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407076245678) (lf 138001461477438) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 855785095276511268) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 123156845821996) (lf 12819243183) (lf 12819243183)) (node (lf 6376071191) (lf 136347898544234) (lf 6376071191) (lf 6376071191)) (node (lf 2105565) (lf 1130531064717836382) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670547) (lf 15301640203) (lf 909828291610361904) (lf 117108525670547)) (node (lf 12684992669) (lf 7379562422871689527354) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451359) (lf 1130485979774369812) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 7969759126551875895304) (lf 3309863) (lf 3309863))) (node (node (lf 1302679) (lf 85767947386908) (lf 972885277557702724) (lf 1302679)) (node (lf 1026937276495052932) (lf 1026926274868363328) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 56631493189671) (lf 1130517866685792292) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 828755799320117260) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 85770362912779) (lf 7969849206241004863510) (lf 4630618117)) (node (lf 102815948431523) (lf 126452293746728) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1130511271360757822) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 109957203165195) (lf 8560289139485441769508) (lf 1302667)) (node (lf 106114751783085) (lf 105559156588596) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 1130480481410842632) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248821441) (lf 6493920521460625080328) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139159) (lf 9060728938) (lf 8560226095687728234544) (lf 14564139159)) (node (lf 864796144299262110) (lf 102260621803578) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401323098192) (lf 1130494776001740822) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3506485) (lf 999900281473581064) (lf 3506485) (lf 3506485))) (node (node (lf 15101075613) (lf 123155772080156) (lf 1071971067906097222) (lf 15101075613)) (node (lf 48933703852101) (lf 1116998269160849472) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 1103489671985922086) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457381) (lf 936825693676290060) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 136348502523944) (lf 828753601236353050) (lf 188423)) (node (lf 11068532857727317475340) (lf 837764094731173932) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 15301640282) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 1103509465208782916) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 116554273030155) (lf 999900283486847014) (lf 5436219409)) (node (lf 12550824083) (lf 7114162228) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 1130507969201946632) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 7453160220494521352200) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 7379472334386467536924) (lf 114361557975110) (lf 50031738707987)) (node (lf 17248559281) (lf 1008908578226700346) (lf 17248559281) (lf 17248559281)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 909801896486158344) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 1116987273641295912) (lf 15235080355) (lf 15235080355)) (node (lf 128107668971721) (lf 125357748158536) (lf 128107668971721) (lf 128107668971721)) (node (lf 136355080077512) (lf 1130507971483648042) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359091) (lf 8560036929110215540756) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 8560262109091584475156) (lf 286731)) (node (lf 1368103) (lf 954873077803057192) (lf 1368103) (lf 1368103)) (node (lf 13826089098) (lf 1026943867054456908) (lf 13826089098) (lf 13826089098)) (node (lf 7315497005) (lf 138000521019440) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 1105972) (lf 828755800930730020) (lf 614411)) (node (lf 3288719403) (lf 954857685043019820) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 1117015861346893920) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007675) (lf 1103503968455868496) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 9329164378) (lf 7010555475006696325162) (lf 10403111059)) (node (lf 105016045559963) (lf 123153758814260) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 6494001586253917896712) (lf 3162395) (lf 3162395))) (node (node (lf 10537312397) (lf 7822284264148849655836) (lf 7674728344649111994430) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 105559156686912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 1103478676735262756) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342673) (lf 7969660049559096819724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 900805696441352220) (lf 7010555464011580047382) (lf 1597579)) (node (lf 57727112224777) (lf 126450683035688) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1032268) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 134703731900490) (lf 1007667) (lf 1007667))) (node (node (lf 774704907278172292) (lf 900825487650652224) (lf 999900283352629284) (lf 774704907278172292)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 6375923735) (lf 137999045009434) (lf 6375923735) (lf 6375923735)) (node (lf 2007229) (lf 5534653800828964536328) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 15436144742) (lf 1044936280431722544) (lf 954848892909928580)) (node (lf 4362592303) (lf 8265006138411358617658) (lf 4362592303) (lf 4362592303)) (node (lf 123160269275294) (lf 1130500273425743892) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162411) (lf 792708305905909768) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 10469605404) (lf 8191291225207982391364) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 105561572720704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208337187768711561254) (lf 1130525563267301412) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3539291) (lf 7010555458514021908492) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 9328558120) (lf 972859988790263830) (lf 9463472261)) (node (lf 837764100167843978) (lf 1032232) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750395977) (lf 14227947604) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 1130517868430622782) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1117002667811340360) (lf 8191120071929467584550) (lf 1433735)) (node (lf 97318457409680) (lf 12885426228) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930389) (lf 1130488177992351752) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 7674512142180183867400) (lf 3195139) (lf 3195139))) (node (node (lf 12416360585) (lf 16644137080) (lf 104465953243198) (lf 12416360585)) (node (lf 175926223028272) (lf 12482871354) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 134702523662358) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 855758700689211400) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 126454307012636) (lf 1044957166320730182) (lf 1335331)) (node (lf 48933166948361) (lf 109959619117128) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738601) (lf 1130514568285077542) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424615) (lf 6493929535256949604372) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1237127) (lf 94567328989228) (lf 7010528444612839030810) (lf 1237127)) (node (lf 95119232770189) (lf 8412580083304722071596) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 126452293746778) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144792) (lf 134704133701702) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14026940557) (lf 14228185172) (lf 7969849215037097885734) (lf 14026940557)) (node (lf 4228276263) (lf 116554273030196) (lf 4228276263) (lf 4228276263)) (node (lf 104576584825608357357961290) (lf 137997836664840) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 8781325793804024987656) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 774704904928591900) (lf 130854232637510) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 1026922978078392378) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 1044909887320539144) (lf 3342661) (lf 3342661))) (node (node (lf 29140078338083) (lf 123151745187880) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044953874766045380) (lf 1035937873914544200) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 59930564976683) (lf 138000118366250) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506547) (lf 101165002440724) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 828747003898052630) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 6040420392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140427) (lf 1117015860944044108) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076833871) (lf 1103500667773452336) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1663115) (lf 9060728884) (lf 828759099465662500) (lf 1663115)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 125352782151780) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 1103512764549021776) (lf 893021) (lf 893021))) (node (node (lf 7748434236364146507923) (lf 15033171979) (lf 999900283755282474) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 125352782102580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510338139) (lf 1130500272888872972) (lf 6510338139) (lf 6510338139)) (node (lf 3375389) (lf 7453232278088559411208) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 8486367050803601473564) (lf 999903577189695550) (lf 1302559)) (node (lf 125908377215173) (lf 105560230428736) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074083391570215076) (lf 138001058660388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490133) (lf 6051225687487578062860) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 1035913685262712860) (lf 101165136658454) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1026943867054456872) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 116555346821204) (lf 7449731147) (lf 7449731147)) (node (lf 13651140117477859147826) (lf 138002669437008) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 647199) (lf 1035933476740448320) (lf 8560145024297365651492) (lf 647199)) (node (lf 1450033) (lf 1116987273641803820) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 138000118751274) (lf 6510288981) (lf 6510288981)) (node (lf 9445858999802391134396) (lf 7010393326728413020168) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1237141) (lf 126452897923174) (lf 8191210149419573297200) (lf 1237141)) (node (lf 4228341807) (lf 105565599039546) (lf 4228341807) (lf 4228341807)) (node (lf 14966964382) (lf 137998641971220) (lf 14966964382) (lf 14966964382)) (node (lf 3309867) (lf 8560081958509419560968) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 954848891365916700) (lf 936859778536783942) (lf 14966841503)) (node (lf 57729259987013) (lf 125357211287616) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071984270166999206) (lf 1103475378334548006) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408225) (lf 882806691430170636) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 9328754728) (lf 8191291199919214952470) (lf 10000375941)) (node (lf 26941055131661) (lf 1008900880973856812) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 14228111444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007157) (lf 1130531062570352702) (lf 2007157) (lf 2007157))) (node (node (lf 1695919) (lf 123154631229516) (lf 7969786164642314584102) (lf 1695919)) (node (lf 1466419) (lf 1008916274136809524) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 1103473177297993736) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 5682272789415183171592) (lf 3293443) (lf 3293443))) (node (node (lf 1777849) (lf 136348502573176) (lf 999903583229689918) (lf 1777849)) (node (lf 12953575613) (lf 116560715481146) (lf 12953575613) (lf 12953575613)) (node (lf 9445746397716005191888) (lf 134700241305622) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440955) (lf 8191210127429340741640) (lf 3440955) (lf 3440955))) (node (node (lf 3422904355) (lf 136349911810076) (lf 8781650089261079969866) (lf 3422904355)) (node (lf 57729796874249) (lf 1008916274136957000) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835916005) (lf 1130522264866586662) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 6125057704176870785044) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740061023700435124228) (lf 1116987274916986924) (lf 999900282681540634) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 900814488574951468) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 16643981402) (lf 14295916739) (lf 14295916739)) (node (lf 141303956185273) (lf 138003608223814) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1450129) (lf 116556688949259) (lf 936839987327451174) (lf 1450129)) (node (lf 170428463464470) (lf 14227767348) (lf 170428463464470) (lf 170428463464470)) (node (lf 104576584825607806998102042) (lf 1130517864806744072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 8559982879317617229832) (lf 3244301) (lf 3244301))) (node (node (lf 837756402579759242) (lf 85767007666204) (lf 1071967774337515594) (lf 837756402579759242)) (node (lf 13624713411) (lf 12483117114) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520101) (lf 1130511268944838682) (lf 59930162520101) (lf 59930162520101)) (node (lf 3293511) (lf 8560199052099731406856) (lf 3293511) (lf 3293511))) (node (node (lf 55528894308389) (lf 864793387331960872) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044953874766045320) (lf 13422805064) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 58830516477995) (lf 1130522265135022122) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408249) (lf 7969849205141493235732) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 828752501456273430) (lf 1335429)) (node (lf 26940786663461) (lf 136347495530536) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140421) (lf 1117018059967332428) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040902862) (lf 1103509463866605616) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000833945388945089052676) (lf 102263910252602) (lf 7969786163542802956324) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 11543461932) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 136354877866086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056413) (lf 1103509466550960216) (lf 2056413) (lf 2056413))) (node (node (lf 46732801122309) (lf 1117015860944044043) (lf 7969903260431649685546) (lf 46732801122309)) (node (lf 12685107373) (lf 136347495776308) (lf 12685107373) (lf 12685107373)) (node (lf 6510338079) (lf 1130514566540247052) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 6494019600652427411464) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 7822320292945868685340) (lf 8191327250706466537534) (lf 4228112407)) (node (lf 1026937276696404162) (lf 8265096213702441074752) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029942616103) (lf 137999715713060) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490135) (lf 7969732107153134878732) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 999900282413105174) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 15301640232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 8486511196778003169364) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 138003608961118) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 1116998269764829248) (lf 7969930278730879074340) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 102261695397940) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120967257) (lf 138002266234954) (lf 8120967257) (lf 8120967257)) (node (lf 1720444884831944766) (lf 8190984947447971807240) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 1237129) (lf 868363) (lf 999895880608301104) (lf 1237129)) (node (lf 96114251527134608856825886) (lf 8486403096093294919738) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12986944728738600517712) (lf 1130534358286712852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375413) (lf 101164197134344) (lf 3375413) (lf 3375413))) (node (node (lf 1843359) (lf 85770363420700) (lf 1071967769371164742) (lf 1843359)) (node (lf 44535120453641) (lf 12885770304) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 134702523793446) (lf 1908841) (lf 1908841)) (node (lf 3539297) (lf 972878683977744396) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 126453166161960) (lf 6272631660065350516762) (lf 13221666949)) (node (lf 59926672416805) (lf 94566456131628) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329751240) (lf 15033172058) (lf 123159329751240) (lf 123159329751240)) (node (lf 958517) (lf 1103496271069052996) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 9329000524) (lf 101166210400294) (lf 3288473613)) (node (lf 483379) (lf 116553870311476) (lf 483379) (lf 483379)) (node (lf 16711885001) (lf 1130500272620437512) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 6493929528659879837704) (lf 3416479) (lf 3416479))) (node (node (lf 50029859676187) (lf 954848888546983964) (lf 936856486981271620) (lf 50029859676187)) (node (lf 17248559295) (lf 1035930175722438714) (lf 17248559295) (lf 17248559295)) (node (lf 6778806307) (lf 1103500666028621846) (lf 6778806307) (lf 6778806307)) (node (lf 3375425) (lf 7674728314962298044424) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 1008900880973791272) (lf 8560289168072744091736) (lf 12013838499)) (node (lf 114912455598217) (lf 1008916274808094792) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080093924) (lf 1103512761730449446) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539307) (lf 6494001592850987663380) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740205152083120300038) (lf 109955995041803) (lf 8191327230915257237530) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 900814491930394668) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995624981) (lf 125359358771296) (lf 51132995624981) (lf 51132995624981)) (node (lf 9445854497302812360888) (lf 1130517869235929162) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675923) (lf 7114276875) (lf 7969930279830390702118) (lf 1543675923)) (node (lf 1531963) (lf 125351037190196) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 1103509461182251016) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 828752500516749320) (lf 3211535) (lf 3211535))) (node (node (lf 15944730714125) (lf 10469408796) (lf 1071971072872398928) (lf 15944730714125)) (node (lf 55530505150531) (lf 1116994970625966138) (lf 55530505150531) (lf 55530505150531)) (node (lf 107598678076773038304280644) (lf 1130522264061280282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244363) (lf 8191327221019652587528) (lf 3244363) (lf 3244363))) (node (node (lf 125905692565667) (lf 102263037575208) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 116555346772044) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 1130531061228175402) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539321) (lf 936830091722801172) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 8191291198819703324692) (lf 286725)) (node (lf 125355399856260) (lf 12885426216) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 7114276940) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742765) (lf 1130507971886301232) (lf 7315742765) (lf 7315742765))) (node (node (lf 106507) (lf 125351036878859) (lf 7969741127546529169444) (lf 106507)) (node (lf 8707709974640019669132) (lf 11543347244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 1117015860944126048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 1130534361910591562) (lf 1040507) (lf 1040507))) (node (node (lf 5570256915) (lf 136348770959450) (lf 8781650069469870669862) (lf 5570256915)) (node (lf 11585104751532957909034) (lf 1026943867054456884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 1130485979237498892) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 8191093033839028895752) (lf 3195157) (lf 3195157))) (node (node (lf 10537361549) (lf 837755301054070812) (lf 1071978769453793374) (lf 10537361549)) (node (lf 55531042086981) (lf 109964048269376) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 1103475378200330276) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 5534689831825006821388) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597575) (lf 85770966990876) (lf 747680006213517334) (lf 1597575)) (node (lf 57727112241161) (lf 1117009263874179112) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 136347495776332) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 134703329247300) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 702640716170477700) (lf 1116994971229945914) (lf 101166076182564) (lf 702640716170477700)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 5973270551) (lf 16644030584) (lf 5973270551) (lf 5973270551)) (node (lf 2105533) (lf 1130534363252768862) (lf 2105533) (lf 2105533))) (node (node (lf 14295474325) (lf 15301959780) (lf 936849889374634032) (lf 14295474325)) (node (lf 1564735) (lf 864793388137316410) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1130488178797658132) (lf 8523603999) (lf 8523603999)) (node (lf 3326247) (lf 8191120055436793167880) (lf 3326247) (lf 3326247))) (node (node (lf 1564831) (lf 1008892084881031196) (lf 1044942872669372484) (lf 1564831)) (node (lf 1026937276696404100) (lf 1035933474257322048) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029808136231) (lf 1103500666968145956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 7010528436916257636364) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 85771236130844) (lf 8191210135125922136086) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 868392) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 1026937271729553492) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 134702925660222) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 828755801064947750) (lf 1433739)) (node (lf 106114751766673) (lf 1026926274868150324) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 1130484879457419272) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303889002688) (lf 828743704423596040) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220745) (lf 9329164394) (lf 8191327243009885143088) (lf 1220745)) (node (lf 105565935485086) (lf 1008908577555447866) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025179345) (lf 1130496975025029142) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 1044936277747367944) (lf 3522869) (lf 3522869))) (node (node (lf 1843345) (lf 1008892086894460956) (lf 999917870841004102) (lf 1843345)) (node (lf 57729796874309) (lf 954873077803089992) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500754985) (lf 1130511269750145062) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506533) (lf 972854491232124940) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 136348770959400) (lf 747682205236772890) (lf 319495)) (node (lf 11068532859376786243596) (lf 837764095804915756) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123159329702032) (lf 125352782102618) (lf 123159329702032) (lf 123159329702032)) (node (lf 2039929) (lf 1103512763743715396) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 1044936279760633894) (lf 9731940489)) (node (lf 1387172460461703204) (lf 622644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905947) (lf 1103489669972656136) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 7674521149379438624776) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 774704902915325980) (lf 118759604551750) (lf 85231410240267290920763402)) (node (lf 9445602264933595545776) (lf 123157785346106) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369789635) (lf 1130493676758532122) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 936823494653034504) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 94566456066088) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013001) (lf 9150611991234194735176) (lf 119311039013001) (lf 119311039013001)) (node (lf 61030211084363) (lf 1103489672254357546) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 792714902975676436) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 8560289130689348747284) (lf 286739)) (node (lf 6912548903) (lf 1026930672914726952) (lf 6912548903) (lf 6912548903)) (node (lf 13624688778) (lf 1035951066443415628) (lf 13624688778) (lf 13624688778)) (node (lf 15906676909) (lf 1130514568956166192) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 425995) (lf 7010528450110397169700) (lf 1155211)) (node (lf 3288719399) (lf 8265096202707324796972) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 126459138850916) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056379) (lf 1130525566220091472) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 7969786166841337839658) (lf 12013723795)) (node (lf 105015911211163) (lf 125351439925300) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 1130494775330652172) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 828753600028393480) (lf 3195163) (lf 3195163))) (node (node (lf 12684861581) (lf 864776896402423836) (lf 7969876249829001691198) (lf 12684861581)) (node (lf 117111478853827) (lf 1008911876090331200) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074085041039229124) (lf 1130500274499485732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375445) (lf 6124994649384040972300) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 900805692213133323) (lf 792716002487304214) (lf 1335443)) (node (lf 57727649128457) (lf 7114276904) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 136347898544204) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 138002266783818) (lf 811091) (lf 811091))) (node (node (lf 253969) (lf 105562445135936) (lf 1044936279626416164) (lf 253969)) (node (lf 12819226791) (lf 1026915281496997932) (lf 12819226791) (lf 12819226791)) (node (lf 1540282755513466950) (lf 137999716098084) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 1941725) (lf 6051162634893771505672) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 15435874315) (lf 1071957878195994672) (lf 1237015)) (node (lf 4362592287) (lf 8412580091001303466042) (lf 4362592287) (lf 4362592287)) (node (lf 15034212510) (lf 134702523645972) (lf 15034212510) (lf 15034212510)) (node (lf 3195179) (lf 7674638242969750470664) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 8265096193911231774748) (lf 8560226106682844512324) (lf 14966579355)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 1103509463061299236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277151) (lf 7674638245168773726220) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000343173) (lf 102263909990440) (lf 1044917583901933590) (lf 10000343173)) (node (lf 837765199679471754) (lf 864785690750517292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750395921) (lf 1117009263874359380) (lf 53331750395921) (lf 53331750395921)) (node (lf 1859763) (lf 1130522266477199422) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 109960223506504) (lf 828759099599880230) (lf 1695879)) (node (lf 864788446912544912) (lf 105561572507700) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 1103472077786349576) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 7969660047360073564168) (lf 3227907) (lf 3227907))) (node (node (lf 14564139157) (lf 1106046) (lf 909831590682116158) (lf 14564139157)) (node (lf 21475369022) (lf 102263037722682) (lf 21475369022) (lf 21475369022)) (node (lf 15101305049) (lf 138001058545686) (lf 15101305049) (lf 15101305049)) (node (lf 3522871) (lf 7453340364479616499720) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 1035913684658733084) (lf 1071978764487606342) (lf 2617548835)) (node (lf 57729259970569) (lf 8265096218100487585864) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139051561) (lf 1103496269055787046) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457383) (lf 7231799298206673846292) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1368199) (lf 11543085063) (lf 855785094605422618) (lf 1368199)) (node (lf 130303739125925) (lf 864785693569187884) (lf 130303739125925) (lf 130303739125925)) (node (lf 745555) (lf 868442) (lf 745555) (lf 745555)) (node (lf 1693419988130267224) (lf 138002668585030) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187977) (lf 14227767307) (lf 8191210143922015158310) (lf 1187977)) (node (lf 4228276247) (lf 1008922871206674484) (lf 4228276247) (lf 4228276247)) (node (lf 104576584825608357357961242) (lf 1103492968507588616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 7010456377123196321800) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 94568469331996) (lf 936859785516154954) (lf 102814874558611)) (node (lf 5570601027) (lf 1035930175990972474) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 134702523695130) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 1071931485487415304) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275619) (lf 426024) (lf 55528894275619) (lf 55528894275619)) (node (lf 972891882211803272) (lf 13422641224) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076801099) (lf 1103492970789290026) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539315) (lf 936849887495585812) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 6125057705276382412822) (lf 1106053)) (node (lf 126455045701766) (lf 123151745384488) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162635) (lf 123153758814284) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324303) (lf 1130522265537675312) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42333143932933) (lf 864793392365174842) (lf 7010555471708161441828) (lf 42333143932933)) (node (lf 4228243499) (lf 954857687458938924) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 136354743648356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711434936395595868) (lf 1130534362313244752) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1220629) (lf 15033524320) (lf 1071957877793341482) (lf 1220629)) (node (lf 9224218816401005428890) (lf 15435874356) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 134702523580428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 7969741112153366380552) (lf 3522845) (lf 3522845))) (node (node (lf 2080595991) (lf 105563585773596) (lf 7969903271426765963326) (lf 2080595991)) (node (lf 117111478853765) (lf 12885524544) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1130507971080994852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539285) (lf 828747003226963980) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 85771235967004) (lf 909828289865531414) (lf 1089541)) (node (lf 58827831894059) (lf 123152416636968) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 14227816532) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 134704671424600) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 12886007872) (lf 936838887815823396) (lf 647215)) (node (lf 26941189365801) (lf 94566456573996) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973385289) (lf 16845832309) (lf 5973385289) (lf 5973385289)) (node (lf 69826438225983) (lf 630578719320277000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659209) (lf 126452293746699) (lf 8560145030894435418160) (lf 10134659209)) (node (lf 8523341883) (lf 9150449853951027707962) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 1130514567077117972) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 8781442887394336833544) (lf 3457325) (lf 3457325))) (node (node (lf 1302685) (lf 1008892084881145884) (lf 972888576092618822) (lf 1302685)) (node (lf 40136939708425) (lf 1026926276613275712) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108013067185963174) (lf 1130496976098770982) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440993) (lf 101164465569804) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 116557292929064) (lf 8191327228716233981974) (lf 11074117765)) (node (lf 24741897609229) (lf 94565113954348) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502259728) (lf 1026943867054456922) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 991349) (lf 1130534361105285182) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 125351037075467) (lf 8560081975002093977638) (lf 7600842271574581133446)) (node (lf 434227) (lf 1026930672914726964) (lf 434227) (lf 434227)) (node (lf 136904298930377) (lf 1130494775062216712) (lf 136904298930377) (lf 136904298930377)) (node (lf 3318163) (lf 6051207670890045292552) (lf 3318163) (lf 3318163))) (node (node (lf 14564139145) (lf 136348771008632) (lf 1071961177267748926) (lf 14564139145)) (node (lf 106115691389105) (lf 954865384040333370) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 137998776188950) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 8560145008904202862600) (lf 3522875) (lf 3522875))) (node (node (lf 6644129827) (lf 10470015004) (lf 8191327260602071187536) (lf 6644129827)) (node (lf 57730333745161) (lf 109958277054536) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608659657) (lf 1130525563401519142) (lf 128108608659657) (lf 128108608659657)) (node (lf 3441003) (lf 738671707447132180) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 94567329153068) (lf 7969849208440028119066) (lf 9740205138888510980100)) (node (lf 130304007577765) (lf 900814489514475564) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1032282) (lf 14295916691) (lf 14295916691)) (node (lf 141303956054201) (lf 134705744511046) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1712273) (lf 123154631229530) (lf 972868784883286054) (lf 1712273)) (node (lf 170427658059798) (lf 1117009263874179124) (lf 170427658059798) (lf 170427658059798)) (node (lf 1810525) (lf 1103500665089097736) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 6125057697579801018376) (lf 3293453) (lf 3293453))) (node (node (lf 837755303000948874) (lf 954848888547082268) (lf 972891881070067792) (lf 837755303000948874)) (node (lf 14161584323) (lf 1116994970223198266) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 137999044624410) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342663) (lf 7969930263337716285448) (lf 3342663) (lf 3342663))) (node (node (lf 29140078338053) (lf 102260621656104) (lf 29140078338053) (lf 29140078338053)) (node (lf 8560262142083443753096) (lf 116554273030220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 109412288176133265261609034) (lf 1103503965905731626) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 8191210134026410508308) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 9060024331) (lf 8191093041535610290198) (lf 1597573)) (node (lf 22542605918217) (lf 1008922871206674472) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 125352782102604) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040902830) (lf 1130534360165761072) (lf 16040902830) (lf 16040902830))) (node (node (lf 81000834017446539126980612) (lf 1035930178205564986) (lf 8191147092427720228900) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 94566456442924) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 15436071014) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056381) (lf 1103512765085892696) (lf 2056381) (lf 2056381))) (node (node (lf 10182836931262867980292) (lf 123154363039840) (lf 855785096081817648) (lf 10182836931262867980292)) (node (lf 12685107357) (lf 8456585268) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701855) (lf 1130517865075179532) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 828755799051681800) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 8265042150715703230492) (lf 8781623061066245931070) (lf 6375596055)) (node (lf 954873085387358340) (lf 8412670166292385923136) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 1103492970386636836) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178841) (lf 8191093036038052151308) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630585349) (lf 1116978478555529244) (lf 1044936278686892054) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1117018059967332392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 123159530176596) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 134705745166440) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 1116998270033264704) (lf 8191291207615796346916) (lf 1302673)) (node (lf 11215841098488869093392) (lf 12482723892) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901705) (lf 138002668888144) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544365527102) (lf 5534689829625983565832) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1515671) (lf 1138794) (lf 1044931877553094704) (lf 1515671)) (node (lf 864796144299262110) (lf 900822187169611834) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348696) (lf 1130488178931875862) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391797) (lf 909828288926007304) (lf 3391797) (lf 3391797))) (node (node (lf 1286289) (lf 8412724189696705167388) (lf 972891874627551302) (lf 1286289)) (node (lf 57730333745223) (lf 105561572851776) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755045) (lf 101166210834470) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375461) (lf 1071957875780075532) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221798021) (lf 1105960) (lf 6493992588950267789338) (lf 13221798021)) (node (lf 59926672416781) (lf 7084387488397454164012) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 1117015860944044122) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040053) (lf 1103500669115629636) (lf 2040053) (lf 2040053))) (node (node (lf 5435957261) (lf 1105996) (lf 909828290939273254) (lf 5435957261)) (node (lf 417827) (lf 6040420404) (lf 417827) (lf 417827)) (node (lf 1117015867454554312) (lf 134702523547656) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3449251) (lf 828744803935240200) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 1008892084880736284) (lf 972885284000301124) (lf 50029725442067)) (node (lf 12953559225) (lf 102261695660090) (lf 12953559225) (lf 12953559225)) (node (lf 7181492323) (lf 1103503964563554326) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 7969876220142187741192) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 1035922479140667432) (lf 8781695132953935151192) (lf 15235063971)) (node (lf 128107668906181) (lf 123158724870216) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 1130534359494672422) (lf 128108541542600) (lf 128108541542600)) (node (lf 3285391) (lf 828753600833699860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004101) (lf 9328754740) (lf 6272640672762163413028) (lf 13490004101)) (node (lf 6936768500368374268044) (lf 954857684640301100) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133264076869) (lf 9150612004428334268512) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445854497302812229816) (lf 1130522267282505802) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812111379) (lf 9329000538) (lf 8191327237512327004198) (lf 1812111379)) (node (lf 34638576115755) (lf 7114276916) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869853) (lf 1130531058946473992) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 7010501413119470108680) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 85770363109404) (lf 999917876880851032) (lf 51129237069837)) (node (lf 55531042021443) (lf 900825483691229248) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 1130525562596212762) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3342667) (lf 8560262102494514708488) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565637) (lf 105559156588584) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 14227767372) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176132714901618730) (lf 1103512761998884906) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3187075) (lf 972858889278636052) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 8560226080294565445652) (lf 548869)) (node (lf 1026915284114751620) (lf 105561572507688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 737356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 1103489672657010736) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 126452897726516) (lf 8560036937906308562980) (lf 221195)) (node (lf 8707709976289488437388) (lf 1116987273641558060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726246480931749908) (lf 136354475212896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007723) (lf 972891876573773904) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 9060728922) (lf 8781695105466144456742) (lf 10134659219)) (node (lf 11585104751532957909018) (lf 15033172020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820701) (lf 1130488178260787212) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 8560027915313891016712) (lf 3227925) (lf 3227925))) (node (node (lf 12684861595) (lf 7379562406379015110684) (lf 1071984267011932264) (lf 12684861595)) (node (lf 55531042021381) (lf 900825487046672448) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307766132933) (lf 1130496975964553252) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244369) (lf 828743704692031500) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204363) (lf 85771235426332) (lf 8191102048734865047574) (lf 1204363)) (node (lf 26940786647049) (lf 116556688949288) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 8456585292) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 16443179078) (lf 1007715) (lf 1007715))) (node (node (lf 774698310208405636) (lf 1116994971498381370) (lf 936849888569327652) (lf 774698310208405636)) (node (lf 11745452199) (lf 1026915280154820652) (lf 11745452199) (lf 11745452199)) (node (lf 6376022087) (lf 134699302215688) (lf 6376022087) (lf 6376022087)) (node (lf 2007277) (lf 1103512766159634536) (lf 2007277) (lf 2007277))) (node (node (lf 14295408773) (lf 1117018060974129252) (lf 972878686393663536) (lf 14295408773)) (node (lf 4362592315) (lf 7822284280641524072506) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 1130494775867523092) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 828759097586614280) (lf 3457321) (lf 3457321))) (node (node (lf 1826975) (lf 1026906483658948636) (lf 1071964470836248644) (lf 1826975)) (node (lf 6912811079) (lf 105560230543424) (lf 6912811079) (lf 6912811079)) (node (lf 13208364209916567371846) (lf 999889285082234916) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3473755) (lf 7969759128750899150860) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 94567328481320) (lf 7969876227838769135638) (lf 4630683653)) (node (lf 783720904639398026) (lf 8456585256) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1071978771065200842) (lf 126458065109076) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056403) (lf 138001460543550) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 7010528451209908797478) (lf 1695883)) (node (lf 864788446912544912) (lf 1035933474257109044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987481672) (lf 1103464381204840456) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3162371) (lf 7231790284410349322248) (lf 3162371) (lf 3162371))) (node (node (lf 1515669) (lf 16644104312) (lf 8560262124484747264048) (lf 1515669)) (node (lf 105015844126878) (lf 1035930175722324026) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101321433) (lf 1103478675795738646) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 1071957875511640072) (lf 3359031) (lf 3359031))) (node (node (lf 1843393) (lf 1026906484061798428) (lf 1044953867785797702) (lf 1843393)) (node (lf 44535120437257) (lf 1008916274136842312) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273269289) (lf 134701315047462) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539301) (lf 7969930265536739541004) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 9060728872) (lf 8191102050933888303130) (lf 581639)) (node (lf 97318390292645) (lf 837764097147093036) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 126450951569498) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 1130534361507938372) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187981) (lf 1035944471588290644) (lf 1071957877524906022) (lf 1187981)) (node (lf 1387172460461703188) (lf 136347495530548) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 74774642999304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 7822194192156302082076) (lf 122058139484230) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1008908579568877626) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 972852292208869384) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 105557411659816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 1026930674659786824) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030211084331) (lf 1130511270018580522) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 7969786154746709934100) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 6125012669280108625942) (lf 548883)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113263322349706) (lf 123152416637004) (lf 113263322349706) (lf 113263322349706)) (node (lf 1957999) (lf 1103496269726875696) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 136348502523956) (lf 7674611236765148987428) (lf 1269899)) (node (lf 4228259887) (lf 8486457131592242069548) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 15301689444) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007725) (lf 1103509466014089296) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 15033171975) (lf 855785095679164458) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 15301640244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 1130496974353940492) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 7010510420318724866056) (lf 3244315) (lf 3244315))) (node (node (lf 14832345229) (lf 8265006121918684200988) (lf 936853181466984510) (lf 14832345229)) (node (lf 125907571876035) (lf 1026926274868248640) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229092) (lf 134702523777060) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391829) (lf 6272568601973985820684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 85771235721244) (lf 855785094336987158) (lf 1597587)) (node (lf 10920940892388331929636) (lf 737320) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 1008922871206723668) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 134704134553680) (lf 811059) (lf 811059))) (node (node (lf 385041) (lf 1008911878707740736) (lf 1071957877390688292) (lf 385041)) (node (lf 16040452263) (lf 126455380754476) (lf 16040452263) (lf 16040452263)) (node (lf 1540282755513466902) (lf 134701181263908) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 1941693) (lf 6272523563778688778248) (lf 1941693) (lf 1941693))) (node (node (lf 253975) (lf 15436177510) (lf 855780690921766960) (lf 253975)) (node (lf 8523358271) (lf 8486367067296275890234) (lf 8523358271) (lf 8523358271)) (node (lf 123160269275294) (lf 138001058529300) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244331) (lf 7969786148149640167432) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 954848890023739420) (lf 8191327254005001420868) (lf 12819095703)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365787996386) (lf 1103512761596231716) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3318163) (lf 7969786150348663422988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 105562444922920) (lf 1071939182068809750) (lf 11074084997)) (node (lf 1417261) (lf 900814488306352172) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 116556689129556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 6040420363) (lf 7010555472807673069606) (lf 1433759)) (node (lf 105564995960976) (lf 109956263641140) (lf 105564995960976) (lf 105564995960976)) (node (lf 136903762026697) (lf 1130493675550572552) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 8191020976244990836744) (lf 3252619) (lf 3252619))) (node (node (lf 1515657) (lf 1032203) (lf 936853188446388286) (lf 1515657)) (node (lf 175926223028272) (lf 8265096210403906191418) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101272273) (lf 1130507970141470742) (lf 15101272273) (lf 15101272273)) (node (lf 3359035) (lf 7674701293364533772296) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 10469851164) (lf 1071984262045827142) (lf 2885984291)) (node (lf 57730333810761) (lf 8486457146985404858440) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500509225) (lf 1130517866820010022) (lf 66527500509225) (lf 66527500509225)) (node (lf 3228009) (lf 7674521155976508391444) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 11543085067) (lf 101165405093914) (lf 1122313)) (node (lf 130303739125901) (lf 105564659515436) (lf 130303739125901) (lf 130303739125901)) (node (lf 680003) (lf 136347495776346) (lf 680003) (lf 680003)) (node (lf 136905775456441) (lf 134704670638150) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 8560145025396877279270) (lf 11879456905)) (node (lf 4228177943) (lf 1026937269984591924) (lf 4228177943) (lf 4228177943)) (node (lf 104576584825608357357895706) (lf 1130514566271811592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 693629114103578632) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 864776894657495068) (lf 972888582535184458) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 126456320278586) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 138001058578458) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211591) (lf 7674755336560062316552) (lf 3211591) (lf 3211591))) (node (node (lf 29140078370853) (lf 136347495333928) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249731208) (lf 109959619362888) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076801067) (lf 1130514568553513002) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 972878684514615316) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 6272631657866327261206) (lf 1138821)) (node (lf 126455515504774) (lf 125351037075496) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921869) (lf 125351439925324) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 1103503966308384816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 102263910137914) (lf 792723699068698660) (lf 42334217805837)) (node (lf 7449468971) (lf 1035922479141044268) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 15301853284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105595) (lf 1103503968992739416) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465171) (lf 1117015860944044039) (lf 7969849217236121141290) (lf 29139004465171)) (node (lf 9224227823600260169882) (lf 126452293746740) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338127) (lf 1130507969470382092) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 8560036922513145774088) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 864776898818342940) (lf 7969930293024530235454) (lf 4228112411)) (node (lf 125907571875973) (lf 105561572606016) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1103489671851704356) (lf 1892455) (lf 1892455)) (node (lf 3359063) (lf 7010501415318493364236) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 10470088732) (lf 936849887629803542) (lf 872488965)) (node (lf 58827831861283) (lf 15033172008) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 116556688998484) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 118759604838488) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 972867685371658276) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 136350985551916) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901717) (lf 138001460928574) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884832075870) (lf 7674476113383164837896) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 12416376981) (lf 126453166358630) (lf 936845484885590064) (lf 12416376981)) (node (lf 69823216705567) (lf 864793391492759610) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690051153) (lf 1130517865612050452) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178801) (lf 855785093397463048) (lf 3178801) (lf 3178801))) (node (node (lf 12953313437) (lf 85769021243420) (lf 999910174259494982) (lf 12953313437)) (node (lf 48933703852103) (lf 126456722931776) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996326) (lf 1103478676869480486) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490145) (lf 909828289194442764) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 8560262110191096102934) (lf 13221601413)) (node (lf 59926403964941) (lf 11543150636) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085573321) (lf 1035951066443415642) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 134703328313412) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 7114162183) (lf 855785095410728998) (lf 1187857)) (node (lf 3959857203) (lf 13422362676) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 1130496974085505032) (lf 15101272265) (lf 15101272265)) (node (lf 3326211) (lf 6124994647185017716744) (lf 3326211) (lf 3326211))) (node (node (lf 972878684649324680) (lf 864776894657396764) (lf 107764488126532) (lf 972878684649324680)) (node (lf 12953575609) (lf 1008908577555562554) (lf 12953575609) (lf 12953575609)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8781505937789120135176) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 864785690750451752) (lf 8560262142076933308496) (lf 11208532131)) (node (lf 119311039013061) (lf 13422510152) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 1103509463195516966) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457387) (lf 7674584206371291693076) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 105562444922932) (lf 8191210137324945391642) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 900814490588217388) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 136347898544218) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 134706147213382) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14027202705) (lf 125351037190155) (lf 999890383050162214) (lf 14027202705)) (node (lf 16711688377) (lf 116556688949300) (lf 16711688377) (lf 16711688377)) (node (lf 6510321755) (lf 1103503963624030216) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 6272631650169745866760) (lf 3326221) (lf 3326221))) (node (node (lf 837756402512576650) (lf 1008892084880834588) (lf 999913478834339920) (lf 837756402512576650)) (node (lf 15235326147) (lf 102263037968442) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971941) (lf 1130514567479771162) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162443) (lf 8191291192222633558024) (lf 3162443) (lf 3162443))) (node (node (lf 55528894341157) (lf 1035930175722176552) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1008922871206674508) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 1130525563669954602) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 882786895523250196) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 1105931) (lf 6494001593950499291158) (lf 1138823)) (node (lf 57727112241189) (lf 1026937269984591912) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 15435874380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407076245678) (lf 104465953628222) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017453136398098442) (lf 102263910383674) (lf 8560081973902582349860) (lf 81000834017453136398098442)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 5973368903) (lf 16643981418) (lf 5973368903) (lf 5973368903)) (node (lf 2105589) (lf 1130534362850115672) (lf 2105589) (lf 2105589))) (node (node (lf 10182981046450943836164) (lf 123154631475296) (lf 882806693846089776) (lf 10182981046450943836164)) (node (lf 12953559213) (lf 16643981364) (lf 12953559213) (lf 12953559213)) (node (lf 8523604059) (lf 1130525561656688652) (lf 8523604059) (lf 8523604059)) (node (lf 3211559) (lf 7010528434717234380808) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 109961632350236) (lf 8781695118660283990078) (lf 6375858207)) (node (lf 1026930679425286276) (lf 116561118134336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808365639) (lf 1130514568150859812) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277145) (lf 6272640659568023879692) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1409392645) (lf 1116978478823964700) (lf 1071957876451164182) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 125352782102568) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 134706147819630) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 105562176995392) (lf 8191327236412815376420) (lf 1433745)) (node (lf 11215908654132681342992) (lf 102263037575220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 138003608412254) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249018081) (lf 6124985639985762959368) (lf 17249018081) (lf 17249018081))) (node (node (lf 1777815) (lf 136348502524010) (lf 7969930285327948841008) (lf 1777815)) (node (lf 105565935583406) (lf 109963645616186) (lf 105565935583406) (lf 105565935583406)) (node (lf 1585320401457348688) (lf 1103472078725873686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424565) (lf 936849886690279432) (lf 3424565) (lf 3424565))) (node (node (lf 1581213) (lf 8486511165991677591580) (lf 999913472794427462) (lf 1581213)) (node (lf 48933166964745) (lf 136352327729216) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273498697) (lf 138001058676774) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391845) (lf 7969849200743446724620) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 327691) (lf 8191093043734633545754) (lf 1105927)) (node (lf 59926403915789) (lf 837764093791649836) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912791167120) (lf 123153758814298) (lf 114912791167120) (lf 114912791167120)) (node (lf 2007269) (lf 1103503967650562116) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 1138764) (lf 936849888703545382) (lf 3288473609)) (node (lf 417811) (lf 123151745384500) (lf 417811) (lf 417811)) (node (lf 52233044189267) (lf 101164197568520) (lf 52233044189267) (lf 52233044189267)) (node (lf 3547567) (lf 7010438362724686807048) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 10469310492) (lf 999906881764573252) (lf 50031738724379)) (node (lf 12953559217) (lf 12482986042) (lf 12953559217) (lf 12953559217)) (node (lf 7181459523) (lf 1130525562327777302) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 8191237149027105013768) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 94565113888808) (lf 8781695136252470034526) (lf 11476983971)) (node (lf 119310502109321) (lf 1008916276150272072) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117020816129425608) (lf 1130500274902138922) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309935) (lf 747678906701889556) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13490069641) (lf 116557292929076) (lf 6494001601647080685604) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 94564040409132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933972254741) (lf 126458870415456) (lf 48933972254741) (lf 48933972254741)) (node (lf 9187586568371679461560) (lf 1103503968053215306) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5570207763) (lf 737291) (lf 8560262118987189125158) (lf 5570207763)) (node (lf 34638576115739) (lf 737332) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 1103512759717183496) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 738665110377365512) (lf 3260687) (lf 3260687))) (node (node (lf 1279072873654468620) (lf 7084387479601361141788) (lf 1044953873154637912) (lf 1279072873654468620)) (node (lf 46734412161093) (lf 900825484630753344) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 1130534358689366042) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457357) (lf 8781623031379431981064) (lf 3457357) (lf 3457357))) (node (node (lf 94569074278532) (lf 1008911876090232872) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 1117009263874179148) (lf 58829979607107) (lf 58829979607107)) (node (lf 1941613) (lf 1130534359763107882) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 999880487445512212) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548871) (lf 3473789) (lf 8191327227616722354196) (lf 548871)) (node (lf 125355869642884) (lf 109956263641128) (lf 125355869642884) (lf 125355869642884)) (node (lf 113263322349706) (lf 8456454220) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315693613) (lf 134701986136112) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 126453166161972) (lf 8781397866791225835556) (lf 352267)) (node (lf 1433647) (lf 94566456328236) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 15033417824) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007707) (lf 1130522267685158992) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 8456454155) (lf 828759099868315690) (lf 10403094675)) (node (lf 11585104751532957843482) (lf 1117015860944044084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241755165) (lf 1103472078054785036) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 6272640657369000624136) (lf 3277077) (lf 3277077))) (node (node (lf 86322065875085) (lf 864776895462899740) (lf 882809985267433534) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 954868679756578880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 792723702222815268) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293521) (lf 666609715362562060) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1335435) (lf 85771235524636) (lf 828759098526138390) (lf 1335435)) (node (lf 57727649128485) (lf 123151745499176) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 16643981388) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 16845832262) (lf 1007699) (lf 1007699))) (node (node (lf 774704907479523466) (lf 102263910547514) (lf 972878685588357156) (lf 774704907479523466)) (node (lf 12819226795) (lf 125355869110316) (lf 12819226795) (lf 12819226795)) (node (lf 5570617367) (lf 137998105485324) (lf 5570617367) (lf 5570617367)) (node (lf 2007261) (lf 1130534363923857512) (lf 2007261) (lf 2007261))) (node (node (lf 117108525670533) (lf 126453166194790) (lf 999900284157935664) (lf 117108525670533)) (node (lf 69823350956091) (lf 864793389076840506) (lf 69823350956091) (lf 69823350956091)) (node (lf 15034212558) (lf 1130496974890811412) (lf 15034212558) (lf 15034212558)) (node (lf 3522857) (lf 7010555456314998652936) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 85769021128732) (lf 7969930296323065118788) (lf 10671579287)) (node (lf 6912794691) (lf 12885639232) (lf 6912794691) (lf 6912794691)) (node (lf 13208364209916567371814) (lf 1103503965503078436) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3490139) (lf 828759097855049740) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 9060122664) (lf 936831191234428950) (lf 4630814725)) (node (lf 837765199746654346) (lf 16643981352) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1712209) (lf 1035944470984310868) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1130514569895690302) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 13422878792) (lf 7453250308979743342630) (lf 1302663)) (node (lf 105564995961004) (lf 105560230330420) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709622493385) (lf 1130485978969063432) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 666607516339306504) (lf 3187075) (lf 3187075))) (node (node (lf 1777813) (lf 16643981323) (lf 882809992917844030) (lf 1777813)) (node (lf 1581121) (lf 102261695545402) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1130500273559961622) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 7231979435594699227144) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880251736208) (lf 125354795368476) (lf 1071975465952673862) (lf 1008911880251736208)) (node (lf 57730333745221) (lf 13422395464) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 137999849930790) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 8191327223218675843084) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 1035922481624170540) (lf 828755800259641370) (lf 1122439)) (node (lf 97318390292621) (lf 864785691555921964) (lf 97318390292621) (lf 97318390292621)) (node (lf 696403) (lf 15435874394) (lf 696403) (lf 696403)) (node (lf 206716307144808) (lf 138002265882694) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 11879456909) (lf 14227767303) (lf 855775193363628070) (lf 11879456909)) (node (lf 1387172460461588500) (lf 8456339508) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 134699301781512) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 8191029983444245594120) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 774704903854850076) (lf 127555697705030) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 999873890375745544) (lf 3227973) (lf 3227973))) (node (node (lf 1351717) (lf 109955995041832) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 126457259802696) (lf 128107668906121) (lf 128107668906121)) (node (lf 59930565173323) (lf 134701583482922) (lf 59930565173323) (lf 59930565173323)) (node (lf 3473779) (lf 8560081965106489327636) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 6272586621870053474326) (lf 548899)) (node (lf 95668720124038) (lf 116553870311464) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388921925) (lf 15033172044) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 1130517867491098672) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1400971) (lf 136348770959412) (lf 7969759141945038684196) (lf 1400971)) (node (lf 7449485359) (lf 954857686116761644) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 1117018059967381604) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007709) (lf 1130531063778312272) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 15033491552) (lf 936849888971980842) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1117018059967332404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 1103478675124649996) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 747672309632122888) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 8412580074508629049372) (lf 972881979022819390) (lf 8117414155484147122316)) (node (lf 125908377182403) (lf 1035933474257207360) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003056068993060733092) (lf 101166076616740) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424597) (lf 828744804203675660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 85771235835932) (lf 882806692101259286) (lf 1597603)) (node (lf 1400875) (lf 8456454184) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1035944469373599828) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 114361558327376) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 1035933476472012864) (lf 8191210142822503530532) (lf 385055)) (node (lf 16040583343) (lf 11543593004) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 137999850315814) (lf 1777753) (lf 1777753)) (node (lf 1810621) (lf 6493884492663606050824) (lf 1810621) (lf 1810621))) (node (node (lf 86871553228934) (lf 1117019160754192486) (lf 7969849220534656024624) (lf 86871553228934)) (node (lf 69823350956063) (lf 864793390150582330) (lf 69823350956063) (lf 69823350956063)) (node (lf 123160269275294) (lf 1130507970007253012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260715) (lf 8191147077034557440008) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 116558702215196) (lf 8560262135479863541828) (lf 14966579351)) (node (lf 48933166964805) (lf 1008911878103760960) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394278) (lf 1130534359360454692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375457) (lf 855785093665898508) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 9060319272) (lf 7969930271034297679894) (lf 13221568645)) (node (lf 26941055131685) (lf 94563100688428) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 136353669906516) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224480056518695862450) (lf 1103509464806129726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 9328869452) (lf 792724798580326438) (lf 1695903)) (node (lf 105564995944592) (lf 954873077803057204) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368585) (lf 747672312786239496) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 8559955857719852957704) (lf 3260675) (lf 3260675))) (node (node (lf 1777801) (lf 1138814) (lf 972881985465417790) (lf 1777801)) (node (lf 21475369008) (lf 954865382698156090) (lf 21475369008) (lf 21475369008)) (node (lf 17248821465) (lf 1130511268676403222) (lf 17248821465) (lf 17248821465)) (node (lf 3391803) (lf 7969849198544423469064) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 85770363551772) (lf 8191291228506517274698) (lf 2886000675)) (node (lf 48933703852041) (lf 116561655005256) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757368004680) (lf 1103500667102363686) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359083) (lf 8191029990041315360788) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926016521) (lf 11543863340) (lf 936849887898239002) (lf 40134926016521)) (node (lf 103915728511141) (lf 864785694911365164) (lf 103915728511141) (lf 103915728511141)) (node (lf 679955) (lf 8456585306) (lf 679955) (lf 679955)) (node (lf 141303956185305) (lf 134705073340486) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940553) (lf 116557293273172) (lf 8781505954281794551846) (lf 14026940553)) (node (lf 170428463464486) (lf 116555346772020) (lf 170428463464486) (lf 170428463464486)) (node (lf 104576584816600607743361050) (lf 1103496267042521096) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7969687068957837836296) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 900805692213329948) (lf 999910180299456586) (lf 711654513434574986)) (node (lf 5570617411) (lf 1035930177333149754) (lf 5570617411) (lf 5570617411)) (node (lf 59930162520133) (lf 1130507970409906202) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227975) (lf 7969903241739952013320) (lf 3227975) (lf 3227975))) (node (node (lf 55528357437477) (lf 8456142888) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044953874296242312) (lf 136352864600136) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61030076604459) (lf 1130517867088445482) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 999900282278887444) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 6493992586751244533782) (lf 1204357)) (node (lf 1035923583015338118) (lf 622632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 15301640268) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1130525564072607792) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 80999653353768227677749252) (lf 102263641817146) (lf 7674638258362913259556) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 94565114265644) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 15435907174) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056429) (lf 1130525566756962392) (lf 2056429) (lf 2056429))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 8781505956480817807402) (lf 46732801187861)) (node (lf 12953559227) (lf 868404) (lf 12953559227) (lf 12953559227)) (node (lf 8523620447) (lf 137998105100300) (lf 8523620447) (lf 8523620447)) (node (lf 3260709) (lf 8781397851398063046664) (lf 3260709) (lf 3260709))) (node (node (lf 6375596059) (lf 900805692481929244) (lf 8191291221909447508030) (lf 6375596059)) (node (lf 125908377182341) (lf 954868680159297600) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 134701180829732) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424599) (lf 7674584201973245181964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 972878684648833046) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1117015860944044072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8412724220483030745172) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 138003206307928) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 12886040640) (lf 999889283538534436) (lf 1187979)) (node (lf 35737416605737) (lf 11543756844) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288969) (lf 16845283398) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884832075838) (lf 7969624018563054534664) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 14563860629) (lf 868359) (lf 972874282441424944) (lf 14563860629)) (node (lf 8523341855) (lf 900822186095870010) (lf 8523341855) (lf 8523341855)) (node (lf 53332690018385) (lf 1130525562193559572) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 882806691161735176) (lf 3309873) (lf 3309873))) (node (node (lf 1581215) (lf 10469720092) (lf 1044946171204288582) (lf 1581215)) (node (lf 57729796874311) (lf 1035933475868033088) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846502) (lf 1130500274633703462) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 936849886958714892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 126450682626059) (lf 8781623039076013375510) (lf 11074183301)) (node (lf 26941055082509) (lf 1116987273641361452) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085524113) (lf 123152416637018) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 138001863196740) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 7114162187) (lf 882806693175001126) (lf 1140957193)) (node (lf 3557187603) (lf 1117002666804314164) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 1103478674856214536) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 6272568599774962565128) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 85767007567900) (lf 909834889216999492) (lf 1269787)) (node (lf 12953575601) (lf 1026922976333479994) (lf 12953575601) (lf 12953575601)) (node (lf 7181475939) (lf 1130517865746268182) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 882780298453483528) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 900814488306286632) (lf 8781623070961850581072) (lf 11476967587)) (node (lf 128107132035269) (lf 109959619231816) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1130531060959739942) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506539) (lf 8191093040436098662420) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9740205152082650513412) (lf 109960223064116) (lf 8781505947684724785178) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 1026943867457142880) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812360920) (lf 138004682096710) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 126453166162010) (lf 1044926379994955814) (lf 1204243)) (node (lf 16644571321) (lf 123151745499188) (lf 16644571321) (lf 16644571321)) (node (lf 6241869909) (lf 1130525561388253192) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 6493992579054663139336) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 1026906483658752028) (lf 1044949475108126800) (lf 1286173)) (node (lf 1613893) (lf 12483280954) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 1130517866014703642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 8560226073697495678984) (lf 3195211) (lf 3195211))) (node (node (lf 88255274378863047984037892) (lf 102261695397928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 1035944469373550668) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261412394) (lf 1103509463463952426) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506553) (lf 7674728321559367811092) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 136348770959367) (lf 828753600967917590) (lf 1204359)) (node (lf 26940786663433) (lf 116555346772008) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 126452293746764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040706222) (lf 134702926594110) (lf 16040706222) (lf 16040706222))) (node (node (lf 95118293049477) (lf 12482723851) (lf 8781442902787499622436) (lf 95118293049477)) (node (lf 11879702695) (lf 1008900881645305900) (lf 11879702695) (lf 11879702695)) (node (lf 6376071239) (lf 1032298) (lf 6376071239) (lf 6376071239)) (node (lf 2105581) (lf 1103509466953613406) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 1035953267949748324) (lf 101166881488944) (lf 14295408787)) (node (lf 12953559197) (lf 1032244) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451407) (lf 1130534357749841932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 765686708141637640) (lf 3227943) (lf 3227943))) (node (node (lf 1302683) (lf 954848888547278876) (lf 936856480001867844) (lf 1302683)) (node (lf 8412670170696942895236) (lf 954868682575216704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808365607) (lf 1103496268921569316) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 828753600296828940) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 85770967695388) (lf 855766397270605846) (lf 2483134469)) (node (lf 102816082665643) (lf 15435874344) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 125358553464916) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 138004682702958) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 954873081225707592) (lf 8560262117887677497380) (lf 1695889)) (node (lf 11215908654132681310224) (lf 900825483422728244) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769429) (lf 138004682154094) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018049) (lf 6272559592575707807752) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416376969) (lf 136348770959466) (lf 8191291214212866113584) (lf 12416376969)) (node (lf 105565935583390) (lf 900822188511789114) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401457315920) (lf 1130493676490096662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473717) (lf 972878683709308936) (lf 3473717) (lf 3473717))) (node (node (lf 1843357) (lf 1008892085552283676) (lf 1044949469739221062) (lf 1843357)) (node (lf 57729259986953) (lf 12885934144) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 1130507971215212582) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424613) (lf 8191210129628363997196) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 1138728) (lf 6272640667264605274138) (lf 73735)) (node (lf 11068262641749675245580) (lf 7822257251347178405932) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123159329751184) (lf 125351439925338) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007253) (lf 1130525565414785092) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 136348502523980) (lf 972878685722574886) (lf 5435957257)) (node (lf 12550824099) (lf 125351037075508) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 138001058430984) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 675614715594063880) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 85770363011100) (lf 1044942878038360132) (lf 50031738740763)) (node (lf 12953526449) (lf 102263037837370) (lf 12953526449) (lf 12953526449)) (node (lf 7181459491) (lf 1103509462121775126) (lf 7181459491) (lf 7181459491)) (node (lf 3473729) (lf 8560172030501967134728) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 128106595131529) (lf 8486529204579442917448) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 138001058709546) (lf 136355080093896) (lf 136355080093896)) (node (lf 3482023) (lf 7674593213570546450452) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900799099506311300) (lf 116553870114827) (lf 828753601907441700) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 1026915279751970860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995510293) (lf 1035951068054077536) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445854496202495295672) (lf 1130525565817438282) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1812127763) (lf 1138778) (lf 8781623047872106397734) (lf 1812127763)) (node (lf 34638576050203) (lf 136347495645236) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 1130534357481406472) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 7674584199774221926408) (lf 3293455) (lf 3293455))) (node (node (lf 10478164980977407000588) (lf 837755299711893532) (lf 1071975470918910040) (lf 10478164980977407000588)) (node (lf 55530505183301) (lf 8265042170506912530496) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304034852) (lf 1103473179177041956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490125) (lf 8560289124092278980616) (lf 3490125) (lf 3490125))) (node (node (lf 125355869642914) (lf 1026926274868150312) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 123151745499212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742821) (lf 134702523875376) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 1044916484390305812) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p33651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481e9038692a537069c94d4187811a1a2c0c3535b811a1a2c01a80371a2a34bc0c3c107030e05ca9acc2d906660c12949c0e525254d5e21e861ea6ab203c40692668e071c0c3fe86e2a68f359c2f78d74a5e74d1c97782070c8618ec979452b8a563322290c15f0a4235ea9a9c4430c3d4d4621e80d2a69f0db4008534d8866371a9a5c2251b014d26157861ea68f0abc3458345055e4d16067861ea67b108c30f4239847202d495f872a8e531fec39453398ff2199a996d33d265a3432979c5b725e51b1e031828f016a1bdc363873526714b5604782a70d16091c12692d4a6731a2c99c53438fda1c7a9a0c0dd01b2330299fc219043e333299ec25704a23612372c7ed0dc94cae031821f26554cee2f78dc8a6730cf41a382bea66f10d46e35335895214c46e9533381c202d2998c2e324c60c12997c09108114cb61278d08a65700dc03853299b92168c73353278ffa1bba94bd29705754c966b285a31ae54806318869324021f82991c65326431b7c93352ab8af618c495587baa63f03a498ec05301414c6e09c8cd4a6331c7498bc7fd0e554c5603192fca627372467692fd01ba4902988c6f70ff61bb2987c08b0092028297dc69b0d320124025818e8ed700d43698075041a1b8400786c70ed60ea2976c43925f51c8621884351ccd1b5e3b980b50dae1c02369c71b0e421b1c36986e10ee24bb2986c6fb01694c2e972828f0d164b9c6b38de919aa10d46338b6d02be1b3605a86f70df61b1c36686e10ede4bb69768074a61302d41d486fb260f1fb43b7530584d2091a981c06300ca371a980c087051e1a2c980842b192e319c5b6823105761cd436386f70e3602d497e815f1ac94c066e68e6b25fa10d439086d30ee20ea41b692c51cf14bfe94e8e38a5fb073c10652fb8116102297cc02b04954bde153824aa5eb17bc1b684e508094a6e046929aa5e72ab4557860f156d0af615e842b19e14bc6048843901a54bbe0d192da857b0a3c97280b50dfe0af439bc6d30e6d4bb600283a8a5d70a3c94c806100ca354a974c5ef1aa94b9e04280871acd4b9607080dd19e14a4e045818925254b8e0f88a54a52b4a5437052e185564b7e035820ea5bb1f6c38752db85564ac24fac68b046227e430789f4a5b31a2c1a9833ca5af0a9c1a252d58516018c3459299068e0cf2969c2ab06894b4604580a2a59f060c95b52cd8ba6080a965c7fb0e354b2634d86970d160a04142808f054e4b1e0eb824aa58b10fc29852c38ff61daa960c70b257f1ff437c52bd83464aee34592b985420d5c1a052b78d164ad60468170a5671b1c3708070a5631a2c1a252af83521d2a956c7fd0e054aae40787e0a5531b4c39052a7829a33fa952c8112547200c3e852a18e4202d436986fea5371a2c94d529fa41e3a8a103d29d1c7d07fe0ff8019040d4a76345835506794a6e0848174a5330ae494bc0b50e6a4a563fd86f6a52701440505291886639da947c68b018e03241a2528d8d16068c1a2528ba50a36ba944c0bb017a0d12943c06b05564a160ea820ea5071a5c3218635009a013c2c85281809e484293fc6b70dbf203436f87ff8ffe1a4a3a5c68b067f02340ba433d867e033419e46dd8dba1d2a36cc3050e9a1d3c36f86d90e721fbc3a382e30cce08741775263a4c61d320f0c1df03c2193a93ec65b099a175433b5259a4b21d3293dc7f124f3200c39d46db8fe61b6c3ae8348a4ef1b1c3c0844ea4eb0e94255527381a214ba934c6930a7a49a4400527183b600c2937c6df0eb149b60eb8053040149ae3ac8745901e1d12934c8030f61499e34186b88e7b1cf41a586db0eb949964069263901e1ce2930c2e524671a4c919873ca4bf0b4c10582ee8fcb1f94318478f8fea1e3a3cfc79f101e1c4292ec78b24b7203c3cf5259901e1fba3cac80f0f29495e3fa873c83c7078c1548244a4ab0a9412252538cca494629c84638fe61fd43d9445988b202fc231524f8cba162c3558492a49b0cb4177524b8cae12cc2338480a493005c016839aa48f07640eb923ea48b0c3c91f808f03ae0a9c1225243a4863dcc1db8f648cff1af433f5243a47a3ddc1dd8f62a4830aec38d87fb0e690c4e3458319062548fe3458312a47b0f341da8f68a47706bc0975239818a032c01852378caa15fc91ac6930f7e48ce3fa880483b707640ed864ea00f110c0694fcfa00e3f3c2518ffca4631afc33f522f8cc219f2228c42508a148b6289853ca45702e406381c6a453134c33f52278cb619fa912c547244710ec2305221859a487e06681c6a43b1a2c5ba521b8bc2176c330867b0d2a193a90cc06701da01fa90bc06707be01fa90ac0f106be0b32909c2a30c4114ae67684e519ed101e0488371080d149e29580cf0a4d484603380ef07b201fa907c1a5241b151c905c43b0a59101e21c8406a4131a4c1a4880110061d6a903c8010db21fc4334520589f21a1c1fc860109d2480e349879f2403203c3ff45f78d0e18041fc85f6a3ff194c333857b23fb1fc43dec8030f7947ee34384f907f213ba8fcc4f509d547de22a845701a547d63f791f3901e20328f8c10f02dd47be156820ea3db12e425a8c3a8cd7194c2e684c30cd547ae2388473006147a63298668a3cf1a2416c8325060547960ee82a5042d478e27a86870a2211ac27451e1897212ec5bf51df841608b2332c6530cc9) (ReplayFast.packedGroup 6 0x391a9dcd3a3051a37829d8d2e71ace073c6a75399886635ca9c8c4331c894e3e9c78299053636fa9c7cddb052e394a950d3991cbd4a366f08ded0d66139463447a1834206949d8819f03220334060805f0d1634ec6a08d5d010a4ee49c787a11a86092c0eb8d3f04364ea46b08299251a353c06e80d72722351a946c5a31aa5353e950820c8f434ec406780cd0f424ec46a081a51aba4e3c0cf8d3b019a353c6aa84e50bde31bc359928d1a99353e9dc819f1a76021406780c100be10346a9836506e2168c6a7803b07660ea43b687fd0d92004407d8d21028a352a9dcc0cd01821a2c0e481cf0496350a9d8d3b105da4eec06681a5273a4ee29dec5ef1bc14eee066928c8fc7200c3f18630a7734a3472653b7839e0bfc1268236a76b06946bd53b3895235ca9d8c1a51ba612a46e353af8d160c941968b5ea75b1a2c5d48333164d4eae02f821b007201c29d4c0cf019a187a9d3c5950c454e966fe93751b5d4e8e14982891c054e862f78e7e830f00d401b8d0b030e34929cfc29b1bf936169bf939b1b094e762548e44a73703340639284a5170334063928a842f033c06680c70182017c2068d53005e0d941b882171a9e16549ccc3b307514e5e2ca8210a72b0d1c1665393886e4a429c8c2671a054e3e2198d52a6c71a2c1509362a58f4dcc59752bf802202d495f86c88e631eb43984d8b8d16362c6ee808f258d4e2e9c58d7ca6eb075c9ba538d81a211829c5c2ff1bf91d9e3f68766a713075c1405387853a36ca3b9c7570ee5099e045868b04ce091a9c2c2a30c3d4c4698880b4a7071be405a52c185fe02d49608162a703377417f8e02a6ff023c59d537796c20d3a9bac68b011e0994124535d80be035c04b807326b31b94378533985fe08da998c4f508d614442754b0b80d62c2a98ec2a1068149be066926ea55f021c11b46678ca6199a94ac2b7069d348e1af8d2296771a2c59d474f90061d3a397c7db0e5d49be05d82cca43b03c416646f58f121d5c37a46f38e621eb43794d9181ce09c41624d23853e0b32680c08b01ce09c498e4b73a57a35a25b0c7f30eb92cee0ee82a504952ae629985268da31cc400887ad0da11d466ae86b31ac11cee14f820e8e4b199c35cc6930fe2200c40046698e7e1f7c39241718cd21ae40b8873b26e64ddc34d86970ea2348c94d819f0e964b3c690802b1a020bb46968d2506be083c1528d291676349a3a8c1710d720ccc4a1937326ee1a2c3a88ab896770a041289374957305c435c83330cd24dcc9bb8d6d0d3218d432281bd139e054458d8495022e31324a0c0b5252a01ca334c68b0cd202349ae46698d724dcc9bb83230d361a54334814506c519a635c937326ee050c66481311a76044c0b8873b1ada0bd4334473b86662502334cca902e21ae452182d906660bb458d8ca11aca0b9458587431ac61d8c114933882e305c435c937326ee19a46bd81c50a4d19a63458b5b0a3a48720b8c6690d16227490e86b925361cec0b880cd019e06ac6ae86b30f43187c6b0473b8d724dcc0de93768cd31a2c90e889d16b61ae49b993770d021cec59d82f515722dcc32c8b61169e11a427b84b50cd21fc440187a10a3a13aa5b0d21d0d162d6c34c86350d02191424a84af099619a45b0846b0a3a1fc436c91f896771a2c3a88d6c8e771a2c35c889d26e64ddc39d8b7305ea4d746b6473b8d721a2c175889d0e7612d45a78123023e05cc0a28d6c8e77194c33487f110061cec089868b05ca2ae2585c29f25092bee231853a901b08946b146b994861ae457d8d6f0d1622746c88b0b02e21a6431a8645101a392c24a8b4f096206fc5b0480d8d1638845ad921d101a2d8428985271c9920363458ab90cb2135c26a82f716e62cec2e6880c96171a2c5ad8b0b243936463458b5b243a041c3a58b0b835614747264afb8d16290c19e8afb03520d1415582a1253a2c2c6de8e0104323642406c68b16b6487417a880d16e52bee1aa8d6c901b199c3f7880f101a147493346b9a4de1a0434582d90d72079c57d833d196a4cc45634afb8d722bec7108b0b9ada068c95e92af259e00ac00b92c903f92bee1aa8d6f011a1a2c3a8c19f037a05c23a6c8110db3200c3d046b9a7020b6452186810db22bec32c83050e9a1d443a9880f0fea1d8c39c874910320b8c17781f104162c2c9bf86b896171a0435c86350c861a5c9ac8b0b0a3a31929acc51d18bd2c2e2e8858c95f74e043408afb0d724d644084afb8a3a2bea36cca430d02194c36c8b0b0cce1fc49acc8030e9e4d62585c6350c861a5c2dc85c90b1a2c2a36cc65305b21b629c0c2d914861a049c08ca10ca61b6458d538185b22c6c32c926f1776290c340868b060a1d34407873905ea38846b681a9068a0aac1508b1b1b7a380410c82e2a4df1a2c1a3833d193e1a0416c83050ea21fd43a4874d101e1ce465a8a4324de493410c82e3162d4dfe650851d18d94df633382ef04420d223f9c7f50fe54dee37f80b4a6f335bc94d8d4c8f1b200c3c65373868e4dcc196921ca6ef1a2c9b98b2ea6eb1a2c531833315654dce1928333177549be9ac834924de1d329b8c23d0e5a1fb438f936fa5fa4db62ca8618a6d7145c35c536985aa0b8a9b3d32f1c8d4d9672384311ca54d86046868b26c14d8e0d48344a6c30924123802b019a1d2a9afc1c904914d760cf810702e9)) (q (ReplayFast.packedGroup 6 0x17c6f68e0b1b92037410f851ea8170374219859b1019147e0e7868b0c3216546a7851f16ed06460c880b4a8130ecc3665407843e353aa02d36d1a9d4d3e30f934f09ca02b4345844127ff0d1472353f9a57a382a9a7d357269d4f76345808f049600849fc534fa7f64d3c14993ff09ca065c0b0808500be4f5473c80ff01be10a405a86f70df21bec3fd87fd0fda1e04385872b0ede058c30f8e790852037c06280cb017e399c1dc939727ba08da9ffd35727fd4fe634d86970d16023c123824b01a6075c9fc53ff82c24d3c14993fb27fe187aa01c42901be50061dc851108a54ffe04284e51cf2037c0cb805f085202d437d87ed0ede1be43fe872b0e161bdc3fd87810dc201a406280bf1cce0ee49cb823727ba058c9fac00100e54e5e02f81c9001e073c1d493971b914f760bb824d014e39e4214868b1a3202545a5851308994d3e2728197010a4d3c9fb93f51bd14d3e73c842927b2399a0b0c15f02c24f749ff82af269e39329ffc0ad0d164d3c1a28e4ca7e7008c06953dda7ba4fcc27280ad0d16391c9fec2af06894d3e042868b05fe37d40478b3b05524fdc1258dd31cfe07240eb82971b5200e49a793571d154d3e02f80df084a02d437c87fd0d924d3c73853fb8882187a9f9c4e505fe4fcc6f493f71ccd4fe60748284a7ef1a2c04782a9049600bc220840ca7e70bfc272815f27e64fd621984e5010a4f749ecc05f0d1637b473c808f16760aa406f93d8a7e710f49f7932f1bd94fc6143861ea7df10f49f6c2a90c3d4f76048844108114f6612583b91b92075c14b8d9d0f4302d410d803903231bec3728074815b0334067819f0322035c06f80ad1a0a35dc976861f27b102b605680cf265e399c05680cd019e1e8430f8e7726fe37a40d18e4505fe1a2c2f781b7258d4eee2a68460815b06940d181a10322037c06b87a126fe1a2c9d480ad27a64a8417f8b5b16be4f142f786b3042e4eec6ae53c59d4612a46b052a1a7d23932056d3a9034a06840d1819101be035c06e87a126fe1b4495092f505fe4eec10b84e5015a385a9ddc4a91a0334749768e8a842f3a0c73f86b327b902b63d0937f0322035c06f81a50da2068c97a82ff03424a8407f93a9015a067c97380cd06da13947518d1d0bde085c6d48d01036a364297ace4d1c92345427293baa5434f5468192ed1aad1b466fa8d0d1bde13949768dec842f017c01c81cd0da208f20c8c19f042e35cc10b819f0f424dfc973819100be4a840d081a3034a4f1497a80b50df21ff43858d531bd2391407f82ff02d14fae00280728e031c0405a52a1842e1e8406780cd018e03040d292a0a5d713ec17f86810bde139427383fd047608f42008cbd25d54f566ae84e51aa94a8673884e52542399a9e2d3c5052639129e2d37f1bd14f063f686caa7674e7c9e052f5819e033430f93931ce1085e0cf87a126fe4b9c0c8805f27524f1410b8d7d1ace4f5414a80b4842f4bd410b81a327664fa62548d4ca783378414a8e52a5eb085c9e293a9033e1e849bf92e70322017c09581ad278237847298295016a1be43fe877727d24bd472353e9833e1e849bf92e7278a064402f82172752394c6f08295016a033c06680c701824f9e20693cf06e239023a8d2e70d164f9c5af816901fe1d429f3c2ff27a54f569e293a90f42067c06780cd018e03049ec840d279e0dc46b853cb877201ca10bc7a126fe4f549d493cb27b2067c3d0937f25ce4f140c8805f273e02d437c87fd0e560bfc9f38237049a085a9f3c7a1019a031c0e4820e842f085c9f2c0bb019a0b229f1c05f016a1bec3f6876f07660d9c1d493e18b2a08529efc01904214f763458b5f09ca4f6e2548d54a7b31e849bf819f27af05c49a38d7c880b17bc20253d5834206949e9cd4327a312a46fa539f85264e7a9e5c0cf0182103401793caa79f1bec3f6876f06ca00bc02f83b3272e0ea29e5c7a1019a031c10753c99ae200ec1d98072a78b4ea421a8433034a3a8a9d9c1a5034639329cdcab908a54a2e3728784842f085c9458e08a5d7074c0e8860924010ff614982ff001a003c0b483fd04794a2e10b928aa5431034017820ea51706840d28d859a8e12a470b4217819e033430f8216901b08ac1df86cd80be1b3210bc7a125de4f0c10b87a126fe4bbc9dc928b278a06943d092ef26fe4ee410b928b033e4b9c0c8805f016a1bdc3fd8735101a1acc6fa939b254236a2406c19f0f424dfc97392ef2772064402f80b50dfa1f6c3aa821706721bdc3fd86e103424a2c4068d85252300e41128070901b067c3d0937f25ce064417f817104624e6c40692eaa517067c3d0937f25ce064402f8dfd034a3a8c94880b50dee1fec39a928b2543089412782b8842f085c0d081a51ac23a8c2548e76842f017c0cf87a125de4dfc9dc93c325ce06449b993c90bca17bc2f693c5016a1bec3f6876f2542085c9da81a1276634ea950d3c50d66183c0d280cf0182017c73f840d1ce20d941b892a0a78b10dc9e2421785fe1a2c5af819f0f424dfc973819100be1a0405a86f90df61ff43f6870b0ede4f2c0d0821701fe058c27d846b2799085e3d082171aa94f361759200a797033c060840919714f260d081a51a864f1e6fa84a91bd14f1621a81a51ce14f0e0d28e4d03424e746a647218e4239dc2168e82a78339340d78d4ca77f1bdc05a53bba5da) (q (ReplayFast.packedGroup 6 0x37a421293ef1cd52dae21684271bda4fbc73c46c7851a0a5c6db451f80be1a2c6e38de91c12023c154824b043e072410644e3815a0ba21fdcded27de4f62174c4430a6105860b083fb05d2147c10092ff1c9908062718085032a0bfc10044e381ae037c68042019d460a545b58e71086a017c05a86f70df61fec3f686e10ede1b1c2718e17040232f63458b770c1e2dc2100c05f016a1bec3f6876f0df21ff439586cd07522034112800f06ce3a846d482371cbe07542c3805b049a0802271cb6b1d4639c421a829500be02d437b87fb0dc21bec3f6876f0d8e01ac056829f279a3a2c27186d1a7c25052271c09109c51b1e7518e71086a017c6e985a327d60ea228fc16107f63a8c1748e71086a02440428df51676374c14c85a30da2147c72681950d8d1b461fd8df505d20374368829d1c2d1b1e0488b3b1ba62dac73886c70d9a087c70b4b6b9ce20ecc1dc8e5f080e3a2a363ce71012202b414e87a1279a0ee474542e982c20fec7518e7f05d2037406b8e171a3a4af472682671bea17bc17f868b16e1167e2db85218b462daa133c29d04cd0ba60b083fb1d4639fc21882e91c9a147c6fa85ef0a424bbc6e9452182c20fec751808502ae1a2c2cf8e17043e2914363852113ed167e056868b054250441a0451f815a1a2c96b42e982c20fec7518431010a017c0ca829b016a1be43fe870b0e561ddc174937f1bea17bc17f92eb047a002c0b142e982c20fec7518431010a065402f829b016a1be43fe872b1ba60ba46fa85ef05fe073c11e42e987f6374c0b08ea3086202140ca805f053602d427084e70a3e385c10f808f053632f4340868b252e093412481c903ae353c6d4859f05d20964900451f811e1be43fe86c90dee1fec37683fb010a017c345829d04ce091c1258d1d049a072401a84dfa7f2025c1fb815b82b600421fdc4df0a3e37941fd80d701be4bbc97a43fb89be05841fd851f1bca394c14a80912726065c042805f016a1bdc3fd878125de3914a0094031c9139060488e40a72b392496c8e309bcb0bfc6f24e4189c650526f2c68b0a3a2dda28fc3fb272a0fec28f8e4101ba035c06f92f5257a3792720c4df02c2147c1fd80912726065c0428e41279e4ffc9f99403887210229ffd393010a065c729829500be02d437b87fb0f02500a94ed29d1b794f3e7298e451b8e4acc7044e4182c24e4c26f851f1ca614740428197052a017c05a8e41279d4dc6722834106a6389a720d3711c814f3e056868b1b7e4f3c1a053718dfe1eb43ee829526e14f3604893cca7e702b434583451c91390695e8e448a3f058426f868b05fe147c6ed863b0c8616dc28e8e40a79b10e407a93f3081939063458b6f041627e2271c3650815137e056868b09c6137c9bf92d31bc1137e0b084e31ca60fec0489393032e02149e684df01a20a1c153829d081a39146df8e0306e2168c06e821f2812390226fd3cd09be0fea9e7c3531b79137e048868b09bd394e1038e52a79b138c6f0940f07f64e56048939489c70fec04884e3272b03442044de59a224bb47074b7580be376c73b8e1b1cca087c01d83b300e9138e1fd809102c24e4c0cb808500be1b445ba806b26fe37a49cf80b509c6101c21c8de5279e1032271c4e309ca1f9e9bf8dfd0d661a2c3f38b7686734dfc9cf939506711f9e9bf8def07724e4c042819700be4e7c05a86ff0f5a1f7437b87fb0f0237f43598cb10d020bf430b859d0c621f9c3ef87d5193e113c30085f88da30244056868b01aa037406b80df0da2092c01080d30872383c1338d1a96eb05841fd80910d162dd426f93cca7f300d404d53cd8d6605849c98085032e0c8c9c7805f016a1bfc3d687dd1bd236cc9b8c5a30c2d2dd6048868b1bfa137e125802f08150fee27281612726065c0428e8307f6137c72382ab05424fe49b844df89ca4ffc6f681611d0632e426f84e30d021a2c17f86b316ea17942f68e2b279a04ec9ea53ff82c24e4c042819707f60a1c02f84e5053a382c06e80c316763a0c1538e470d664ca405a86ff0f5a1f7430b53f981ba4fe21fdc16109ca0fec6f680ad0d164ffc10bce6705fe085ca0cc13b1c55346605f82cc87f705842728e832726065c04283fb01ba035c70582671a314dc66e48e0b2567087c363451f8d662dda1fdc05f0d16023c59d824b1b92075c14c8d9d016a086c01c92b30ded0586042805f02c2147c1fd809108824fdc2068e711bea0dc472f803b07664dc474592ed1a3a035c9fd828705460ab470b8dd304a2073c10f823700ea5036372872ca6e3021402f80df084e187c14382a3055a0abc70b8dd31c9a087c0ca819087f7147c0b0808500be39fca06843d28320a1c15182ad055e0aa470b8dd31c9a37d406e81cf043e0654a0d83fb26e1506e21e805f280950669ab940ca82f0374216880ca81b147c73f808500be3a2c06f8425281a034414382a3055a0abc1548e171ba639346fa821f039e0654a02540da81a187aa09c42500be0db4a09541580be504e1dc83a8a81b147c73f8e8b281a503c726541186a638e2a07c0ad2561503628f8e7107720db4062842501be021402f81950f4237d414980b50df61fb43b783a9269f165430d47a180be1a2c59d824b1ba6075c14b87a11b51147e9a780d1018613940cb8161010a102428f4d1181ba035c688451f85520ab4151828701a2) (ReplayFast.packedGroup 6 0x21402f8161016a0a5c6e984a9093e350409e8dd082c3110406884270df21bec3fe87ed0e161dbc0ad934f2829056e0ca80a9010a00341b6816905fe0fea054c1610152056c06e80df26164af4a0d5371a692394a2cfc6430c76371c2cf8e0882b70584056815b0a614c2e9078e48a603039ca0f52d9a41e4e52947c09108190d0694780d282b702a40b086430c76110c729815b1c8a0d0470492ef1b8e167e2db821f082728fc521860f14910d0605680d10d1602a49b8815b815205842218e530876190c31d815b1c920d0470792ef1b9a16dc2d1821f147d0d0605680d10d1602a40b0843b02b639241a083531c61056e05481610886394c21f84230a1e021402f86810d160ee40ad82950b3e4bbc7238cb509c217bc5b88c9f02be02d437b87fb0f02113c20993208b3f0584221843b0b3e02a4729815b052a0ee421f8423010a055c02f86430c761a2c2db92d90bde32f405a815f16e14b66056805f1c163724994821f2601167e0548161087e167c72392d91c55167e98580a902c2110c729815b0d16167a985c423010a02a40b084431ca6056c14a805f02be02d465ec6f70ff61e049cd415b8152056c9bf92ef1bc1056e0b084430876056c1dc80a91ca610fc21180d1018a055c321863b0d1616dc5a38247049a4bfc0af8cbd16db1a2c5b652ffa522021402f92ff1c16372410f9296a5230a3c14c8db6968f017c0368ddd1b66087c2d1930a82b702a40ad937f272d056e05481610886394c21f86430c7616dc0ad8b47168a4a441339397a57a3782948c0a9257a34525a2c41516892d1e3459290968b1a2c5a38b4b0c1e2d120adc0a902c2108c0688085015a1a2c0af815d272e10240ad82671bc20d041a98dde82b702a40b084431ca610fc2118d0d02b6342a9cbc0a902c2110c729843f084637b46e4815b8532056a204c035082a026437787fd0f064baa054c1610152037c204920f1cd5138e21d8e6a8813058405480d701be507404580dd2836504417f80d5015a4e5ca0f840909c5507e035829f01a54e5e0b0843f272d50769078d1a89c74e149078e791d2617bc271541ba41e383aa08d20f2813346c1338deea7e737f41338d1ea72f02a406f80d701ba0584345843b27c239e47078d1b04ce37bc73dc2ff0b3f17bc5b844e38c8618ec345859f1b9902a60b080ad258a02a20e9c3c5089902a60b080ad0152108c29840a989c60a4c0ca808500be02d437c87fd0e161cac3bb81d31cf602a47334e7b83a6058465cc0ad194e14c2657c29f0c3d32ae02f85951a9e087c7044ca7888639da0e9c161015a074c29847d1877a0ee473d85431cf1074e2718293010a065402f80b50df21ff4385872b0eee1f440548cb9195e01ac37d87ed0ede1bdc3fd878105fe058428780d1087639e41dc9397047a32f41d4844f06de48120e8c0bf01a20b22054c2ff0526065404286810d16139c27083fd0bde100411e889d0476182400581cd03a60744126816302ee02549008ca71956014c0544caf8fa218342718293010a065402f80b50df21ff43bb872b0e160bfc321863b0d1616dc6579291a6522db2657c2ff05260654042868109ce13841fe85ef080208f411d8609039e074c0e88caf24011f460b087d125223a0c9f5c44327bf0ab430f529182c202b494893de8fa34fac2718293010a065402f80b50df61fb438f86f90ffa1cac17f81610a1e1a0434593f31b92382c0e7821f047a08dc97e86030ab617cc3e8880310221ad44fc53eb82c2502414f93df26a63a0a9efc06b09c60a4c042819500be02d437d87ed0ede1be43fe872b0dee1fec3c082ff02c202b434593eb28264bac2ca83f9082a4f7c44e823b0a62093405f8443014a347aa04c16127e63a0c9ffc44327094fce2718293010a065402f80b50df21ff439586f70ff61e0417f816127d602b497583f9047a14c40e784431bb54fae056853127c310ec2218e92a5d70ee455c844c89c7058497584e2a60b024421f8408a5d702b496244e382c2138c39092eb053606540b0808500be02d437b87fb0f024c149bf8de9279f4dfc9e793d9815a14c29e7c43b1bde4e6e1dc939aa60b4bac14d819502c248340ad930502c206540428dc70536017c05a80ad2522023c3458247049a1bdc3fd87350536382410f82baa60b0a6c042819500be02d437d87ed0e3e1bdc3fd86e125fe37249948e0b043e08340018070a5ff021402f80b5015a137c6db8d09252303442984d09811e1bdc3fd86e100be1a2c12581d72522360226fc08f00be02d437d87ed0ede02b434585a3282614c4068843b0496383c0e4940682b7023c042805f016a1a2c14e937504ce091c125824d0392056c73386f90ffa1b2437b87fb0dda021402f8d991a2e00e426f415b810a017c05a86f90ffa1b2437b87fb0dda342401c92f51b92342c1b6815aa5eb017c2d1821b1a9d342637c87fd0d921bdc3fd86ed010a017c6ce8d0906da00d40adc15b012d483614d8085032a017c05a86fb0fda1dbc6f68db31bd202b42d19413241a37ba975c16109c61c846fe808f1676376c191938f032a021402f80b50dee1fec3708de51c36087c73b8daf815a36bc1de83b91d3a3a4c750c43b1cbf150c2964daf811e02b402f868b00ea00d401c85311a3e36bc06893049bcb1bdc3fd86e11bfa023c59d8ddb27564e92680cb6b1cce)))) (q (q (ReplayFast.packedGroup 6 0x392465d8def06da0a4c17f80b516b61be42f485f10ffa1c2c3bb81690f42059a368c0ad0da232bc95e8dd78a623742657ccaf02c202b414f92b0995f1b446578dd7241924164828e46a41b02b474ec5311ce1375e6578dd71d3a3912657c6d102c24dfc054808500be483465793b3016a1be43fe877725764bae6f08e53080a4d9a95dc6f90ffa1ddc0b0937f015a14c4100c0a9010a3a8c6fa8201080a39fa906c6d102c20a7c9bf806b0152021402f8dd7276602d437c87fd0eee3a746f08e53080a391c04893e69d3b1b440b0829f26fe01ac0548157015a1a2c07880d311322424359938a9baf1b44657ccaf02c11b460b0829f015a1a2c1a286d0880b0db42024d238d162d7c28b8b548da31b44722816126fe1b443f3c0a90d1637a417f8b5c8da3058405686d1032a064c6eb8d4c8da305849bf8d23276602a4042805f016a1f9c37c87fd0eee1b447268e53087e391c1b693968da305849bf8d232766021402f80b50df61fb43b786f90ffa1c2c3f3829f00d602a474382ff02d200343684e87a6fe37d437b87fb0f024f3a3f3cd2302c202b43f38dd727d11f9e042805f016a1be43fe870b0dee1fec37084470a1e11141dc80a9283a0fd42238161094a1f9a6ebc06b0e7600ac0974d2382c24dfc054808500be1a043458443088237446918e45196e37a473382ff05262d6c05a85e90be21be43fe870b0e561ddc0b3816907fa1e863d083fe9ba306540cb8e4c9a47021402f8dd1016a348c6eb82931c41375e0b0937f1a46377a6e8c4411ba1348e05f8d2302c137460b0829f074f4d3c0adc6fb0fda1dbc37c87fd0e16504ca0a815b1c8d05860b0817b815a4aea0b0c17b015205849c283a71c8936762839200920b023c9de88fa874f394c6df86430c760e9a0b0c16102f639246df80a90c8618ec21e8e450b6e329c729417b815202b40bd84230a6224126ccc423265e1c82482c90527263a8c21a93b6920b108c9c2417b82f605849ec80a90c8618ec21d844327c2138c6e683a78b6e329a0bdc161015202b434583a7270a05ec6e98dcd1bb61acc07a8b5f120a242406982ff270d05ee0ca808500be0e9c9c2938f016a4e3c05486430c7616dc9db817b194f168c633417b8df21ff4395870b032a02a404286810d1632fc6f282ff039e2d6c0b38169046e2d6407d81030202093430185a1240234e40bd92931a3d0e9e0b083a7271e366405486430c7616dc6538dd31b9a376c69fc6b318d2127c1d285971ba22f5c1f08dd6994f02a43458ca71a2f168c5ac833318d1329e0ca808500be02d437c87fd0eee1cac38580a90d021a2c65f8e931bca10e410b82ff07fa2d6c0b3816907fe17a42f887a18a0e040c0809200874f03440ca8161010a017c220843d1cf23a2c6e68e6b06da0a5c05a86fb0fda1dbc9a784a90752355c1de813d1d0d05860b083a708464f621d3c3a71b7e0584056853101520214221843f1c8a394c72385a306da504c9cb876d0ffa1dda1d3c3a70846109c21593851ced0e9e0b080ad074e14c2366c08f053a034a1d3c19502c202a4042805f088610fc9c780b50dee1be43fd87fd0f021ddc1d38dc71b92376c1b68e9d25d50e9e042819500be02d437c87fd0eee1cac37b87fb0dda10fc06880c501521a2c1d383b9194e399c3d0840307fe17bc0028d16874f02140ca805f016a1be43fe87770e561c2c37b87fb0dc2110c21f80a90d9a399c3d083a707fd1b36042819500be02d437c87fd0e161bdc3fd86e101525074042819500be02d437d87ed0ede379490685a326ea1b34a09821b1b3905860b08d3f1c8950862148e709a7f34fc0b080a9270a4edaa0ec2ff27eb4fd40b453b79ce2395c73b539b80be02d437b87fb0dc201d40018d4e9a7f058469f8e44882310449005397880a0ffc6f0841504ce34529cac05b073934fe0b080a900be34fc6cc4e578d6631ca6ccc0a90d1639c46e38e770d662d7c17f8de926ea366410d8a2e9a7f065421180d1018a021434584411cce371c14b80b50dee1be43fd87fd0dda1c2c39587770f420ffc00283fd1a2f37a413382471a2e093404d47a1852e02fc0628085081e105472b8d1704ce01546f493b701490e9e0ca808500be00141fe80751bd2086c9ba8d9882c302a4042805f0c8618ec21383b902c24e149c785b7074e39346df8e53032e34fa1d3c161270a4e3c21380a9010a055c056805f032a02d437c87fd0e1603c41d38091081a008c01680d3053a04bc3a843a78df61fb43b786f90ffa1ddc31d86430b6e109c0548085074e50543d093290b460ffc74ec405082a3a0e6d982671a151e8637d87ed0ede109c054863b0c8616dc1d394150df21ff43bb83b9010a1a2c7518e831bb6379424f83ff0b360bfc74e840f1d4e2cdc1ed8e64874f0db41d38e7f1d061acc63441618772109c054808500be190c31d81611c9a36fc0cb87a11ca64e3c2db8d3f8b4602d463486f70ff61e0428b84528f43034421380a9010a017c2208e4706da1e849a794128f431db43b787fd0fda1ddc37d83ff016a105414883fb9a2a099c6f041618772109c042805f032a05849c780b50dee1bec3fd87ed0dc21dbc1fd813100e6001401b94151a72168c69243fb810a065402f80b50df21ff438580d1018a02a40ab868b0ea24f143d09375049612a469f81c925ea35020b0c195084e) (ReplayFast.packedGroup 6 0x4c7c6c044118df61fb438f843d00be087c9b743fd826e01e4054868b1b9a0ff4724436f826e104421e93ef27e237840ca836f0756187c05e845c882304dc03c868b1b9a37bc7248297011e0aa4123819506030934208413780f200340548e0f026e0c042cfce0925de36dc70d869b0c8618ec34b868b0b4616dc6328b591452086c2cf822f0bde08c47058a9525da0a022cfcddd054e362a180c137064601e40068e0f0c1a10f49b84137801a38240068e03032a021402f81371c360a6c05a86f90ffa1ddc03c8e0f015202b42cf937f1bba0c046d783bd04023a84709459f9c1e241421d93d8826f003403c8e0f087a4f7c0068e03032a021402f86c7016a1be43fe870b1c120034701819500f2383c054808527de37749c0830102d20ef407d80ff026d01e603c8427085632e4a1043fd843e32c2080c21f253901e603c800d02020ff4977859f040d17a672b8e9c8a3f4a5c6a7824d26bd0ff603c83fd1c8a4dfc03c87e687fb040403c80a907f91046042805f0152087c9d7929887fb190c31d81611ced040e05a86ff0f5a1f743598616820302b434593fd00f20034054808500be1a043458cb50a3e4dfc9ef93b9088611046e88cb71cce39146f480b505fe1be45ad87fd0bd217c4385872b0eee0ff40b483ff02060404208451f80f232d40568d291bae01e465a8d29001a021428f8dbf27da0a2c6558de08a3f01e465a828d197e01e465a8d290c321654042805f016a1bec3f6871f001a147a694c00d010a017c06884431ba2371c7228297043e02d437d87ed0e3e4d3c6e3805f25fa147a65ac00d1c1132ae0e7815b9956186203cc0a90c8618ec0ad807925de081c0b0c5b7197901e60b080ad1bae056c03c937f276602a40b0808500be02d437c87fd0eee4bac0ad807926fe4ecc042805f016a1bdc3fd8781015205841dc80ad196a32fe17f8d28996b37f463984530d6614cc2968df480f300340ad81610152021402f86430c764e3c2db80791b3a02d203cc63b0c8616dc1dc80ad0dee1fec3708531120a32f402f80791bb5241631d86430b6e380c6db8e1b1c2e0e9e35985a318d1056e0b0934902c24f7c0568dd707720034042805f02b64e8c05a86f70ff61b841808d2905fe36fc03cc21f00f10c06042805f001a4e8c05a86f90ffa1c2c37b87fb0dc208bc054938127e9056e006830102b61b1c1458dbe82b70c040b083b9010a017c05a836f27ee0aa49d3815a86df02146d9821f26da4e6a180c00d1c0637749fb82a9197d0586054816126fe0e9c9778301032a37447298de1087e391c2f78c6a860302a40b0937f074e4bbc9d983b9010a017c34080b50dee1bec3fd87ed0f021dbc4828d2905fe0c047298cb518e631ac229844f0bda179430784ff282a0dbc9004d2981522d1e3458b5c920b37846fe8c7318d61acc3078df5282610fc6f643a781a202b434584431a520344056868b068a1104068800d010a017c482844102c24dfc068800d010a017c6f08ddd051a0e9a0b0c0a90c8618ec0b085b7168e36760ca8e53197b31cc635860f18cd2d1e06880ad0d160d1400681611b3a2d1c117808500be02d41dc80a91cca3a1c6f28cbd1ba53a1e31d86430b6e1a2c6db93811c36168c5ac4e65845e00346ce80a91b5e37946df8caf1bb53796042805f016a1be43fe870b0dee1fec37080a902ae087c9cd80750b460004729938b02d136be7018caf1c3536769c79291040d2d1e00680d1018a1a2c0ab8447077205845a3824704960934017808500be02d437b87fb0dc23674205844525fe376c10f8dae968f18ec32185b7168e37f26cecdb71b16386c0e592f482c30344056868b08860584694c3451ba1058606880ad0d160d140b041379a8e384c09b8d2899630bfc4f941618882034406283b9001a021402f868b1962058412581d7197e36fc7018d930516087c01c8190997f0034042805f0d8e0e9a658c44101a20034042805f120b4e8c1d3c3a701690586068800d010a37746f08db3051a087c9a7939a801b058414f800d0846187c6cc46d1a65e39e2006c6d1001a065495e92d91ba100360b0829f015a1a2c1a2800d0da2058414f937f00d602a405684e30c3e24149068cb1197524167248e5301ea4f3448280d299631a2c6584cbb9bfa37846f786b301ea242406944e389c637a410b8e451ce232be34582ff0d662d7a10bce77087a39aa006c161053e02b434583450da2058414f937f01520214056805f001a187c9d980b50df21ff43bb82172576021402f816126fe0a7c368800d0c3e4ecc05a806b015202b43458caf19630bfc5af88990d66034c07a8e92801b1b440b0937f010a017c00687a1276602d46588e4908763932658c6f90ffa1ddc36887a102c24dfc05480851d0e080421d843f27c2101473c47a1888610f4745400d8da2058414f937f01520214056805f0f424ecc05a86f90ffa1ddc00682179bc2392472993cd080a391a006c08500be02d437c87fd0eee1cac385850f0da2058414f806b01521a043458caf05fe2d6c5af93e302d2059c3598e65001a002c0818101197e3a4c2038237042e180c2f88d9d07fd32be37e87db0f561be43fe87770da2058414f937f0152021405686810d1637946f78cb10d664f345af8c6f0a4a12946f682fd0bd6178c1b683ff09fe48023d0c0850d021a2c220843d1cf2)) (q (ReplayFast.packedGroup 6 0x4d1c2f685e5087e02a46bd80b50d661bdc37e87fb0fb61e043aa87ab28020ce429282fb0a6a129490044e3800235f414d83b901be108c0b88d650b46138c9a3843f0809138e000805f26ea099c6b18d0504361daa202c0011afa35942d1863b0c8616dc14d80df088e108c02f80a9088a35ec3598933016a1bec3f6876f1c81080600080ad0d160a8c2f482a30c3e0d0400084e3080a0802271c001019603146b9929b1aa6138c1768dc6880b00042218441080a1b449bf8001088602a421180cb018a0d042cf82a3015a1a2c36b929b02ea00ac1088595001a0a4c9e946d78da24dfc00084430152108c1a0859f0546359c149806e8da300042218441080a000422180a90846031415180ad0d161b440ba802b04961b5c14982971b651b5e1a0859f054601ba368c001088602a421183410b3e0a8c6b2829700dd17a66b7808d02ea007c2f4800126f2110c9ce8e4c8be302340ba801f0bd303c4069459f800202b406b80df1a364b3c6bb44e3800202b43458d73082305d4015873a880b35d473f929b27b50ff696186e0868310f49c24137800202b43458d6f1bc2023409b42019aee1e840b3d29b0952355a0b0c001015a1a2c6ba8ded026f4be40ba40a9833206746ae929b1af501be9a7800d80be022436b9412800302b4054800101aa037406f800d00de3444707808b0b3e0abc21e834080df4af4006c00101be0374054800d02c201bca0d8daf1c2d01be000806f01be391498592a11c9a04f424f8e4a80df02b4054800101ba035c06f800d026e059c14f93cd02c2035434582ff16b62264a0f843b00de32bc9d0406f815a02a400080dd01ae037c006813701aa059c3458899283e10ec75189f3000202a4345806f166e1154691416782c202a400080dd01ae037c006813702ce345472992ed1c8e17bc6df8e530c8618ec2db8e450b4631920b3c68b0152058417f800d0c8618ec2db8b5913e60034054868b16b62d7c307820b1bb50586054800101ba037c00681611a22506c6ee808b167624147044161815a02a400080d701be0034a08816100d64dfc14f8df51976138c9e98df5027a127c6f841618002035c00693f301520034321863b02c104de3458e0f1c923a4ca0482ff195e2d6c74585ef1cf210fc368400d80020374006843d270a3824006843d270a000406e80df2836380409d8d84801b000406f80d701ba035405480ad0d16383c7248d1b28120a8c17f808b112e034c22187a113e6000405486990d2a1a2c0378b371a4613542a8400182ce00340008423269100360008d9900020034156933c801b000421180ad001a4e4403cc5311c99003603c920f04021a2c054813705fe00346e9821f13e50806000800d269a087c09b82ff0d1602a44f9407980f239ac0008079085a10cc73c93051d15003600682011c110dbe9d793ac84030004006842d0866382c9828e16826f04dc0b3cd99000104de00081011bd210cc5b593051be9040621193ec800302a409b800102ce081c97781010c8618ec5178a2b0c1e16dc514416981a20d120b3c00100170abca0740018152059c00081691c8900060b3800b00f20ff4042805f026e0034000937f277202d437c87fd0eee02a41008e491ca6101472380912805080665f816682d30bfc5a34167801601e4000937f015202b46fe8de11bbe059c27185e882cf00049bf80791bde378400583fd010a017c09b800d277202d437c87fd0e1602a40ab920f02761d42005c07907fa021402f8137001a00049bf93b9016a1be43fe872b0e160ab4100800b1c9210f431185950b5639144068e5080170ab403c80a9010a1a2c17f889902d2059c00580fb02ee08dc1268251049e4d5c69a8d1b1b424f7c02b80bf01410806156937f1bde10f431185950b5637a44068df8800301e41fe8137010a017c1b7938f016a1bdc37c87fb0ffa1b843858201082239140548079045e138c34582ff16b64cbc000851fa676376a000c07907fa021405482ff02d2000402f821f00e110461008e450402371c100807907fa021402f836f271e02d437b87fb0e6a04dc054821f08220c0473b8a2f0d16183c5ad8327057d10461008de88603023c05a86f70ff61cd43458d4f03924ebc124824d0571080603c83fd010a017c1b7938f016a1bec3f6871f0df21ff4395870b0dee1fec370813701521044100830105fe36fc729821f0b464bf2180c63b0c8616dc00680a9010a1a2c5ad8b5f113205a40b38b59001603ec0bb860f046e34e45ba824d04a2016468f80e9014108061b7938f00f20ff409b808500be1a2c1008dbf1bc2394c10f808f0b46147a100c0a900f20dbc208863b0c8616dc1fe808500be4e3c05a81370402376c6d9830127b234fc6e9430181a23422100c0a9001a01e41b784110c76190c2db83fd271e02b4100830127ba02f431d86430b6e02a465e80a9001a01e4208808500be02d437b87fb0dc204dc9ec8b751d46502c75383d708b90c063458d171bf90806054807906de104431d86430b6e0ff4042805f271e02d437c87fd0eee04dc34580c501a210ec21c82010602091a100cdfd0402168c94644118c76190c2db8dcd194e3a4a1b7c07906de0ff60ca930b1ba10dbe1b783fd001a4e8c09b80a9010a017c34580b50df21ff4385872b082236fc17f889902d2059c0058177046e0934128824f1a16) (q (ReplayFast.packedGroup 6 0x35f421a8d6901ba10e421f8d771af6500472b416788824f7a004c06f000202b40048137a58a02a2004c00100121d546b94009801a01bc3638071012202b43458009253605d4016840d094a10e421f8d5709523a2a004c6c700e2000402f8d7d1ad23594992843501ba087c09b928f06e235c41d9939b0da600241064137800210e421f84051aed01c600080ad00be11049fb928f005a0dc43a58d711ad235cc6b28d6700760ecc06e821f00ea1b843fd871b26dd01be09b8e6700de01c409b800102e24dfc73b85ef1bd101c609b86d7253601c40cc8d5280e304dc36b929b0bda01bc9c7800d026e1b5c0b38071085e10c4212929f1d2501c69b0824d011202b495b81770be24a6c02f80b50dee1fec37686e106ca0cd40c380971a1601c4134934a866b022419a43659a8e0bb46db41678bca0d9209bc06f001a00040b8813726fe085c94d85f10da2085c345808d015a05d4083939f0e42017c28f81671bda34cc0438037016a1bdc3fd86e100e60ee43e8876b0a59059e0568531273e017c04480b50dee1fec370800102e21a2c04680ad02ea041c95b817708761dac0b384090bde149228fc217253600040b8877705f64f442f793c485f7147c6b0415b9c1637742f78e1a826f01bc0068001271e04dc0ad80a90df612943b5415b801a01bc9c781370d160234056817500564a6c0ad853100de4e3c0068137011a4a6c34580ad02ea00ac0ad859f00de00349c7813725361bfc2f8872105f636149b08335849a0cd237fc0890eed137e2548e7e866b087c02f929685f704dc046929b0be21a2c05681750056056c390805f05f60ce41b28e0b010e073c994940682b71a2c068871e826f18ec32185b70e4200046be82171aea35942d1813716da0cd464d41378b4602240008d69043e037426f8d7b0d662902037c06f27be04dc6e3800d00de04dc0ad929b0ea1056e3638001015a35d46b2853100024fb46b381cf011235a406e80a91af64e640ad413780de4f7c037813725361bec00685f10c3e0aa417d85ec8df700040568531015117c605692cf1a210bee1b6842d01121b1c056929b00be02d437b86f90ff61ff437086c902c20bec2cfd3351a810bee345808d015a05d408380f72536017c0e78011006e0bb469041618d1602340568175020e3774693932b1b6504de03780011aea4f7c00680011ad202b429880011aca087c30f82a91ace073c2168089051a037402f80a9280901be0068001015a017c34580c501960344211843d0886167c054813702ea00ac083824b040201bc7048e671a62022405a86f70ff61b84995820f1b8d01be006868b01a20314056813702ea00ac1258201020e000422180a9087a032c03782110b2a16ac0b04201a7464ee46ee416182c23a3c6f78e791c1e021ca0b41678b3e017c6938def006e4f2a037c68b01a20314056800d026e05d4015824b020e4a6c0008443015210f42cf842300be1b1c19c8087016a1bdc3fd86e102ce01bc7058dc9265634ca0b3c59f1b9a34d49958e0e80df108c00686c70002110c054843d0b3e034403741378002110c054843d0b3e108c0688d691aea35dc6b9828d00dd00360008171015a017c3458201001a35bc9bc8e53011a05d49ad802d026e021c14a85ef1c8e10347228423087210fc2cf8e491c9a0ee40cd8940826f003409b829d1bc1003610080ad02ce00349bf829f05f64cbc10b400d82ce0004056868b001a17c4048840d1ae600b40ba45f1801a08040b380ad0dae0bec14e929b06ca17b42f2d29b000205c42f7833886cb4a6c37f400d82ce02b4298863b0402190c2db938f02ce0004056805f01520034048840d005a0d941b8874b1ae235f46bd9325076610d435983a912661dbc3f686fb016a035c2cf92ed1a0900361008167000205c4056800d0bca17c23bbd3db1cfd17c631d86430b6e00040568d771afa35946bd821701ea1acc2d1808f053a24c4069400d84020004054938f02ce05c4056800d0bcb4a6c17d829d0672138c37f84a925d1003606f8721000235f46b28d750b46003217dc68b0be1085e00093d682cf0bec0b380d1019608049bf85e5000205c40568d771afa4f349a3416780020bec3b580d1018a05c4056868b02ce085c6b981750056092c6f485ef1cce4f34735476b81a203140008171015a1a2c21d93e1087e35dc73c81750bde00ac1258dee82cf0bec0688001015a1dac9e68d7702ce3a2a3b5c001015208049c780d1018a02b4345876b253605d4015871f84961c7a3b5c42301a2031400081710d1635f46b28d75268e02249ba82670496358c68281c901ae4bd217dc0cb018a02b434582fb0ed6104436b476b85f61b5c3aad29b1b8e1d461768d528e3f00040b883390dfe17bc2f646ff9ac20bb46ed46d7800235ca0b0c3b901be108c06880c500be00340b08d33010e00dc4a042fb84020bec25280cb0bcb1a2c06280ad0821129634580d1018a02b40ba802b04964a6c00081710bca10fc25286d1833235846aa851f8bde350a252d39f000205c436884a50a3e168c1768d608da3037c211800d0bdb37242f4c2ed1aa9179634580c5015a05d401684470816111229ac0b524ee1bda292d2cf1a3d138e6e982ed1ab912966fe85a31b650ce66d982ed1a850bee06f8423017e0344000817100be1a046548d7d0536138c9bf92e71ace) (ReplayFast.packedGroup 6 0x385c07080b50df21ff4385872b046e0934987929302ee34dc07d8162816305a46fa40af8d361a5c3458281015e0bfc10080b11c1e3a2c12884e514c1080668e816989ca05860a681078d361a541b1836e81631a2c20a8a5d168209442728e16815f1a2c6868df51bde13940b4403f8d8e0654042800119a633c466a8cd900c6038421282ff039e02d437c87fd0e161cac11b824d04a2093c6608ccd0116014c94980e51986028407d817702c50036000800d007e33249da81a1029e34ec2508d78815b000403740ab8bde4b1a054c00119a60bb4663403f801a4f0c00680a9001a069401f800d015e06dc1b740a99b9206842f4403f834200360068d651ade05841768d3a801b003411780ab07f64dd46c9803f1b7e018c05493651c8e02149c7868b011e0a7412581c91c8a0db40b08d4d01fe064c00886c90ffa1be405a84a901b64c2c72640ab81521a2c006808f053a092c0108161015608042f68267011e4dd414e868b048e09341258021010a0654058863b0c8616dc98181c9045e02b40838187829a36f2083c2ed1aae340c6a98415168a168c1998c1e815b02146b08e9327e64e9473b80ff030d02ae0b085ed0d160034047829d049600849ba8267048e09340548085032a02c4076863b0c8616dc0698445015619140b080190d361a6431a86810d2a02bc03f9211028647dc1f18493031e02b433b82fd066631bc6348c5d180e31d44dc8c350ab61404300865308ce4802058c7212606000467680b1020e080607a817b8876034a0b0c68b001a023c14e815b0495041e31d86430b6e00046698cff19d214ac1d38cf681531a2c006808f053a092c0838443015235ec6b9815b095234ea054c00d020e110c345808f053a092c0548e4d1c8a056c9f44107853a187a054c08501520d04006808f053a1a2c123824d0496099c9ba822f26064ffc680816102b605ec0838d5482f74ffc31d9385017e4c0c042869904ce0d04345808f053a092c0e480210032091c1269375045e1a6c321817b01fe0804272861b00fe16cc0a183df05da063c6928dc31d0637340bc841b134108067458e711b5234740c3c36d007e105406d809b00224f04378417b8d164f546ab8d0302d310545a08333180d058600080b119d9056e0158021025d02c60008cd319e233346608297007e105406d9311013502a60588d6f27fe02a2058d3ff1ba102be27293d505da374a006c001001a01be670814d1c41003600685ed015e01bc9eb800d016104de196897c81630bfc31d86430b6e1a2c0588ddb0bde4dcc6de835f165d02c634582ed1aa6358417d8520815f003419c8de080df00340378d3b27fe35cc2548d7a80df003403782a300e202bc90a8e20815f4ffc17f80b127aa02bc083c4df1ccd02c61b781c5015902be9ea84e51ce2128c0a78e96815b348c27140718002334c66382ed19c101be6a193ff278d0036006806f27ae04e403840ab87ca176c941807e80e30004321863b0d16334c6708ced19fe0bfc2f785b70a4233a2037d385000201bc09c8cc880df110c000941900de04e467b406f801a04e427284430682000434c86950d16338417f8b5f0a2e2d5409e8550801b000498d400b9c5600262728e3880031a2c056800925a60024056868b001602440008175005a05a4206400180120004056868b001a4b5c6b3400d801a00046b48d65043e002c6b98071016202ac057800902e2017c321863b00de081c2db932513ea276c97e92c90da64bb41dc8d7680df002415793fa80170024056868b00de02340ba802b25ee1a2c037808d015a05d400b802b001a002400081710016056c96792c925e607f499640798fb61c1a005c00b001101be00480ad0d164b5c00480ad0d1601ba038c00900f201c405692da80f304dc004407180f20244056868b00e205d4016840d01a2041a038c079001a0024000805f0c8618ec6b28d731ad2087c1458071040e16dc21a85a32762215c96a4079801202b434592d3001201e409bc13726c617c209bc0dd001200045b94079801202b43458079050e0d1203cc009015a1a2c03c808d02ea00ac97b8137001a0024000817100be01b43458161040e056c21a8431266e18443098de9043e27e4118931282c304dc2119349001104de0048107054e04dc04380891bd904de0008171001a002403c8107054e0abc0ad820700be02d437b87fb0dc205842f792b31b91041e34580ad068a002203cc00d00120c8c0008d691aea359403c842308624dc203cc21f000235d40448009015a1a2c96a806fa7fa085a006c17b00130004056868b001235bc0468175005a00342058e46801b00040048d6f0d1602340568175003e00ac0b8800d1b7e4dfc6f085ef23de394a006c089000200249bc8d6f0d1602340568175020e34bc95b8177001a17c49ad8e0326561b8c3fe86ef00de066c726930b259e345420a809880df00340048e03000235bc345808d015a05d40838d2f0be24cac37087fb0dee0a2c044805f016a108c21780788013003400080ad00de00249bf820102ce04dc0488001015a1a2c0c383651ae5061e04880ad0d160cd40c3836582ea00b42054187800202b402f8d691a764b9c6be80dd086a02d437b87fb0f02061c25485311af50cd6000805f253635a49738d7d01ba10d405a86f70ff61b843c08187251e0dc49e441878002))))) (q (q (q (ReplayFast.packedGroup 6 0x196417242e78cb20b9a243c657090d121632b84848907195c24142e38cb20b8a11ec08704791ad634186b486071a2418144ef8d0e13ba275c68709d51bfe34391f8860f1a2418343058d120c12240c65709011ade34186b68d771a0c35d423b810e08ea2bfc6550afd15e632a85788af719542bd46fd8fea1f9237dc7f50f911be63fa87968def1fd43a446ef8fea1efa295c8030a55137e3f684de8daf1fb43e646d58fda1c12368c7fb277d126e3fd849a8d9f1fec3ba46cb8ec61d82364c7630ea51b1e3b187428d8b1d8c39346938ec61c4a33fc7b70f6919f63db87a68cf71edc3cc46798f6e1e4233bc7b70efd18d63ef87d48c631f7c3e546138fbe1df2308c7df0f81138e40784e28be3203c3e745ed901e1f1a2f4c7570f1117963ab87688bc71eb43ee459f8f5a1c622c9c7db0f3912963fe84a48b231ff43b2458f8ffa1c522c6c80b0d25162e40486928a5720043494525900e1a4a290c8050d25147e3f5863089cf1fa431844e38fc218c2008c6d500211386367801089bf1b2c00844a58d92004224dc6c500211266035873a892f19649b444958d0e4cc2249c68326d51146330927c83c7023c0f14411811e4952206c65b0cfd102e32d922e8813196c918440581e64892052c08b01490fee32e858c874f0244205421380d6084a108c06b0421085603582148487023c1214245811e0912187c68b061d0dbe32d867686cb197c24a412f80d204ba050c08b0141029e04580a6868319742c543398cba164a19ac65d0b1d0c5632e85908623197c24d430d8cbe125a180c65f09250bf632f849880ff019c03f42fb8cb619e2174c65b0cf90afe32d867a857b1a2c18a42678d160c42125c68b0619083e04691f082df02340b7416d811a05b20b9c08d02e5081e0269218840301ac8f24001800233a20c0c00119a505d63ef873282e303749954101810e065417f810102c505a60d285308203040411e4161834a14ba080c72f0e1d02d6079845c815f1a84357836280e3436c176903280df1d5c3bd403f8ff61c22004c06f1c5600240378e2080130024037819f02ae05c401f937f0d1602340ba801f0056083c1568070807f002494d803f00df01bc0048001029a33b46708089033e4adc0c08177259e4a6c0008cd9198e4d046608cc3051a01840cc803d015e025c37787fd0df2080405a8cf1085e483c67b40af80020934128936119a901be037806b00120234345819f082102b614180e7059902a601683a080df0024000806f253602a401f40ab8002337a054c14d015101c66ef85ef1c7d00fe6a582ed1b79002e0359284801302b40048e21007e00260b08009015e01c40a6800b015638fa005c2ad06de4d4c0054071815e01c410340af82c20bfc038800926fe000434d86970d16336408080af02d227cc59382b714c209f40dac1d5016105a600093eb0a5502be00480b1003202ba080c00119da05a467f40afa6fe02bc072808b00023364035869b0d2e1a2c15680b103aa333413e824f014229840da90070a5502c615692de815f000466c8ced0d361a5c34582811982094453180b114c101c6004807102c202bc0a68e3f020202ae0558e2a820300249bf80af0d362c2c34b81010506012407880a3811606f4051410181e20a7c16440af81e20a7c13382cc80e30004038800902c204040578049049502be078829f26fe1a6c34b8b0b015d092e321863504961a5c585858d068203c403586990c8a01fc0a781430e7612541f48217805e0e82080c2ff068204040008ce9042e0db40008ce9068233c41258cfb076e019417f829301e20a7c9bf92e70c6a190c34b868b04ce0b146c8824d199a16340e693390e5a1fb43b783a90b2a188c221852b13e616fc5ab426780020d7c66f424b853e16ac30d421780020d0467880f10d16330420a8895168214ac0d28443283d0586004800126fe33540a68dde820f07541014101885a109473540af85060b22004c009015b35b4000814d1991002600480ac807f00040a68ce0801b019c026807e801300040388009001a02bc907850f0d8e06540428681042e00fc218810102c2041c270824b26e636f46598e310bc60fe403180e104021a4c37b88010ff6200c3c087b108a2113c29d83b51c4d092e345824996620ccc5df410182023802055c68b05fe02aa01fc03f1c7d091e1d58452842f1a5490786c7032a021434d834706c600fc21882170202053404780010d16334c9728063016a0af437b824d0ff6092439a81d7267e0afa11bc4e709c2480210bc6950d360d8c01f814d02d300043458e7b19a902be057800100e102be0b48001015e085c67b41698d2a003434d836302c3053409d80a8820300040a68cd8807f00049534009800200fc0048070807f00fc154934480131a5c34d800d007e023c154868b048e092c0eb828501ca00843638195010a0404069843d08864c0c0b48161029a002408341618d160aa4047824b03ae0004669852b25ca4cfc9a78300807f4ea4000803f00e333b40a68e2a807f003401f807102c2483c2728217829a38e2103c69b0d2a05341b14071a41e003400080710a5604ec0834169800233640b48e16830f1bf405a40af89ca0dba01fc00d007e061c006803f05d202ba100c425266502c61fc8a5c815f018c3638195015e02c417f81cf02d23a2c21280eb010a) (ReplayFast.packedGroup 6 0x3e8248ec1ef0afd24260de8825018a030c060808d0a520d14484907122a20ccc68d815d1085242648e88f30a2e242248ec5110a3a247241cc0c3105f009c96f482d997a14ea12ac025104a21bc416882f107223fc32980c30116023c013808d09f6057416c868920ce3e4c80882550b1a1b2418282ed25be4182273c4e71a8319e424048d98a06481a417c1c1122520b60de886f11b220bc27a86530d1235043ff925b106620b46a1c3f923c53506301883291b321bc28086530d12236469fc52b0fe234de25c91e891b3182446c4825904a34dc4374d3b85ca1b1c69cc7f923d134de1af831d1a6b022c047828104f6182c6884d33898e0c02698c57b1a4f184439f4d0d85a60b92412c8a1004a0d544128d0d046224ea686c0c3004e4b7c047808d201e417c1769068904b06f4412485184a6093c7d4482586aa0d7c061802725be209468688509a4348cc24b4851849a005401381fd0116023c6938851012a3e747c682ed1f4534361188d0c904f1fc493c8496904b093400a802703fa030c96f808b011e209441381ed1a42349c17f887b9f2a0944849485190a207b443d4d2f8aae15ea694c0c3018202441a280089a1b343441948d98c062362693d08b202a0bb483d4d2587f213a2691c6c70f253486045808f011a3e4482c825120b5347e00a802703f900960608025025d1f463e882829a3b149430885789a370ccc4844d178502345606180b70599344600a8027040534360ae88fa9a1724ec301886e9a133fc40bc8fbc99e31b1c6784d058a2613aa681c03500e64d643854d018dfa204a67fc0c3016e0b2267dca5d090133de3de852b0c4a15ea678c7f90ccd33b602a80a494132874507837f1411097632c92790a5609741734ce98d06180c307927e99c3021c144937a99bf07541084cd98a5e02ec22f4cd580c6072c24d4cd3811210bc3684ccd81e233260d280d28487075c1214cc7a23e45240d192b89987171c5f34cc18b8216ec5f047e5a6aa1fba3a6d1fd0ccd1bce329920688071d342754401a09641342cc90228133105404c429584a2025c37992ae847b064c07f8162800f10c42f7829501b6105404c86ed0e521b3c2008403000e003c3f2815f047932fe945844e997b19fc2c54cbb8a8e116a3b2c0450ec932e604782a701a51c0e1e4847d00e61c0c08e4cb79dd217bc7704cb580b632ce2c382029963016c0184caf839a094c9574cab817e02f430f41a7834e042409742cf8bea0c8c117824a84eb09d407380a4858f0b3c05e82c68ebb495c3ae4ca9963a329e4f585c9161931962078538983f47cc35a4b7589ae10325b9c20b21a92db63d8853a96d715542bd4b5b88ce12c42414b4788ce2d1a5acc55525552d5e33f8816968f12c424984830f1e204a5a2c6bf0d612cee2848300966f0c04598c64906812cbe1538342964f110c31043a385ea0afa1ccc39900360e8a54ac36f0c7a0fea530c2d30d8e0b8a52ec6790b1529062898a2989ea14ea4fac5ff0fe927ce3c687bd0af218ac24044f18a3a13c2183c327060d276e1c883109373149431a85f892fb12d442b848292830c8c18749338f1a145c482c7b10a71225e1c8924e912b144c27648578cf21fdc8f4480f8fe247a2406c5650ac600c23f6c5010fd9202e31e831490130c6435847e789ee1f9a403cb6106952016091836482ff045c0bf4803896a481a400c6350a491ff635c86648ff7075c12247f58112021c3f447ed810a020c0be47eb8f461fcc8f447e98aae17e23f3c46909dd1f9604484310da11f8604580e501a51f7e00b81fc8fbb015496847db80ae080a3cbc0f30f2d1f5606f80d701ba3eaa3e7c3a907fa01d214dc7cf1e4e0a6c799417b834a03cc0bd47d18cba080a3e7c28f051a3d523e6c03b07660ea41fe80728f9703b43e4c04f242d010606d80410836026a3e3c0d108b91f0637080748f7f00e403a47b78f6e10a421991b08f6f473c21391b48f6b14343584735810e0a4c960436180a21cd2038c07122950d761b0835d0d611eb6068845e8f57068c19d47a781ea0b323d0c035078a106c039935901311e7693583488f330d5c150921c8f2f151c0e3479186ae0b32082c105025d1e26281858c8eff083400783a88efb110c3b5477b892e498c1814777805e080a3bac2e324f21d6c1a4427981ca117213bc27904ee1ac23b7c02f07391dae15786208ed3150c230476588fa04723b1c11d0ec301e427047578dca01d239ac1890e691d5627187388ea70d9c1d4427f80924b4213dc27f0d5a09ea3a8c18b01411d2e029874981d24b421bac58d0d960d2a1b9c37506e6193a3a1c1970da11cee029827901491cd607292d08e670abc1a1472f85de1d1439c410182f20402395c58b0cfe14e2393c0f308b5040607d81008e431a0c99046d380ca1b4a080c29302011c7e043933883a7037c0e9471b8d064c8a38cc08326b91c562dc92428e271a2c922470f81e24882385c08327f11c261e7923c8e0f01a491d47058cb648a203ac05f00e901de02f807680e7017c03945fb8d0a17ea2fcc6850bf117d634285f48be71a142f944f18d0e13c2276c68709d913a634384e88afb19542be4163810a058a04dc083013505960428164875301941d440978106025a200c08908010836031820c87ff02241ff44038112100a04cc08301310276041809c85cb)) (q (ReplayFast.packedGroup 6 0x3824705814b09960eb40338ded1e6d382e3b48e0300ce052c79e4e099c061da4033814b1e71380e29f87691c060ecc1e283771c16150c7044e0b8296377a701c53f0ed20eac70185430296132c6f08d7d22b138260a591649c070eac2658de102964572700c21b214914fe29f890e9bfb1fc493c8d0c9b7f01ac8798dbf21e137be85a83cf2165364e6c983cf07a247126c9d1bb07a646fa3b4c53f075601ac033802300261da47ee8ec71bde3fe46c983d11ffe37f41ce85871c023f4a6fec76900ce3b1c6f78ff9079e3fec2a28ffc9bdf1da47fe85471af70eac6bd47698756032c05c8def07720efc1de8dfd201240143b4900a9bfb37bc29f83ab1bfa35ec7014855843e2152701c3b307723fdc7018d811fa9380e0358fdf1c03086c42a4dfd875637bc1de83b91bfa151c2a290009bfb400c6fcc0cb017211726facecb076a3b226f7c06700d23aec761815109463b2a6f6c3ab1bc3008c009839a8a7f0eac06580b900ce14cc46d853f1bc211847644de18a6612dc46d853f0756032c05c80671bc2118479e4de1829614fc03380cb01720eac46d84611ee536a62ab85ff0af5213e2b083fa8bbf36a478a45b58bc2177c2b083148a7f16d429f814b1bc114fe42785b911b637b41de8def0cca1fdc33f853e9be315542bc48c3918608326f7cded077a0ecc42785b511b60eac41480cb017201ac010846121f2469c6f790b9043621826f7c5870fb537b625b88db0756032c05c8dee909f16d46f088db0756032c05c884f1bda0f4c0a58def88c246ea6f6c4b702964712427c3bd077e16d46f088db0756032c05c814b08c247522dac8db0756032c05c884f0b6a0efc23090049bd349e417345b591b60eac06580b91bd116c62da863d0b61213e46d83ab019602e44278de988c23fe2427c8db07560ecc1de8d7b1fee213c41485e0909f01ac7ef85b91052161c7ea821b10c2213c33284ff24a1378646d83ab019602e46f084611fd537860a388db0756032c05c84b71bc137966f283d3077a459a6f2d163077e45f26f0c46122e5377e8b08ddd876645626c0c5871b01206e40d86d09bb71fc46ebd27905c5125e0f884969ba735f479c4dd189fa14ea3e7c00f00061f3a457c8db121d20a641488af09b2243c46388db8892236a48ec6071239370e23392749b27364c1dc83c51fe9364e0338ec7075a3b126bec3b9078a455245fc60b0d6122be45788be918b119c24048bf917e01ac033801300423de487d885b0436088c85e91d91ba2080a45fc85b00d2231417a88af117e4592462c829088e019c6e188c507e217546be477585a61dd2462cdc31052032405c8067002600844628203118e0ed41e78efd04320b3479448c580ce3744384820b118a19846c94dd18ba235f23e6c3670f9937362518ed49b93128c8094dc7a10208948674dc38196031c0358dc30a5243d26e1c0cb018e01ac03484a30a5240926dfc06b00ce0ed41e78f0e905322bc41447558eaa0b8a6bec20b1251307e10c821b1e5924c669382e29187031c034904f23760bb42d191950e66475a414c8c305ea20a4498806b21f601a482980c9018e0bb41a19198926301a44989051019602e422f493191860bd425191bd1052242c42d806b21ea032410f87a72271242e03480671ef23b9c2518f6691cb0cb487548c3905222bc8bd916500d222fe2519038915f032c063852e915322a488090f50b2e440a454c8a9239216648e548a98b36168c8ee482989b220a406380cb0a5e19d46be4885a2ca168c8c1482982a220a243bcc1f0f5d20a643b80c7019614bc26c80c922ca20a41a19151110a0e94465832d11512216457832d126121de06580c900d61984418c61f0b6920a606380cb0a5e459426884af1086198441483a51216239427e85390f621e340de8b5b1062045c442482989a2136425788bf118613f429c87b10f1a06f45ad8829022e21da6dbc32d24ce36ce1a48daf8d9620626d4c2191e61368606480b9059936767f38ec104463f626ccc21f043642426c9c06b1b2315842d94d8b80ce3ce46c2c21f223d36060098021040535f68ba8d7b819602e423047d18d521f42369c6d3041935e6324864d03c935de18c830e9aeb12e44dd4d73853208326b8c50d060102ce1d480b304191d5e22687570f0935be0f092de852b0a2414a410d821a04ba6b6c0e300fd35a640386648f3f18d43d2456d8caa1ce436384e30ff215b4332417d8f3e05f26b3c68b062e1ac26b0c6051ac135961b2831108e20e726b1c5570af135861bf85c70af135760d18cb8968f13f45a34d4d8ac235326abc609012a149430984209aab13d428984e89aa70e341ca80308153005c0544d21865a0d2a68dc4652401242632c8d2090e7430c86d85ef21c901c64508825004a030c06083450186009c96f80c50122023c4a780710666443449d861f0bde454a434c66110871afc17d48338d7e134415f425584aa2282360c7950959095641289090d82095441984d7057e21a406280c3018219844338623068a21cc307833322a520ce41281c1018603040478d1b106608c41a288430666443268dc825018a03040468d1b02ba14c48388d53046214744a14d53811e02348334d1b904a346c6a9823111f5354e06180c1011e0d148864d4f89ae0afa12ac255129135362e983409a97156c9004d4784ae) (q (ReplayFast.packedGroup 6 0x3b416647098e623ddc3848f7a8e631da46c9471d87060e04503470d97c633045ef410f821e0cfa13fc0e304fd186e2b480308c330d141a1858f862e48fa208c1dd0821123e6e3821f091d153e02383c30aee0e22296c43f0a59152e0d683428a931864068861a8a7f18142bc44a5896a12e447140a185a64802011c5a31ae5000601180a1000201a425283bd07560ee46fc904e894b01a403383ab1dca0ed429f448d83064b4222dc4f708d212021aac78d0f6215021a6c6b523ea47a2165c71d041909e6954820c82e332f42a0414ba55e1cc467040a18142008e0a88022814b214c4118117108d02860a5800100d602841de83b3077202947098e2121f2469c0e28da1227a05c410f828b0dc24b2c6c090b90396230a052c3ab019602e4230800101420ee41de80cb018e12a429491d28143028425180008147032406383428143019c01180a100d63c4c06480c705da389a050c06b00ce3c4c1aa82ed1e9d008e033802300d23b6c00084a90046019c00082cb1e7a0edc70b8f410a8a236c414891700ce01a476d806b1e160bb470d891a8047008c06e80d700020ee41d580a1224609e47d340a18756032c05c845d00020ee401180d71f6e032405c801301460b32011c001077e0ee403580231c26377c86e917727563604852402380020efc1dc83ab019602e40118de5277645da011c6e300020ee40358069014a0b2c70b903521ba0bb48a680230a8a12a48ba4023829600041dc8069206a03e470b83ab1c064ab401b80c70046007c009839b073a152423a848d0b0a3edc08e830902ee48ac837835901410b2e1d580cb01724eec7234185a30645bc2f7911082db01a40aa40a580020ee41d983bd22b645642a6800107660ee46bd915880030eac06580b9014a116c2c780011afa05b2000c58f014a116c1d580cb017200048b383d102db4eec8b040a19ace05b2000c58f08b6029403590d90756004c0108ded22c2037c00086e1275632cc851400188b602940a5806920620eac2c78ded22c2037c1a6854522ca066c214870d0646153c2a58e2500ce000405c8013007e129488f8cc706ae0be416586b1030a0c6c18c906d014208f40bc8fb2894b01ac86c805d043e0a2c40d434d814a116c1d5814b00d240c42c78ded22c2037c03590d900ba0d348b2819b08521e4488f84a5051605c440d86e08f23116c38680c901721e42386c069206201ac36ad0d905da45221a6c45b075601a4818858f1bda45842dc84af00d64364287882911b6245c36a82ed223e45241ab88ad069a2d8433246d5814a116c1d5858f1bda458446d806b10aa43622c7c14b00d2116c033811302a9116e05283ab019602e403486d502a2163c89b902b079e44d422d8547094244e22c7c15107561c340a580a5006e22bc07c858f04f236fc0b886e3255a152605c802300264b441cd81770a91163e45780dd0756032c05c806b00ba163c6c984071aca0f4c87b91b7051605c43708cbb19a647226b2c0dd019602e4035805d21e646cc14581710dc232ec66991c28b1f00dc1d58df91b7e087c0b886e30b1e36046f78d651f820f3c7e14d658396008c00982571c89334e0cd8cd2915f0eac0349049079e37e48234279819609e2386c0a51c26054438642cb819202e401180130596182c1ce470d8e1a0f3c1e4919e8e1b46841e291ba8dab0d7c6d043cb879639522a4c475023912960358d8b21b1123e10d909486b7021c0e784a4814b052c03380691dbe3ce41d5848f115e3d8c6fa8f650e12128425983c11ece3d5c2a48d65014a3d2403380691dbe01ac1768f0e861300f40bc811c814b0d6c03380c9018e0614776833b00ce01a476f80f90172004c17c8319014a3acc01e8179047a047436a870c830b031c00f8185061205b26b2ce6500ce339c000811300261ac46f085851ac9399601180130a120e6a6fac06702a23ce2457c48f00ce01a476f85470a9a3d9c2508f64891f0eac06580b908c2019c4578f628297052c24783ab00ce399c79c8f37075a37e479e453f9bf23b8a0a5c14b078a14fc1d58df51cca37e47fc4df582960f1424783ab019602e422e8dde8297123c29f91551bea052c7fa4e6b8ac20d0229fc3b30a7e123c6fa84a900d240bc0a58fca891f123c733c1511be939960a58df49caf08c48f34e53863605ba728c6c705cd123e24783ab1bea37b606580b92775123e6fa80671bda123c7618fe907723faa726ce4d1e720f248aa4e4d877a0ebc79b4e4b8cce49ec1724e4987760f1c7ab4df59c92384c6fa8e4b1ff60f3c7fc4e4b877a0ee48004df580ce37d47634e49875605146fc8e169c8f384c70bce171c8e0ef41dc91729c8f458c1e791609c43019c3b487151c420ed47bb4e399c7246841e991a29c730f241e591c49c630ecc1df83bd235d1da61de87689c43019c38a8f7a8ed30ee41df91d48a7f1da429f8e211c7238c2722c1f70ad60e72657c291195d390630381f505ce38fe693857e9c73384c1de83b9028a45ca718c7690a7e38847098e31079e05148b04e31828a458a715c2912629388629f87691c263882713c3431e9d38860a28e169c371f943334e1780ce3ce479f83b51e79384e1d58df89c1f3da41d78f5e9c170cec7a44e0999e23432701c0230026197c32e839e8a7f14fc3b480671c0638242a1814b1e8138263b4853f1c06) (ReplayFast.packedGroup 6 0x1ada762c50d0c9215942b18ec505f946ce0f682e2a36332048ba86590d06303c1fc84f90ffe496c7614b3186220bf43378b30a2eb180c550516fa3d2199c25785b9166d411e30f82ad0b65059e2b085d102cd355627a86850ffe496c29286350a261e846aa81570c5617e4390822f208d44e68f18c72a26b13fc27a8c049d173a2c17e510d83b607f20b3ce4702ce16ca761c46b1d8541a62689068a2071a0c3438c6ea203136420550f783da3f2a7ffc6871ffd43d63ad834e940f025450350f184ae0b9a843cc210c122aba840c50109fe269a83dc371074d34ee17e8301022612bc69d5071895e41a26f4c2fd0602044c2578de90bfa34ee78a86291a7537a618a834103ce16e46f44dd78cce47fc3f8862d1bad37a66f48664a0db13fc27a8c02a0d3048c188506789fe3c5282dcd2716d5413e303904e980313fc27a8c00a0b30cb424949d983ea07c44ec50518a26401a827c1f5205d31760fa81f113c10a9e56e84f915ed091691f830f054e0912609cc1309ea13fc6034c13982613e462e504d8c820c3a825d0dd043e3cf2824cc0909f2314a3fec6530ff9411e1918266878f0f341e383bb233d2bee57d91e8a06747f43324a31822634324ddc1ed146126964dd84ff0a0226924c6d0331716141c4c6503389fe14044c3495b8a0e256a4ddcc090a0e26ea4bad03315ba141c4ba503389fe14044b84941a4ce055c4a0502f8cb22982815c32d24113ece32085b28db71b6c3334775865a1dd23a6c5ff0e9a358a6a0cfb3254a401a3e1cd631a821f0a4eac1f503e22752812d2351ac5405696f85b6a02712fc903500f8c0a0e0c67d500b897a0e0424050098a2642ea803c60f0d693ffe2348cfa901f0b4c3f1880e9ffb0e0c4f94bff89ee140c27e8bfe9ff7082c8434ff58c6618dc2d64ff183e2278a24cc01909313fa628b86b4943f07b450f4e718966119c7384fe785a6138a2d2c55b0c1e16927efc4b9186d1c563418f148cf719fc33d867908ce145c38a4ddf9bbe2d6a7eec4671fab39c46864de58a2e379267dc65719f5376e1698ddb23d12a363428a7b151a18047e04fd383ea3f2e16982e29ca339442c64fc18a4a18d47d94a7f8bfe29fa7d9c55b0c1e17ca527c6030c02293a530ca610b192a9655286070c0a2a02552caa50c12305253fc6030c0229fa7d5c4bf1347045c6ab499f93463eac4cf84ff13553eae280850717e9268e28184fd0a0a268a7d4c05325a126265c3850713113e861698f689f3b0cb41ba4f95856209f27c9c4bf0d0a195c9034e67865a399a7c8c6010bfe30627bbd27b0cc93da60f382e29ebf16ec3334f338e821b1c33c858d0c4e121278ac659240d3ba62588c7a9dcf03441a14c35865a30d2771c19f0346099a76ac6850aae17fc765d2350af535ce4458d731241202634588089d8b04840184ec38a3a13a2753c51d0e413a8e5ab85389d43033c1a14b45863a2d123e9c7d30dde358a74ec6530caa2c3a403c325100d232600088c89d2f0cb44034e939296145c48745b58b6a0ce2747c6530cb22232482c6d912093a2e08982e49d0f0c8c1774e838cb61af43584e7fa6ee47a23f4c5ff0fd129162e48a449cf70cb435b4e798366034a73bc6850ab61f8c6c54e038f3e13ba3f5c4bf0fd6380a6abd1e90fe249e43c68d569ce3348c2414e6b83ce0ddc18a4e678e7a3432732c6830e4938c66508c6d0d0638c2723c5d10ac2389a722c117139138e62e88e6a94bb29742424e31a406380a713c6610b5938863078be69c37183c63e4e178c1e3112709c60f162537a66f487f09c0711a46aa4715890212ac1d685388e131c543844dfd88d21f9c92e84809bf3144c70d4df58a3a45425b0c34f16c2199a4bec46712f937be00d8202968b196c5a247e58fca47a22d2c3a50b4917ee2ad860f0bf537b637c84aa9bcb124c5ab8dd092fb045c4be4de19bfa47a26efc7930d8e3432403c80723d1371e0fd83149b7f274408b8c4e9b43194c32b8af29b27067c0694d8b8fe2199a6c0c29d059935ee3f88664937319544dc4d738cb226e26b6c5b70bb1359e2ff8c3e93731a142ff89b89acb2c4c3078b1e9aaf120c31782e49373155c4dc4d338d06481a694c6830d0a2c6a684c4671a95338658685ff162d1d5e06f875690f7141c6ab4735832a1cd23e8c6a50fa10a5606c829490a3214443d4cd9887633620f1c64b03c50c2607d830886b7018c1ad4cc39c6238e244ac5bb198513c623584f08f4313d444a471f81b61e82149c2930e3d1c6601a871899a713d49164cc78a1234ca660c1df042514b60d5852c997b0a8c90a483385ea20ca65dc32d24cd2d6e27e8b5a8f2f06943cb470b81ae1c2a382c6bd0e0932ce3458173005a4ad4067928f03520022087c1ab021d2f8e0248d6c97bf1a2c69446d38b461b4a3fac9390fea222a400c4430552034a3fac6590fea1a142fe886d0a4a020c043817504c207b442e47f58d0a17f4305892110021fd2503c5250c26107a4d0c4c9057d246e2df81ef0c0e2daa471c29f0429236e01580170405078e18782bd0632078a3a8c0e50ea1230e0ea8212915f192c2d948ad85c618bc24047cf81ba1b4a30ec2a90c391b4e3e786d290ab015c094481b89ee206a423c823191a181461048238c0217fc60b481b8a0a140c4d047919a1241ca398c50906c91c5639887148ed3)))) (q (q (ReplayFast.packedGroup 6 0x2a3670b8e7b17390b3e18d82cf02ae0c3c2afc1a314310b3e3428b310b1619f4167855f14f730a49088c728abf157c54942cf8d0a162c33e8a7b059e245253dc55f151a29ec1fc8a88950b0b8450cd23f165e0c3a48cce931051245627e8d0515310b3e34284fd0ffe17c42c5867d059e3414633455f98a21a143ff85f1059e31120f9cb31032e19640b3910317e614ac64f881103e632ec5dc41f38a2631aa0cbcdfd0cb2059c640868503e616343638aa105a6065a270c4ff09fa2b6211bc37d249507ce61d8503181d058e0b38bf302c63684527823715fe059c0f98ae8846f059c0b1823715e62b945838da108d23b1458c423782c6059c6d082371a52059c5f984e10abe34a452790128abf293c56c83f90b1619f48f144e1949e34a40b38bf320262bba11bc16717e62bac52781f39a52200a0cbc19705c507a62a983fa832f07b451a4163832e31c46368ab10cb2059c5f9858b0cee138423482370abe058c0f483f9240a14dc20e847d23c907a632c8ab10a42495c54282d3236628620b1c16717e631b427082370abe11a432c8ab10a42495c2c5867d02ee0be46088919122a2a8c7e582d303e607a40b190868abf12c4641423789c2059c5f9865918da2ac42c587ff23e619f418d855f190a48546a182368abf3ffc636858b0cfe320c6508c231c62144c63244e182ce2fcc63686591562162c33e8c3d1896350c5fe4197832e059c5f9916f09c2157c25f8ae1152e0b4c69c86c717fe0b8a615c69f06712ffe0f68a2a8abf059c61944e1a40e059c61686591005065e0cb855f097e1a1c0b38bf309c23c5250fc5610669138634384e08abf37f4343865902ce2fcc40142cf99d2183c2ad82ce81431964343852124ae3f2c02182d30b1619f4050855f02c5065e0cb8bff02ce3504343865917e6287c1fc8c2b15260b4c290925705c607b45124a1f8d0e196454782d30a42495c50f82e29857196418d8d54832f059c5fd41638d0e481437e91fb032e157407d816297ff059c61d4bf397fe2fca570c6851e2913862fe84e094a712f490b42378cb2308c6158d550a260b4c11b85eb0d691386234865905a647a43f892790f1a1f8c171845b0aa639aa0b1c16325ba1382527ca4f15c2294a90bc37d1ffd485668287e718560fe4650521188d247ea906c019005e0e6a903c6870d0a315a5f9d20709fe13d45f9520797ea13e4616520395ae1c4c1fd4bcb978613fc5e547eb87f21faa881c685220545d669c86c705c618a49034d0588d234126fed175181a182454f4d419892180c5484d3b85a60bba56bc64b0aca0912482c2b706911bfe2338cfa82db019c0b644f789ee37f2153c2e10495059e1538391120a116459886ff0a4e059c5824905854e0e4437f8b0515ae2412699c43f18252b6e0dd8ced031d2b5e25b84b915ad0a9e83482a6920b2b6c5718afd162e2b541fc844912090a9e37f8d33054e2c7437f8adb1a522cc437942a79a522cc415386f3160d059e5808d411a7619840b34d3b95c62bf458b8ad507f234ea580c5170a222c026a0cae315fa2c5c58f8b130a2235028fccae315fa350c58b51f1a3e227aa8fac9eb0b9a2b528f8c5c316254746289860f07f24742570c60915c12b6e27f84f515b547be1878267011e0b828f2cc6d23bb0b4c84351d7811a023c13348c78002231a170c2df05c200c28e7c08d0116063a8e4d2ad2705421e32c9260a0e31a1c7d0c7ff24b61252636c6870d0a31b2762c5112409304e1b8928e97930fe46aa46ff8dfe2f24603cc9f0c062ada5e4c6ff236219647d0839118262f246378c0717ae1a1422484b702e12f2632c8ec520e20e44288846b096e48145e45071872212dc5f64fa198263e8463950698a1a41a27d0c50d20e23b1632c86870a2220b26f4c1e705cd2416288890523c534ce28690708dff1bfc598d0870c02180c54146ff8dfe46c432c8b311a6637a41c88ec5096e2f52762cc0509fe1a0c2c5867f07223b1428b85389d8b11245ea4de98cb213d4341831b0ffe35548f983f90a26401c6138c1d0d6a18347234d338dfe46c48368c6b07221a0c32c8513184249a4685c44917d52cc637f839123622cc460284ff0d0619642c5867f0a2e2f5422484c30a712cc627a86591a651bfe8d886ff1bd22ac48b7850d0bfa197418d868b0d622cc40938d0b0d22144c4148ec506820c5433781fd06020b7c92381d708ca055c12584eb064619f440b849295632ac4300860315092ac65588609184537a66f486ff23621a0c32c8c0518d631c427f858d0ffe1b1c8f98517200e319c2b085d11f420cd26f4c6ff2362144c27a86830cb20c6c2c687ff0d8e47cc92d8de91aaa401c1fc8c27183a15842e88335092a079c0ab91c89bd313d434186590ffe496c8f98de8a36f17441744de98a1a0c6c64e84950926055c191830f0c9a134418046ffa3621bfc6f4916fa10e18046024de98d2217f46f446ffa3621bfc32c8c0509fe34ce25c8d329a7711248e7471b8a1a048c26783108dff144c27a86830cb2143418d858d0ffe1c6c363925b064613d469d8e8b0c9a46dc37f4de98a1a0c6c289916f0fe21fbc93c86d923e6499c1918e8b0dfe055c187864d0c9637a2745c4650c5e3a2a6a0c3f91a8146c68d88c86a3931c4c8dec2d105c546de0ab830ea36346c462c44898c7e12241b74db39b66) (ReplayFast.packedGroup 6 0x9448474dfda17a3f1c12b914283b3446c7d782572141059e32581d902cd1f7e01587de9b434a3c0044d9989960c426b0c6490629316e28e851718b5355639e82e29a7f3cfc892821f21bd34e6155821096f30c945bc4d2f864e0d2a691c3b11ec934268a7917b0d6645fa599c32d1665098e30482629a0b27e41928a04987b30f477c8d9920fd08b60f6822c98cb194c73b4c3d98ca30f2674d1331ea6087c8764ca1865a0ccc4f84c8389fe320a599c3331665320e224854098cb089410c8f0a98c73d0c625d129043e438a090c50d23d600c40908364831f063c0d9833e987b432c6cc8f24964b0ccc5924c3597e211246144c318dee204a617c50b1d0530b626c836e984b06ec73c4bed97da432c1118f24904f209c3334c11864a2dda5ffc18d04ed2fb6110822b1e15236632984b511b12f4e571844915a92f2625a8c48977717244ef4ba99c7e0b8a5d1c5571ac12e5e05e80bb068516f62de8c98971f171c2e48a0c965f0a841a14b1b8b92280a28fc1bf014113760fa8655205e3f4c54d82d30d8e137428f4245848a1ffa58cc6610d7a134c57fc5d506dd2be63a08679118917ce16985f31e292ba63298d3e8f3f440c82745f3895e2ba41b244ed8be61e7c2764aef89f23032574c113210d186e2b3861a928314743f887ef0db247cc4a084ea8d831b043f74ae789723c52559c5ff15652b962e48a4895c30d0c15782ab0b612b762dc85ae95b712fc27e865522ea14ac7ff85771af51f4e070844e8adb1f4c2fa414b8512052a273c65505a6138c273856d0fde0b8c2bb866495af10c41ff4ac78a062b72559c66523fa34ba552cd23090919ee1c18381178d028633d80a118f219ec5528c8095630c8c201475585a61d52201c46b0a3a100c9334aa58cf62a842ab86850caa316458281f505a611ac3aa4a27942613e45134aa39c36321a389c1f50e2520ce28688328cf706f433d4833906618fc54647139fe2296233dc0a10cf6300425e910317621c4c5518517156219645864aa398363244588846b0a221964902471398c6145c57c8659065a1c8233dc0a1154613d432a84bd220619ec55287130a262ac2389c4f50caa440c3ff925b0e26350c559471389ea195488187ff24b6163436387131fa62c6a552c4bd0cf613d455285130caa440c25e8ab18a56204465d4aa589ea1954881858d0d8e2b9c7e98a868cf71954881831b0cf62a945588bc914d52ac627a865506362f24295858d0ffe2b1c40886c724b607d424984950646055c8de830e954b144c27a86551722155c235872120e24804191815705a20c3a551cba7154631ca33dcb95175219ec5dd4aa38a2e2a6457e81f5153521de43b853a953732ec9328fca951b048c26883648beb155c2fa4a898c1e2ab2529c1f114a529fe342902494a73f2c6938d2e945f1a1c3428a96926307d44988d2e92671a1c3428c5e922b082c2d3486b8f3e17ca20ec3f9083919ee2358ec4897b29fc55244698caa3b52167c2ad1add059e1a0805b03f902860b380a1160a2fcc57886571a522cc43ff925b23f1091692d84ea832f12f4499924a82c7190453d40a1859e059c0b180a117e628bc0cb84690812440c33d81571662091233dd1030cb219ec6a08fa1186119ee88186590cf621ac3048c0714ea34141be84bd0f461e3c22d486b8ffe496c6828a5317d919ee881865918de2f4c8b784bd0cf6162a234d103059e059c0b18bf3032e196430087ff0b1a47cc92d86c71a86245428b86b5200e18347238c66859f059c0b180a117e628bc0cb910310d630945fc8c0305a62cc428984690cb20c6c90087210ffe154c191925b1a0a055c82682ce8813136417a840890d72cc488186590ffe47cc435866114f70bd44214a2f82c6065c0b38bf30bae174418d8b310cb2440c2958811145e29ec32c8a8d15122f545e48bf0951312f45444a8d98a22f246194a89889219642c686c70a561ec429c8a8906fa3ffc67d8a99145a18bc8d94a898a2e314253dcc4917d6294c6354a2f984221ae6148c0520a230722f8d0f714ed091632c858d0d8e0c6c56b824505a2421c171811303ce0fec19a86ab15b50e6e02a818e83e705441b740a1a20602840cb865902c6059c0f9839b0ac219845988bf30b1a1b1c2f8886b122b2a6c7e581ed145d21ae2b086610be219648818b310b1619f4614871387f244e22f8d103166217c432c852b0eb634845d345f18cb22cc42c5867d0a56204418d886b02ae0b3a1cdc1f32206065c0b38bf30be231446398b3108d2326c32c82d31a95091656b82450e260064017839b066917c632c91031662059c5f987ff0be214ac408831b14f6319c307855b0d6e17d4191822f04ce055c48a4a7b9aaa144c1fc900719762e3a48ac6590b1619f4295881110d6245416990591a122e8a48aca89185e2e5c61a8ce890d73554682851307f232ec5c342cf8cb21634363831b0a260b3c34f836f095e20b2167d20307f60b447b440a182c62cc40f986850ba2065c32c816702ee0be45f9858d0d8e0b3c1688915010a028455b91b3149102863428659166214ac4088a8d0cb21a142c686c7210e29ec5418a9910d611a40504a7b85c6196455181ed08d2144c9028a16922b1a1432c8b310b1619f448a8a7b18a1245632c86850b1619f42c686c70a5620442e88a8d122a3414551d1b31459)) (q (ReplayFast.packedGroup 6 0x43d632e90f4a1f733e474683b91ce533c62ca85d89607037c06e8e0c953b507c2d74a23988207c45114a51847e092a4f4ccf11f9527664f48b0303de29423bbc05b0eee0e7a4ddc9d913762a7287ac27103fd434e31682e2a167197432d85e0986f197432f8c37143607c45754f5f8d723d7a80dc607203509e63b881cb051609e2701c1cb041b0a2c1064a7f87fa01da12ec0df04b919a62ff8a7e8a53031429445f78946128473744ed89da0fe42fb862b1c0513b630083f909f213b2116c6690459421e169820b2366169c2f687389f2b0c948f38349045e3e52842c505210d414e32f83210f691dee16a877aa03707d46eb49f393e635ea7c8c24106253bfe77f83bd21651dbe00c876e9ecf07c46eb4e318c160fea0d5c1ab1c611f9610587e48bbf3d9c2ef8f049ecf3d9c10f821b21393d9e842822521a53b7e02f806100ca3b7a749c02f004e008400c831b054d3a3e28892529b5f142c0b74d578d561abc1404d4d80b20c02181c33305b20c0a692c46b1a49340612b80d92481334e28682fc976f45242cd90d4965b2edc1998b2c8da710d43694c8f8416422a625cc4b215644a410c90e29897312c113821d2195312e848822120fd308e6d78d20961f03cc2a84a298cae141429549ed8d7a13241b74925835e4a3c016812e8b7716ec4928a4693c328ec4f681f513c125460f681ef161d16ee4a88a390b7628fa4a8c5c30b92322a49ec04d2219249664985bf193124662e58c92905f20bc069490b80520e72480c5c912b923b60ed87da91cb3d9c2728f60852f0a5c36848df86da10b41d448cb806a01ca464c1af02190c1616c8304840b016c018838f04090b2e14882ca917b021c144824f253122e6026820303fa228e3058340910315842e883fa90cb077415292de86b70a8c68c921285e7018403182f285970d6c1654845855a085241fc1170a0a355a41dc5111451203e32c880e905312bc6ed4821884a113a102c05b0409205608987308f9f340493346318c622052269c6bd09a60dba3e0c4b5211247a23d7c06d17da312a381c06923de042401846c18b4616648b346b585161f3a2f5ca430ab3180450b454f9f22323c3028c22813b08fc050406f86da10b4032808903261c049c1806f262e4c9c1ff92af02ba02720c8c05f032114fe0f082128a7b023c045827b108914ee207854e86b300dc381435186b20d4435844a787c603bc2a19222892b037403a440384361f02000c00111110fde1c8860b1a9900061fb840302a212bc48791e90fde47cc3f8878d0002032c063852f094e125441f88ca894f032c063852f121e47a43f791f30fe249e40358067092a22f47e581e71cfe0ac461e8864892b01ac28b85eb0925100e1fb84af0196031c297890f123243d44468403237a23b2201c95109fa119c29d87b10f661e3437c8b5b095a442445c86c111c90fde06580c70a5e243c4a583f7080647a43f791f30a2e44e42494403a2de0fde487894b0d06000425380cb018e14bc03486b50a2e12c4414890b1f9e23b474788c9120213d41fb8323080614f43d886d9092a055c29f871b061a0c4441d864d0d5e057418788a28a7f0e4446f89250c0a49a2201c88d096223b403480670026008422383eb07222494430820303e242dc251901a87ef13d401b882100ce017424984031022205c07d87bd0db219fc8f18cd3088e037c1f883eb00e616e41bb83910dc2237c49283f70a7e156424d46b59296032c063852f121e01ac0348517105243ec829890109ea1ad2360c51709fa1ad629d87af23e60bb424944a7894e252a2f5d10b21c1129e74988291d1e032c063852f0d82129c480846b121e20a4341811305a6343439c91f324b6138c35a91e30bd624f2253c4a7121d1b06414890f00d6223444084b908d61b0487d44a780d601a425c91c321f6414c25386c0a37b133c46448e592a20324063806b06862392429cc3d10a545be25c890e900b1434402513980d601a487d82ed20a528c608b8d0c91df28c4186483f899e243c4778b5b022e06f441f47e585b20bba255c46709551b063f282ed0d8247a2885c06905da40e2884c117037a20ea87ac51712a143c691a853e95f713f425f8afaa11f39ec618924c99ab3c2c2d18f388f8300e466a87c0a1170b6419282eea1131fc43c688c4922f129447684b1122d2a362868a8c8beb17fc2fa4d638bfe358a5e0c60b17812d563418b549d3b196474e4d4b8d0a352a838c65326f909761e2803b00e5096e838868d04b6097487a50718a5614843ad925721e20d3a828c53916ae499a67bc65519ed413616182c101a5409627c8520a027079c117827a9fff2f8c13d42378a0608da7f8c0f326a13f1e26587309f5b140429d4fa58b9a290a7d1cc9d0c02309a691ccc31eb6348c7bd419789fa065a7d0d17b0952458a7ccc63f0c8204427b4c563071e0d025e5cbcb09fa140c5e24ef98c023b5627f8ae89d8b143409191ce978315940fc83fa867f067c19f4b7996f22f0273cd0d504363cd2004d32f001139de018816b23dd1cae28b872a96bf093c1a44b558d0e1a245af4b43871e11c417e4b4196822d5427c8b42968313d427f8b409cd718243018b909c7f1acc8504d47a20e351c844485190a244247d18257211538c60d8830e9c37386c8858fad04a6426270dce1b049e095c7d24e1b9f32) (q (ReplayFast.packedGroup 6 0x197432f837090430164094437186e20e8240fc40f1041085e32e865f0032085a2efc65b0cbe207c2ef84b109722bca2efc81f0cb6177c61b481f8cba196c40f8c37096a31ec0f88a36903f197432d865f096212e451147af943a12d451d46238946127c6ad45f79aa217dc73646198c3216642cd8e748c3337642cb8dc48bbf12d4583444f8dea113a29ec65b05ee38ea274c4d706dd137618981a904950d165f68c6285ff059c0ff406f9b3a01bc767821f1fc101be03782211d79024e2ef834501260bfc2ef834501263bda1cfcb53064a2e7a1a9c9e513aa27fa1a2c5df044e08a410e8f0885ff088477942c581da0956027807e84a70f0c8dd4235803200bc1cf401d8b72219c00e885f0b8624b2119c4ff0d0a2ba2108c5031e2907f623384b5090507ce08b908483c747a492c91e6830f142426389da82cb059446884f5119d059627c84ff11e5058e6118cba80e30fe4300886b09d101be111822b1fb10096320864b0b590076037894900e2030c06085b902c60074012884b0686023c04682bd04ce190435181f2804b0074038884d05b20c9401281e7109a35544244025818601c406082f9067600744268325016e0b34428853c803b007406080c5016e030c4178071002a009c1a18025195e0b140fe8092804b23ec038801d0182031405b80c3105e088c0b283430122023c046802520be431c86284e511320c94455402580e2007406080c5016e030c417822302ca0094046818720c612a48064187804a01c406180c10686088c00e80c5016e20bc17f90210952439a0b2c0c301820d0c047808d219243ac17f906482c7007406080c5016e030c41780710b72030c05b82cd0f5e217a038c0710182030c2dc808f011a248c0b186188127088c115822920f901be2dc886700de33fc0378093011e02342dc816500e232bc18983530c461904421892e82cb34540374093818602dc00a807f059a16e4204894880df0d142dc806f012605940c381e30186030405b801500fe0d0c013801503fa030c10880c508121dac49f888f10e2254c497886303da183c7fd41e38116023c3058838830f030c060807106750596049806f01860304047808d0b720d0c30c86230c8229ec497409380de030c01385b925be030c060808f011a20c430c408190b20204755824f1d5d020612882531ded01be1a2809101160204047808d0b72095426e8887103e24fc45d883d03c600944528893064a3bac78e8eb11e963c9c76e8233046208d406c842d06da064c07f806f030e4afc1fc92dd012605920f1c0c3011e023413381e30d5a21ba41ec345127e1a1445d80c3011e009c04685b9125e084444e88a1114a0af41338caf111e192c356831b10e20fec41e86031206079c27d8a609143224c192859b1e192276672859b199d221e1a284dd113624b4311c0c3018a188c0138211110e44e244dc0c50186187c7234893811e023478f88e51dd9221e2cd889290df002c42744dd89ba221a428c08b011e214226ec89d0b72228444d84dd016e005403f84d9029a489a26ec0c50186022c047869f0d460a0430f8e47129e0c9c047886f125a137449d48a18b72228444dc08f011a099c65786ad0d46226a44ec255116d226e05b8015004e01fc26c81fd1529221e12a888711750956045808f12460954305831d0501221e431865d0b720d1c44d88a5064a221a44dc01d0182031405b80c3105e2f7c047808d057a32bc17b864d0c8224f46254887868e007406080c5016e030c41785b910ce24bc17b8bb690cf02dc00e80c1018a030c417858f8c3e16c21a2c58f068920e618c82808b1f163c4a448318c8222ba0f1c5b1011e023415e81e31f65163e06280c30182007405b801500fe20bc26c88fb0b1e053441c458f8b7223ec05b801500fe134c418858e907319842dc840d0b1f152449688dd0122253c489893b23a223fa26ec60f222d0d1641c858f018603042dc889d1126166c48f892f126a249c2ff8557068a137453d834289bb221c3418caf1246219c45884dd11ed0d1606180c1068a226a449c0c3018a188465b42ff85fe224c19688a6996f030c013821101223c440478ee11e2e165c4934943996e3b5a44ec6410186009c10880c1011e023430c82bd1136249c4a1889d0b360ccc786489b804a030c0138211018a023c3118e0b1d5a3b842cd89350666226a770cf070bde3c5a756cf1d0bde3d52705c0c3004e08440488f4b1dc20bb47884831818a030c4184839929216e433080c5018620e44184923811e02344914caf811e023418c826692470c5c133486f90de24ec11888a090b33ab477a82571e31163e42c858f129123ee06280c10a61239617f8f488b1f0234776808f1e3e02447b080c5018603042dc86610b1e0bec35e861f0a5e3dac47288fa904b0b3413d458f8cc21654061808f004e02342dc92df0b66192c491858f1049248e061802725be3c3c00a910d011e3c7c10e8923263238aa491c08f1e3e073c0468eed01163acc06180c104a632bc14982f91c15216642c89230b7e217a47dc5ef11f544e67b585991e1d216642c80c3002a009c1088f0f043a44361018efca0db1a1430085070a55294e2ff8a529dcf3b9c2975033a066358a7b3c5c91ecd2bbe8368aef18ad371e30583971b8d442e14182d781ce4b4208ac2d7022a0b92884c5010a55) (ReplayFast.packedGroup 6 0x230c026853480c301840ea804d0406158445c41118c92044229ac1d52599018603088c28333128c8a441099036141c5fd4103939a18044d4406183aa340c09c83dd03aa0f7c03392df055a0a1c06880cd250e2c2c4328d25003a0eac02685831aa6304c2d681091ab6040c0a681431f3212340cc9125206e01848a74199810e022488c40618332018407085351f7210548b641039826391c1c8856b0b2a0eac64285310a6605346e981030b9f447c25190268207356c07088710f0a1e1c36b85e30b9e185425a818511d6239c0818c8e9ba745a46cec4a32079356e213842b084a46e2084c139021205246ad410987be3e64084814d1ab70f7494090351a2b4584251917296372ec458d8bbc8213349400e81d5009a019c0848d14813300f40bc80989a4b34940a68d27827240ea229c42b08a534961ee8d25029a459a692c4a3029a45f268acd530405340e02682029a0306942a84ce580a6080a4adc4ff12b532168f68c850962313a667cc790a2e32525a7c0bf017614ba47fc6590a0a045c72842bd91fe0af2551caa3190126565a789a90a02303a4c1c441251d200604788008e8702143a14137826e26544c14cc9a11a3e5c1289096961314745844cb7862e092a453c8a700fd1c4e38989ef03de07c452c49998a0e140c4cc46c1a30a1b048714cb1896a2bd2537c50714dd2a16542833c995f10d43e64a0b9416328a647c49f094240fa2d7c6410c9616ba24bc1f1092e16fc82d494992920d2a3cec3250f3a323a334c6550cd12cfe1968b3e993303ac006490b802a242a2e9c5d3109d3246624860117f532263008ae298f718045a4402d805a006c0944c7583ce213a631c013003e019c6314b538cc60bda55ecabd1306045c5a94137932a04da631c12902a9265619283331329186e0ca819320810446088861a969f13fc28389c0860b0c941824a539592280c5298bb895d32ba465d498193022d424bfc97f162d26064c08117157525fe4bf8117169d268e64f85ff192921364e38b0d187e268c649484b90962132630c10b0359316e199926698ab316c63a4c37823e04940184a5b8c0a296a449c1b111251dfe110877e984713f48054bed89f234923e9c42b0fa505fe282817e821b1424086488787a2221a53dc4cf14f50e8e35f83a284d309a493648cb81164c02294c0d711950306060852881d303a43ee4bdf8a123662401c65710052f5e18d8e76976f19648ba4adb8d0e2b6a5d4c6571e651f0e2ff87c2973f19842db49318c0624c22b6c5ff0ad92de62828faa96df2f5c28b8bd096af07fc10181d71aad2cce07287dc891b039424648d180ae49c2443c0390452221a154c2a90ff5040e0ce810290c7234443183bd076a0ebc7ac48d191a22ccc1e483c11ec52cce8cf83cf1ead234646891a0965b374c8b04b2b8a12132435e855096530aac10a49f389fe0e0c25f89f293b7133c4ed4b078a2e414237bc6f705dd2bce28b816295d32d5c7d64acf8ad61762566c6611c8e36440da884e950f17544344a7b824a0e4c1864a6f8caa1c82086c4c906c90416086810506c929961c5830094b7140c7fe4a378ca639921d1c661074522fe32e88be9447082c87248d191a246ea50ec5d522011176587845d0aa128568898fbb04a244aa505cc990c1e3272230c43d08c1282610c8d0093ff07b40f78b0c93cb18248844239810e08e24a9c865042a0b2e155824a839f073c16545858b0a176a4a7c4c90819252693582ee8e4b194c392494183e215ea49fc6fb122915ee32c85250b1a184436390d30af50b5616a8ba8925f16ac422471d8e3a24bc50a493d95a624d65668383159d24be504871d06fa282a38ec71d1411029e07280a6925b0c941998b8486b303ec1ac4625816e03040e345798a4218942bc49278c0a1804648474980a21d22491c51310ed1c3662d8c888b7b1c342de85c70b82322a2dec5bd192515f60f8857d05cd247e25f87fc9227196490449058c4a47fa2becd270af9240e02b804d02a923fe729824a91f7024421f8cc891ef30143028c6091e7145c62a48e598b2145c63948dd98fa144c64d48d190c60f147b2488f80d6223a467c60b062922ee2358940916f48cc87b48b185e2128493348af896a119c1c18503090122ae0d8852e8f6b0c6c345865f0f692256214819d0da11c36386889517dd229e05e92de911f075444748a58072089403a86e905771cdc15d489d90ca2c2c141459f8436072c01c888703ee167c374486b8b2a238a42ec29d1139126607684988eff0a2c21383b70b3621c43c2930726861dfa3a9c427075a1d4a29dcf8710d63e0c29d8f84832321740c848a1843e1252391c0dd00e5001639192cb0ee61b841d4800500ed227613282c89133037c0c841ad835a04ba29dc4a302a23e221b4c3690a750aee144824f0575224e21e8e5e911f0dcc658488781be01d2438c0e108a5126624c807e90df47b4523486b82763e12433c9050eba46ca431c8631eb60ee48d34863875a0ecc7b9485f8c0e181454348598456089485f4851965a0c945b7484d97660c945b4484b865a0ccc5954849865a2cb2421c84314b60ccc5374843865a0c94532482f96662de238bc3331651137618c84dc820f1974083407980f21c5a0c4c189105d20f67528e730b46375241cc05b074120c606b8d02905f0144094437180aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f062e187c118892fde5108a3513d63eac4ae47ad817a1eb22e0c5c1141a170c5f345c18b9a170451f4a05896a2812406c5cd1469190e4448fc685fb005c1cb8c370b723da432e801d06821924321863d05f91ee600e85b90f7220341a04bc387221c6a50dca1b17ee13f427f85c3141d286e50d8bc30a06170c6054b4d8722133c6314a1b9872170c50d49ab89722d324cbc4b5135525864b08609132d32e67d4828098c716e47b4801d068219242b28582986f00742dc833907f60e5c40641678c96059c1fd4c2f817e033c0e34c258c020fe47e04bf789fa13fc5fb4bd989722f625ebc17920f12f0e27e850314252dce79a822921412d7e32f864f0d320d925a9c4cf00f60e4c1f74a058972286a2b4ca050b922eca2b3c5690c92159c4448364967f09f46728280911b35341b242fd911a0bf2590c05b07d92bee30285071e292a16282897c94b71a0c93f434d8a2e12e41a649f3923227ca4ccc6ab0601134e2698999178527ce33387f124f22f8456a82d305c607c450649e78a3a2dba4ebc51302c524b64eb892d1641275e1928b3e933b195468e481589f22f12277c465102905f60be84ee933726742838bc6928b17c41b249299252141c2808bc49253266c27f8996922f02f43e3490f817a487a47dc1790e3123a6286836508e6063a20bc41711d210542078fb091d3455c20d8fb4882f3edc8b5841722b123468139019044a3b6a459c8b313cd0e6e2868365062211cc238833f0735231e745880e916707d44eb439b87360e72448c4f51d1d200625c8ad0815b02b413e46c583de246c15b87c50d8a3992000c00110010236000808c8223000408845838002160a446c00111a122260008c3690fb00045424861800223ea42dc00125e12036000880c840b000410242a780020a9a429c001209920d60008ff0903b00045eb47e180023092090c00102410b8600082e08f7300046a9479780023572366c0010d991d560008ccc8e3f000465c470580021f820bdc00102f5034e00080d28dab00048fb4031800200c22f8c00123d514d630088d889a714142818996894b296c6bd448383e215543aa444b8d062fc21a7c5f114190b360158241067d096e0788d8082db079c6ed40cba2c6437c2d1917e8193181403340c7884e1f3205cc1171bbd029610c8cd08027112c95f400180020714009406f84364072035c9ed099218fc3984069864a2d7c8f340138026231a033c6872049017629a90428027019c02e8145018e02e40e380131f8e21c431f80cb05ee134c1eb85311655004e474801300cf06fc00040218642182c617401f8c06352a009c16d08ea096c4a284d900d2004c41a81171111004e23a8013003e04a406480b9059a01ac033802110b6082c0378ebd0bae08941018fd080d3032405c82cd0026007c094806b00d2120c1a780a4890701a47f28fc909463f8a1a7c20b203a433c25190d084b724a49158b191289066630289f282db2d4c02e40a38c0a1554878405d80ba22cc43080a302da21f44878d370ff21b2c252806b00ce0d3c1588ddb03ce214a0b6c8c7018e02e4267816d0246071a051c0a3118e13545b988908147218446384d5037e05b408980a303321b540349031206e127c81c419980ce1e5c1f885b91c1104660cc902c80bb1c1402e888d0232243c23a88c709aa096a0c4c3250695046623384fd097e47a43f8878d0906231402287f70cfe14cc02e80c7017201a457d8541122e097437192ad038e05dc38f811b01f203ec7c781832021017646383ab0e0a22cc034806700ba0624089811918c6243c27e8155095e1ee443091e91cfe1fdc3fc867f0d9615041a5842901c20674146891700e61b8440e86d090c31c144a247b980d6019c6e887b10f7249e4365834f05622bec7e581e7187a2182631c11309aa05b248bc06900ce3b6c2548f3884b701a4756418991661c144638eaf0cae11d41d5806900ce007c0aa8c63031205dc0df890f122e13f479f8e351f72096c38c4eaf89aa377c4874b7391660324063832d06862dca756c1bf18c51b565b9806b0daa0bb4755c4a321bd2dce0348b73205a128c8a74ba99752428a382c705118d2dce03580691d55252e33082be8e0b032438285d51166031c1a1806b129624a442d832d16e51c1638288c69d571b5481f47058e0a000273bd0a320fe2ea62d190ac94bb14242a846478952415a317c2251e2518a629a9040873701641cd42cf8c961904323864d0b660b3c01242e597520b94314862f14b92cde2eb8391099a0dbc34f86a1166d39962df91de9857175c61585d71cbf0dbc31e83349ca714341884e0b81d6053c12a8310912f18f431f84cd112d364e2b281d507f52a2e25c84b515152c2620a870a93b3012c03f49bb93762762580c5ef224102360468d92927b24f4576837d15bd2bde5808b0915ed376648c8e3a97db2fb47db80e11f4d2fb606c80db224529c6538851d17d9246648c8b8f971e2f846e9c5cd147124665f78919148d094e1d88252914f46bc8e283ad23a901860ea804d00c2229a692cab7056e2efa30bc42b051e185a473c31904951bd615b8ab48137109420a844d0dea026a084c109135d21c6263850906211e1e89784a322591b5e1b386d68a6b14d425484a1231d14d68c884a323310186461853500c11b5e03284352611160e61b830c8a6b) (ReplayFast.packedGroup 6 0x15d68f68bb7132a107c09084d58ca6376c8f481e70fe2174c2fe84d50a55107e3318ca910ae107c2ba91031e290b8e88182e289831a145e484d4804b134c012445b88b625cc281897088b714142838ad8883b10744d68503134d1076282850717f1009620e845b2206009459884470ca60cd452a8ae312f2318c5034335a20604841c885b905c7194c2c68f1505a61b1c257833505c5116e01291031662116c4018af088b72cc432991030b1a1b1c78a845b096a26ba22dca31152243dc507441d898210740e28994883f1f04428441d804a116c25e84470ca6162c33b841d14aa2b8c4bc809518c6107a20ec025097a194c22d858d0d8e162c33b895b088e048478a91dd1f96044c20e83770aee21c43e0441d897a194c43d879f155e2a0c20e8a9890f7305c43d89c692b7116c4c444c188b6198c4c48ca9004a12f426084f30be625664ac8c168983116c3318ca9004a07fc58d82f7097a194c2c686cb12b613047ce8a4890f721ec55349898cc632a41698025097a07cc08485c9209e277a4adca6d1a422ada479c95d0b8627220f9cc3f03e6271a012c8f3038a00922f9c2d30ca61724521895d142e155c28385f292b3141c4e345f39a3617ca479c12111e6182c5a688f30b721eb49ab8957176d23ce47988578f82172425c8a3490a331e44e38c8d0a021a1442386f28fff12e458247c1897231e238aca0f0b8612d46224569960a12fc57844d58d0a312473f8b16804b0094090866309aa16ec3058b4c89ab009433185b90b7647c4305856903ce135419c45699aba376c50785c31392440c47f8c4489ab0ddc6ae81090f821c521cfc6f318161c520aecb51073e0c9c5924025824205741fb815d0cc60bdc090801d0b72133c01285090ace214419e856908aa115c267859516a645249688faf0ffe0f64663863f09a91ffe1d587ff1e6a452c29483fd11bd214622a845712b500960ae884708b6198c32f86530b72265401285690b1a1b2c1a58b1a8b5f172451a40258f5a4d5c34585af00492086079845e804b00942d88ae110ca239a0aec12112b2115422b85b902ba15843058e310682079c1bb895b02122d54329885710422fdc6588f9d1591208625a8c9089ab411c2d6415d8212211c22d89590242135442880a910424a040ae485182122144423845b0cc632a4090895908aa115c17b865312b60cf42b48bf70a42451c92b8577187e11f4686495b8b720b3c4ad93a90049256e18c801d0b722b8452880d282bb198c17b865302aa06e40d3812f11b6042c4ad833d0ad20dd48358b7302b9256e18c8a1892b316e43d6899f23da4d5c428895797824b7c2d848f3908e116c4ca86f290a3211c22d86f28aeb15d46ed45af8c9a19046b785ae909317c4414c4cf06ca133c532888889bb212442842cf8c720b3a012c0250b62219426e4815896a3f7a406c51d11e51ffe20383ee89c313845638aea8c872e541928b4a8b9b26242828503130d171e4ad8a130a02255a2b4c5cd0ad20c942e345cd9942172442545c793f217245b445c1a10226fa28fc9590a0a30da260d0f703da1b1c6c7858c88f312d4576445b8d061a145228932824304842e042fd88963c520b6ccb904f9048623c816d08b6198c00e85b9098214344f985610c162f0417e8e311ed2079c090882923e9130622d85b908f213045e0801d0ac2371c2f8860b1ed205b4321892902da11e426085b90ac238c40f3844b0ca6147c8fa455981ca0a0228fcfcb0d8e354c2c644c182da11fe33189f288f311fc0df847888ff05b4260847e88f305b44cd8478898344d440a8bd088ff05b4732844b15aa2b9c5ed44798ca605b4732844b0ffe496c23f8a7308f229e223fc16d15aa05b422586531cca163436390f7141911e65388a7482db12ec23f85b908f21584718816d23e911fe25d847f037e1302269c4d3135213e44db44d38a0e13ec60244c18b9a2cc468e8a1712ba141c379447f8b9a290c68e880d142e47d42ac84c320cd11e62e38dd288b72e3c2b0845b23ea11e45e78b8f08b616e48fa85611c62079c25a8dda88f316e471881e70b9a26646ed445b88b62f3c22d85cd1441116e25a91f5171e11e4732845b096a134c7474479971e16e46e891f509822e3c22dc5b90a3e47a43f8878d1bc211fc23c845a915b02846408bad154236045b1451f915a147c5aa48ada3d21fc43c692790ac21bcc2fe8341109e0ddc0f388ac9ba313046e884c11bb6079c42785fd103639fa747c44b0de53a2e31386f29ba32c5c4bc8a550d0a374273fcf151bc21a1408b89cc9ccb2fac3018a769c131ce43a2924c8c4f189c2404dd18c0614143794d818462078a108c685182e208c1084d7b864222fa5fbc6530a42242492b898105cd2ede8f88bf70b86311454289c893f728842e18c448213206c08449f199122c5a42bcb5510ae2c5c64486f290af2edc42b88c519212556342880282bb25544f8815d13f535766a685c30bd5354e5f58601178d353664b8601183934763428fa5089520364068bda866b079c19a46df89fe1b7c7f44ccd972618245364c6395c62c5c1fc8afc987317c4321445b88b612042818c048e2b1c54507c4b514412566507850712b130de28189568e2b1c544f549998982288238aca17149228842818714866b0cd419c864913312fde50d8bf69817170c63e84bf1889)) (q (ReplayFast.packedGroup 6 0x78e2f382f722d901e603c8995004a199c3fb867f0d0a3c5430089a9181e3eb42888c0480f3004407e80250ad611d40bb807903121a4434281e301422d2476a88ac83c700942b5847502ee01e40c486630c162d0436187b48313009433387f10db21a1478a8601181e301423591e30bce203a03cc9e90cce1fc493c8d0d00860b4c3f787450e9e3604192830503c61b6c17880ff039a07dc03c811c802300941958189002211e434285ff0e9a2bc423d87248023004440a81bf096a199c3f886851ace131a0c4c32b01fa009433387f10d0a08440c481f312ee2bb46708a2883e7199c3f886850bfe2bc4514897883130094331818903e61a4442641f38d0a00940c482d303e5062633387f124f234344f480430fde1d1416982f30ff21b2c95186850bfe155c4fa83870be607ac78a880f15f6045427d846d031235a426f83290e5a1de495785f515ae1fa2108c211161a08441958025094908460bb832b004a08441c3cab32066011c33387f1254627d42ab87ef0e8a49e434282d31a1a07ac407847705e611b4237876286570cac1c381bf0ae600943428959108e1c922b9c02506560e1c0df86850bfe00442b94387804a0e1c25780250246143418883770e9a1f02195c5cd065606fc586868512b2211c78a45cd8656142426580250cce1fc493c86850bfe155c81984ef06ee0c4409185738e4a11fe4bc84fb15f90cae012847f161a009423f8572825b0cac09682f08ae71a144118f15180231e223fc6670fe249e434285ff206615cc49185ff0d0a199c3f89279206615cc1bb87bd0e3611fa29ac50909961bcc18883df0e6113be68684ef101d0e1e33387f10a6a00444ba83868a6b194c6ba88c7112212e460443878d0a17fc39240fd870e00942f280fd0a6a0e1c01286030cce1fc42e684bb0cce1fcc3f8865311e619dc3b2906d09f62e223b2c98700ce262a33bc8f30d0a1ff2301c5090722276c6638113024a192434286670fe249e43b286030e4a343433b896c8ecb0e4446781e703f20b9c43a88488e63142470586f28b9b2afc4c2889116f503f607e8387004a199c3f892790b9a2b0c4c78a31173517362ff86850b9a1c92379c4cb0e62055423981b9025d03f629a8387004a142426580fd02260c441bb874d176103f633387f124f21a1432980fd1a1a17fc4b6852b0cef13ec56045e59592199c3f89279132628c45ce4535870e0094342898d11e61c921c3c1bf070e17945cc8b8b0d0a14d22f2c025070e1a142f288f30ffd17963428ef9170d0e1e01285e523c20e1c6c545e5975a23cc34286f309fe2e4a1c3c71b06ee1ef436c8d6317862e345d58d4317410dae342872481fb343456140118cce1fc493c8d0d13d2010c3f7874505a60bcc95186850ca617fc2ab89f50e9a07ac07e8a290fc60454448836b0022179425d838681fb010c33387f125461a14329855713ea1d340f587e301fa0dac3b08764841317c432688970482082474388e680d33f2c01280690db643dc33b406993ba01a44fb495583e23f2a491c97912462c1236dcfcb0db6086469d493187c21782252c4a515e111fe5718ba308fd12962528ae2924b087c88d49238a021ff248fc9d506a607bc5254909953e320c5404905804a315c62f81991805180e3018a6c91e718045c944778bfe47a43f7868505a611dc78a48c792ee41b456f45738e4a13cc2b948978be209046bc4233991208ca2b9cddb06ee15cc46348918cb241b204cc0db0131114e070845290f712e4448469b8bae225a0c7d2fb002e32cc34d86990d160124025818e90af19647af4851851628222bcc6550af11f3e34187ce900713d449147ff89fa247a274c6bd09d11e7e2e88acc8e2b1a34482470383623b9a038c4f900e113b627c84ec8da710fc492429985321b4a35cc6591fcd1ad68eb87028d1f087c35a46898d122422153d1d7054d19de1928a628be70b4c49845c38972265a2d7c9cf20b226fa28fc0590741138e012872488ef194c2ab874d08ee138a263cc3f1452271a20fc20f14310fce1cf89b509f2269a1cfc4fb0a0e300a171d0810b82141c6064211991a30fc1088b0c804b009428f82e30d0a211c1f98ed5083d00960129103098d0096090839f004a2f0c28f85b90bfa19dc42781e71bb627c2263c51f024200945e18bf30ca614ac3f891e90a3e04840128bc323d90e7e09080251786147c26386851aba286c1cf45758d3e1a8c13e451f837e0092119cb17160a08cc57144e7927227d449044d59aca2c5a263ca430b86325a20fca170b92305a1fbcc3f0b9228821f9c5af18f10b8e64685c9148500961fb82e3004a048433185b919520fcc1fb845b162e2bc4644895487ef134c331802505c604841fb8509038a16e41f98b1b05a6440c32988470be614ac51c87470eb61fc4838832d19290fce26381870722050c1f943f787ee27ec47981170e2a37821fbc10907ee15842dc841f220612d43298a21192216343638fcb21ee079c7188a90883f048426a83f787ee0b4c348868f03e6172428f43f787ee17245218a210d0a155c19a43f7987e25f44e34335896a119c27342e38ca626541718b170d0a322435c87ff23d10b8e4ca841f024215d41c883351aba16e417143358242265420f857507ee2cc419a45758aea2c144ca8b1719123e4c5784677992212fc6408601181d) (q (ReplayFast.packedGroup 6 0x46ac1da91a284a7229c12991a7076e4682260c3c1075e46fa25fcf5123220ee48cb44b5a21609f2252c4a518820df41c08c18894b0dfc1c08bfc88f7464c88a85ef233511e632a8eca88ef149c0c3917a88df20342888c6888c7203463f441d8c0e324a1f9c70d0a2231520c4c18910e50de61bc8fc484c70254131439f89ca3dc2108cd23198639241084387946a112450b438586021aac18a437b9e5a44f41dc913686f30f3c1dc8fc286570cac78541eb83d62faa19cc6bf129504567268114866b0cd42cc859b22d10cd686c859721c90cae86c83b921b90ca61948c1f1e02087c84c4329a1a218bc84143059e0242e41dc90b483130c1410f8188860b441c580912a85e73c4c87983b921f10bc68a8903905da4382171cb0b250e0d8a16ecfa1206d0b6e4f38b6f0a222f7212cc037006a14ea119cf211efa17bc7b742119986383a096cb2d025a377479e4209895245a20ccc6310d6d061e0c38198822b04548ad41fd8bda1e2a0fbc5d110d107ae7108bf08333321c28e88e4830f1444472412d9afa0eb479b41159e7e0ecc8b1406980d2141c27c896680d3258c27d8a7c8027130c64184630cd50046008801300d206fc1f940c992d2045c547401380262cc401291030e4901a6064801100262c5c01286670fe249e43fc86cb0fde1d143a7806914d643dc50040c98022004c05082e30022004c0648b17004a199c3f982d31c96044c3f892791f96079c05081150fee19fc0c3812d04b200945b0412d8bfa2a7c4b48b79151e04b473284c31211061e00880250cce1fc493c8b1700261c9451790f70d0e28aa08ac65314d62e44735806717490326012801300222c5c4f48211037e03244e2893318be13ec25e872481930b4c0128e4b0226199c3f892790ca6406c4b48a31151e3f1c54b8a2f08ca13ec3f185710e4901e633387f10fe61ef42bc4043811e022c68b4013804a199c3f8927900f2004458b8013083a010c5188c91004a07aa021c01100f22732009c01303fa009433387f124f2004458b8d0d022601e426585091f8e0c441bb8043030e0e5c01289e903ce199c16987ef0e8a24ec5f582090976201c5b84043804a199c3f887bd0fe6194c064839f108e009402187248193269c4e280c91369004e0128011162e199c3f89279022a07dc0098a311921004e08a801100f2009433387f1162e07dc348868d0026182c4f481e70f1a26fc4d684bf033107de009860b004a199c3f8927900222c5c686811313d2079c0968232822b01e40088025022a10740f5c4c10e4904560088c2103fa00940088b1713d2079c33387f124f2343408980130c1604b403c87f70cfe1fbc8f985af0a0e1c9408a8c80825b133c1c883150c920c3208ac4b91906112a021c5791265004e03c801103fa211c01286670fee19fc0098c0d097220ec60140138026141c2e04013804a199c3f9865300ce2c5c4da80250cce1fc493c81150e4a1fcc32980671a1a27a402187ef0e8a0b4c17987f90d961fdc33f87bd240e317c47c84b9025a0d2c7d6857903d61504194851506f2004a08dc62b090901e60df801105b601e408d8c0d09fa07dc3438c02823701e416d80110a06046c3468c8103ef182c01286670fe21e3425f8b1713d2079c0ccc46703ee231208dc2db0a0601e4008811b096a2c5c9038f148237140c305865d0ad6009433387f10f1a09340088663097e2c5c4f48f151d16079c340837706fa0c5419c844b0c9218f42b0853f05ee36ec71a83e107ce38bc2cf8cdc80f30b6c01286670fe21e340bb80110ca6066446b8c0d182a12d446a84fd08ce23141c2837b05ba1a342b78335023601e43f142dd962e303460a8adb1209066616d80250cce1fc43c6801105ba0664499884711b10b764578c7685b700441088c49178608ce61080251902342c43d8c6a8423004461081fd0022009433387ef23e61fcc3298aef0422019c51b8c6e84231814493905918ed07f60088bb883ef203c1bb85530629078e2ad860f122903f6599828480f30b7416d8760802303f403c8011004a07dc01286850ad212ec4008bc312ea078a07ec0fd004a199c3f8927903fa08443008c91146226a2108c0250d0a042439241fd804a004403c80fd03fa199c3f892791a1a044c34281870422134c39242118c0212ec5e341fd8cce1fc493c8d0d022627a40f3865303fa170c8368a3109722fd20fec4af03fa073c1c889db061a1aac6b041fd8cce1fcc3f886850ca6180483680670e4a13fc4d941cf897612e45e240fd81fa01e400881bf095e009433387f10e9e1a140fe8b3101421c9425a81cf1516395c4d541cf8cce1fc493c8d0d13d2010c16987ef0e8a1d3c3428653100a11945a08c650fc60c9418291e72116157436d80fb039d07f601284af23da199c3f8874f13d2079c30587f90d960c847ca92791a1a044c16987ef0e8a1a144028e531d8a0e5c1048b4118f61c920c4cf3b1e8a17bc78d407980f20094342818903fa116c0f141fd831201e408481fc831306fc0c441fd8d0a3c543008c91107e26a20c4c079004a1a140c484e103c73224392411b8f1a194c23381fd0fc60b7408d418997e6062203cc02500f2078c0fbc1bf03e7199c3f8865312f241b457141e3846601e600880250cce1fc493c86850cc634340898079099614240df84ef16860e9c0f184d31e29) (ReplayFast.packedGroup 6 0xe242ca8ace841b072c428821904191c562cc8221147d0d4e38a8353158607b453448a78d5e1aac3b4c283050a0a743b448a5a25e43a410f8f4e90f71a8c34f82c724de1b3414148758ba238c2439c60300211d3e3a788b290e30fcc3018cce8d2313e4348484d8cb239422d4c5bf0aaa16a241fc76f196920ee2688a8d0c7e0ba20e9c425081e074a2f6cc1b065a2e32037c06f107620fc10c8dcd0bd920fe77e84a31da520ee2478225043e37223f4ca91056e2e72037c7e90946405c0378ed88f0f1e1c814405d991e0172412cca11a09208e40690b1226608947a9480d901a3c9c1149092901f4a5453b480d844e08ac77d47c78f4e03d43e3480781a23462400c2211e591ffe43288e304f5157e2af8d768ffb0c34188863f0d420dba3f9c0bd27191fa62f690948fbb017c0328f388f8310dc21a91648f7b2a0c2248aa08f6b10f431047a5888616da3c8c5d105f51de651c82b7154d12d625a825b050903f638780fc871f0c041c788888acb182c2b281f906291d963248dc70be115662ac816c8b4b145c2d244cb8a12132c61c85f1071e0c022d2d0070c6216923b1c6570cb22bc23b0c6bd13411d3e0f881ef14991d1615b8a548e631cc497189de8e6307bc0fa89ea8e57060c1404127824e0e4c669438187022b62051c6550a06028a392c6830e55065e22481968e2f19545ac47158ad6247a386ce13162d1bde1208e9288d311a458b46f5805e37ba301c1bd00f117ce1eb83e1060111fe0ff81f280f315ac23f85c900f2285a23fc47f0dde079c4f4447f95c601e603c860308fe141c30286ef03ce194c2f9868314c1180e653847f80f2141c30286ef03ce180a03cc9010dde079c30286670fe21ef42bf837f06ee49e46eb8cf700f225bc23f89748de747cc3a288b089c30e4c18840718a3a01c203cc60508b628dc27080788ddf07cc008447f90e2044c23f46db84fe1f741f5469b8d362cda361c68306e91a463428c2487370c841cd417d89f605f2241c65909051a060a18e0a8cef037445245c7841631f22d7d01b13bd01c6235807083e700942e385af03e618247b38a488c13181461445c78b5e004c64a45af837a071433387f124f207cc00986090cee28dc2d785c68cef25542e046098d06004c4d287250026211a270c38315e907ce0f98b1e835706ac29741f38026198c6548609002607cc33b8b1719c2138457186670fe21ef46b1837717461c6c56a44e189c228da33bc1c103e519961998aba83e707cc58b46278bc238ea304c0131619180e38a87248be72b9464a45b597762a9a2d7ca371ece25d22c1c9e3147a3f4c4f745639652024a261c38714190e5e0f690908137036c04d439589762f621b5c78d0c050c0e24785ed1df90bf618a83df07f504261ca838d1039040e1eb83db0aa1004e00981bd0021004e0098109004a040c6248c9106d5040e01282fd0cce1fc493c8103146227c217ec2fd0026042431342fd8026042454289cd004a0daa034c117154a28c2009c39700260e4417e84af0c96009433387f124f219dc18186670fe249e487b8b3100d228bc392439785fa12bc009864b004a199c3f889eb24f20e4401285af0607233c32488ee85fb004c1c8801105fa0c7430588cf0c92158c2b28a7b0be60c0a17ec0250c9619943f885af24f22cc417e90f700d228bc3fe4303899e160a17ecb310d85073e34386851455004e009864b039e009433387f100261a0432584b90ddd004e00986090022192c34082fd132a3c543428c2085fb009433287f10d221d3c305831d0cc616d41cb84b5011e08bc1c78c2906062d2417088bb1809004e34084c30db61bcc27f801305f91bce3258681004a19943f886ef9382224464046db8c96130c3008c8100262faa340c64b0cef25d44f88627804a28dc58f44c38c4e283426180250cce189c50b87f70cfe320c50646278c9628d2304c64b0c12009431384c31252112c32987250cce25843f88a7713ca073a313c64b0cee182401286270cce1fc493c86da8c1300943258b310c121a0433b86ef00262a0a340c0250d0219dc7bb90f68d03192c34046ef8c962a8236dd0f715411a0632980250cca1fc434086c392ea34a43fe46818d1a2c144bc8a5513ca2b8a33bc0250c9616be2d785c7146e2922335d0a71e7e0894892464b838a0042313c4b90c4d18d649683a509b918be5f187cb04f518ae35782848c4f12ec5684609889624a43fe415582aa0684097447f9a1a11fa26dc3db09b5180e313852a8bff090425a45f99cf24282003cfbd233644548c990730f22001c8ca45f5844643422f3c5e7148d07960f2864e8187023c04580b7018620922f9c08f096907960f285f08bdf1eb43d345ed891e3c3c10c8f288bcf1bd45de45578aae1e8c3d286ef0c6a36a480985f88b4f169c51345c18b8228e22f2c21905dd044632581108b9b3ba462045c38c0a2fea051c383014517063028a168b5f277c3048a168b4f13d427f8a108b3f31e43028c0e8af315542d345738c0a1632260c4c1065a1c5a2b7c6050c0e299a2b4c503201d157612583430353092c0d4923e883b107455a437986f23ada29fc607154114560d0810489fb0ccc1968b2289df30bc39344e581a23a82263cc511c2e3122260cb65064a2eba237c0bd017e1882231c6b70dee204a1e3c46f08c5094e12983c70982)))) (q (q (ReplayFast.packedGroup 6 0x195c17243098d8e255208dc67902350c16341902a85e70bd450e4209a306082481e406f8b560ab466f405d80de0ca2011c05d0c51003e2f08dd8800b145c7518fe8800710d42d180050046003c0018a7f07510b8e856912b04ae3eea16ac1ff1b560af64f082bd12a2317452b42cb90c6019a15eca3b12a22aa2004c68b00fe02fc944800883d706c438f41cf8d7a353a0e3c661236d019e56a806717de1bbc0f389e900ce00945f741698cc2176a033ca0d02d22f8456a895524ae19545e3860500ce2f520b4cad5038e2fc40e78b3d066605a419e8e1d17060b6415e84d703d62f6c5f385170ba20b6c54d869f18e90af60e78b3d02d22e0c19e8bf106660b640e3914f0de61d64697416997e2073c59e8333038e1afc16d8be7141a05a436e881909260b520f5cbf1095e134426b8bcf17b6119c28b8493045a1f3c40985a11bd9073e0e38bf103d60ac415e8b83065a073c33091b7095e134426b8bcf1bca2f6a0e7c2b1057a2e0c56a8be7039e2fc428e8bd4839f2fc419682d3039d0af656a82d3038e2fc435f831706c6071416d832317b62f9c28b81cf839e08b20f5cad5038e0b2c35f82db057a07ac17142bd95aa0af453b81c705961afc16d8be7141a07b4105909111c641fa171cbf103ce3f2c39c91f31fd20b560e28bda857b071c16586bf05b60c5c16a82e3141a07ac2a482bc85b719843c842bd838e391c15e90e485ab182c0e3888117ce07ac2a4912b11c6288c50642cb95aa2fc45c1832d0eea36cc1a481e70eb649e41a7860b110207aa15ec20b17cd08b61778c3124cd07be0f68774839f082c50641c7838e2f9c5f88ad505a60bd45068b8304160cb44a441c7889619842e881c706de12bc0e7884f143e17f41bb84d109ae2f3c5e586fe839f15842e886610b66002c1568e46838f2b545f8869f0d7e1af44408b8317b6079c28b8a9a832b082c0b8d0f7056e08b20b4c3330fc9031601289e8816b127c2549054813b134404e80b50c4a03140b884510baa287434f86a10d461ff40a688e906ee0e4c3878849132a05a425a81d70ab105a65aa8527097a05a40c386550a4a18440ff833d032a210c41281ef123a3c0c115909a832b07fc857837506a505c605a852708e6027419f84d10c4a192423a8171073630bc48787270f560b5409d814d032a333c42584bf0579065648787ab185e1c9c387824d0a4e19540ca81e704f621945cf860d05e6061c0e384be832b30bc393870f0a4e061c48787ab032a32640e384bf1fe63d447df88fb20e9071e4968137098212dc7e78bd706f1065685d8fd721363e6c857905d216e03840418195051a0c240328427239105c605a8527013a18940ff833d02d205c43a7892d05b642ba0b8c62509a202d404e816905aa05340ff85270e62061c85e8f03077a42da0b4c33d058e149c667884b059a44c204ec0b5018a11cc326864902d2071c18c855f02ae067c0b7850d20d202740e780d1100e05c20e7c6490c7e17542d6417189a21894423863f016a11c432484650d020e743b7805b25be073c56e817105b6440c1828b7b157e22c45be417182e2320462c8557181d05c632a9103096e0ca42d3838702e1073e66782bd14720ca425b8c78813b1f845cf809d0595071e0b480b509a2193432480a1121e2e7c208855d0d461abc2288311091602d426886250d021164163852706ee071c0e78ccf06f60b363bc8bb0839f19540c381ff058e12f4293837b059a073c2d38387217649a44dd437ba27e3cbc1e79142859b0b343de8f75044a42ea166cdfd056e12dc5d641c788b207fc16384bd0a4e0b6c15e874f1136426c78190bb0456130a0b4c0c50c4a02d4268860d02d2071c238864d08a2175435187fd072617c49d48733083e286415382cd0141071e16d81c7057a0bce17982db060b058c5f842f388962dec5c28b7f0c0a1b7a15ecb8102c62f920e3c6550cb22b4a0b4c3ab05aa053405a84d10c4a165422c870910c616ac65e883f057a12dc1d582d50c4a134405a8459029a1c24431883f197a183432681690632157c13d8157045e071c6678c0918a613b463b41c789a202d41d5845905aa05344318377038d0b5626884730c7e0afc0aa86a10d0105a60a681ff137605a20e3c4d1016a0eac22c84710c1a18942ca8473275232ac09781c720d202841ce804f00b605543848cbd0b7216ac13d82bd045e01bc2b68a32857b05a41bd8379041a0bca0b4c3051dfe0f3c1da8efc816b031431285091b3202d4287863f09a21af415f89ed0f920ddc0dc8473027616e458c864d0c92191432f81690f4a201c272888f10ca0af413d84bd11660b541a98713101d0b5616a85830f8a15fc407c77910961e1a2c1c6cb0d8e203c7e585830e8a22ba16acacb05aa2eca459c163116502d631f8b190c922cac46380b501a210f480a48c796321dba16ac2d5166922ce5298bb0916313e42ab89411485155e1fc855723f522be77b9095077a4262456ca99056e28b244dc74f0afe1f143658b83101f203c5064625818a134431f86490ba216cc239864d0c8a197c1b787fd0d3e223c44040c5913603140b486250a122c6435e84c908b918963128ec520d21a8c228890a8f9303ac3e4485183f607e40184767a1e6128481146f199d21bc4115822321991bc679382211e190e2620d83ad0de21d9c98383670ea6) (ReplayFast.packedGroup 6 0x112c63b868504860594271444b8026079c25c80c51609090e25c8025160a27a40f380130b3d059600881c5132a090c0b243958976019a121c4b917e62f0c38d8aef06ee090c8244165932a061c5f984f3095e0e54402812308ca11c4239831109720ddc12180250ca60594225801303ce214458280a1104e2d8a225cc53240a3022224ce011e7908b61698a9b065a36dc10c822c82d32dd40b481ce81b31f5407080d91d6910e6169872f1a1910c63308afe874715544aa81f10b7e34c208dc11703e20b9c2be811b0e810bce61e80a283d3142c6bd40a383d2028c17983a31066291a179c2f30813291c1d1c9eb06d71bbc0f380c485e725740f489eb05a610c451a85010146196426883a3147e28b423585eb1a96290a0f4c431146a280c516851102c62922051c9eb086228845f980a3148e28148f48ddb0fe2079c50b8013147217041c1836a814710c45f98a2113d6196451a843914921a0c05182d308120bcc2eb8a3f1472119c25885170aaa1f8c5b640a38872028c51f85d50cc2280c52484d906de1a7c19689eb05a610c45f98a210cb228d423385170f9e2a6c39081e70ae2174c51c40a393d6280c2188a4908722fcc5108659146a028c51c85d708ce145c169832d15361c843e781e70bfa07a2051ca21149215ac4f58a03142e170405144399442019c2188a351492065c50b4431949227ac0e28a03145a06fc4ae84fb065a19642f58ea686f31af41bc40b1925e02c2217c8c30ffd065e1be8196883f158443a441b84a22c721b5c65706d510561ef862e80d314140344411822e399a177c37d00cd028e2ca82d3065a1a0c32a80a30a06244c295927f0e2a1d1c17743ff8ba2287a1e8c1e700250e6e6928a48872f045c61d43879fd619d4800437b9e4a19d479843798d7e13021b6ccf906bb39cc1d98e60825b04b403343498ba20d22172c11705c9078e30781e30c6239ea1a8c351085e10dc8dc4351a36a10c48e5433b9c7e42a219ac9251e690a5619a86c0807b00f414a432b84362ea2159c713147a2aac0f68b10850f082c4f54251963e1a0c571864b160a13fc4f884e2848700943a6423d8e8a27aa0fac6031619074e105803683433d1410f912a831b33547a240b78cb222da03cc079016e06345538a39161a07b44f4418d80f202dc398818d13d229520c6c0b700f206340d08ac90cce1fe43659294834302dc03c901a831b16bc4f54079816e3a740ff85b519520bdc0c686071fa617240fa80790d8e363c2c681bf0b4d063616382cd072e28e205bc2c70bce07fc15e82f72121026e2bd84688133422469b40659e2620047bd403f817a0a8c54e4037807e068486c809b21be127c87081d3006e482c86e4037a1b2026c86f803f00ca04e478583bd05523f6c01b80b721b6063406f90d700e61b8c99381a720c2026411e41d3a1b2026c86f849f21c2019401f80b721b610b4299854721ba0ed419d80b721b60aa47ed803701be074c03990d70dd617a42268415047b2ccc7cf409b827a00fa032c03f027a43640df90df093e149c870403fa1b2407c0328f0b007e407c86c84a90946438486f809b07561014195409b85523f6c01b80b721b64364216809b21ba037c65f8072831b02dc86d825d01be08f204dc545056500fe80f90d9013600fc86e84a921c210ec1a8403f816e436c86c8415081e3e7c86b8055166612340bb818d20c200fc06f8f0b00cb053c755403f8326111c1548fdb01f202dc86d90d9085a019404484a90946438486f81a5029e3c2c195803700e6090c01f86e0847b1bac2f4881e816f094404d823d21ba436412880b7084e094483d90d706ba3c2c12e86e501be017c04d84a921c21514296886120c20a1c042819326190d760a78251a60a09421a8c54708bd0cee09c8f0a86630f24033430b8892019a11ec4390a9a117a0e9c25d2516074a01fc193007e1b4411e828706620be419d90d4856710ec04d845e855304c480f814721be128c86c42758886034a136c2d31c123432134c43f02c1094687090d9093e437a121c3471e16037c0428db91b7a090c1a8835d21aa432c39a828d218622641a28c3d0b0e09a2121c05501361cec83f8ced04ea09b48658c3d117a430a072c3d100cd02de09e901e81370c2c12180b7017e026c05e8755219603ac785837b01ca20c2121c09b01e6437420a841b21b634cc86b40d587da019a04dc09b21b202ec05e80bf01e6437487087051f3e090c86d8387017602f405f87051f3e03c486580e5017602f405f80f321ba1c147cf80eb1e1610a41bd80d5089e1c2a121c0f321ba03c486580bb017a02fc3828f9f01d63c2c214836d082a090c58486ed0d9e14441ff4243817a0396126825704a241fc3fd90c2813703cc86e90e108520dec0728f9f01d603c478590cb006a0aa486d84150486026c1598756855303ac785803501e2432c1bc80f321ba10a41bd80d5073611343ab8783187a4c9c385824d04a20aa21cdc0f321ba02fc1c3c41b1826435a1bcd0e506f203c4865437981e643741bd84530f0a1b940758378861703947cf42439e1600d402f90cb010603cc86e842906f6035405e8415013611343ab824d04a21e0461e90c30e8622541219061061643521bdc0f301d60caa154c2a921850de62948f0a8163364c058434f835e482a1a4c66106dd0cfe2598dc285cb)) (q (ReplayFast.packedGroup 6 0xc6c7414065870a01920c0c3bd00cd020e041818089e3020c36b44038106100a24dc083093513b6041870089cf020c9c144e381061b4226fc08309bd130e22188aa897f45642c390a489732c143bd8b62831f230c0c7438f8eca0e3c1b2438187da053c1f4437f926a0dfc1c044b588d61c5a259c4d10059129e16d869f1101124e51881171ce1117e4568ba68873028440e43d1822e10e21cbc4d900590dee1bd8f2c870b0e1410f822b21f90e162fa9144860f0334097417f81d605fa11bc3b500cd05fe0bf9181046e053c8be42378942349a0bfd16704aa457c0bf9177046e097e1d78066846f129c8be417f84aa0cfc8af417d86c2340a044c86307d6019a043d1810b364592042c6570f11020e0418085068e0042042c083010a00943334085916a02140418603124102163f892791116020c1e88fca810705fc45a8083010a21b2041c0a3010607b44454083856e020c043825f02ea1d7c94a4085860e08dc4208907010a0224041817c860f0e5c48883850112021c22f87d70cfa124c18384b309f635ca259c089010e23d44dc850711990c1e47e860b128e1af422f87d70cfa1f64364865b02fe021404487e711d6142440483068927021404484f111f1117e2738939128e022404385fb1256111633085d109d10e5e1c280850112020c1cb890702fb11ac0be4397810a02243f6871124b61e8447e43898caa15ca1c2c237106d0c1e0428087113e0c1c45a423782fe06fc11b433f875a019a11bc0850112244445a894d11fa1e84289867d102e32ea081c10300d505fe0bf8947032f135c016417f9222251c0bf802d09a2238426c88c1120e065c466417f805a13445f987f509b20bd435f833f005a13441c286d90f6212bc0bf8a4111e105fe288846b005a13641c287a90d261e8c37c878f095e0214044808309ee05fc1bb8237125649d40de882a846f38e40338c23046e234a19fc3850f461be43c7887910fe11ac2888c23067e220c16d892a870b02248f1420d8b4608321b1c061006d0d869c48284867300c41708f9086571cc4553431f86560632050c6f701410bc66958d2d0d61013e188804f128909d60d2827480830e24020402d85ea00b2173c1d519c90b2e254904485531c24033429788b20b2a143c58116bd08461088066831f2194471827c831307b40f88aa68303018c14b4129850e2c4a064c20119822ca447340098302063c00440af8896074a016c02d015e1afc19c80c90146074c2258213042a0c7c00c802b01a204a40e28161030e3fba098c4b300cd03260c486bf244e0afc31f833916760c3418086af030e149c06480670bae112c0a180a302620494154836116ae0d5c17840c99676149c0c383ab01921164173836307920f047ba4363a3520f3c7ae42e7967611da0c4c02d0d7e0ce491387c90146082c01b88c311c6071429381872152449c1128f40822b0c741b18265196d03260a1830c805b0ce40e28c7d0d7e489c19c80af038a00b40c485d71936032428b84b71fda45ec5a789d90229032635f9227067202bc064802d0312175c64d82bf0c7a190431f838506460ccc1738b38870b124c5a38811179a49e46f4838485cf0c5c65b8363053a03c4164885d119d09ce279830117e5062605180c9031207c405782e70e7e184435f92270b7203240f88da90672325a0c4c339191500b60168377019202bc35f92270b720ce40c485d7155a39046454189838a0ce463e86bf244e0ce42ed8587005a03245568a3f00ce12dc0f690a6805b062413983970a3e06f4016439784e6062435f92270f9202a40aa427383121afc913831d0f920ce422581c50bae161c051827324920552139c527078e0aa20c4c6bf063a0ce40e280af057e18ec0c48445117d062605186bf244e0ce42ed83930a920e5c15f863b063a304c3e4844b038a02bc31f844506ca2d1429383c70552080c0eb827303110aa615490a904363d02222c4910a4e0f1c7f743978d7e489c19c81c5072d06260c48c96872f149c83d85db0a920f5c22242e3988e272c5f484670a0a12cc7ea42dd9d0a1c92064c339162502be19c80af01922c4a118c9cb022e311a0ecc397137903260de80af0672391419c80af188a02bc19c8b130cb2044c35f82bf0c7e02bc19c810d078e3074633846b240a325a057c6bf06720afc31f8113015e0d94357844b08d102be057817705ba1afc15f864106720324512820b006e080459488c30426238c2258cb700320c7455e87511526351c1188c4c81930b7435f82bf0c82489c19c80af02ee032401b820b1441032649782011652230c10988e3089632dc00c831d0ea20324307915305c60ccc52f40c9962e25fc064833303b102be16e86bf057e044c31f8339244e117c0de8469125e0804594821311c6112c00c80af063a1d441b28965135a183c50a4469806e082c051445f837a0b7435f82bf022618fc19c89b112be0d9410586af006e112e59488e306c50b760e2845f022e112c16e84b1037a270a16ec45f022e112c16e81bd12bd0b7619c820b006e085410980cd01a200ac297812f05b9117e58f844b838a1a0c35f922708ce112c08b845f0bae06f40518483138d117e033844b022e1afc91385b9037a27042d289cc889711d45f98b050962112c227c60f162d112e28b887684873b947bc84a91ec9059632588730972) (q (ReplayFast.packedGroup 6 0x1d4374873705720d1c03c406d8756005470c8dab07de39cc11280dd007201d437092c311be101c740403f81ea01b41f78595011e085c69c876b007d01b62ca806c81cf196c32e8cf919e203d467c8ce70006332c679801519ae023c32e86370c66196c0738cd11ada0abc0ce821904f106761d588df093e177c6758cf508ae06c442d40e78006332c00a865d0d52196c3528cdb10ca09f407382f681eb000c00a865d0cb6197c07a85e11c3236ac11281150e3a398208ac65d0cbe0e6207ac65d0cb6178467c408f811e03d467c83e1216503d604780f50b2a005431b8633022a06741d583d507c216cc7398ff51cc238641568367044a03743df86e125860ea446f84331d023a7c0dac09102f5067604790b302a238ea08ac08f0006197432d89311b55023e07a8595000604541d5808f199636ac6cb8da307ae011c24f8da701be1b8496188df1b36128c3698d3c81bf00543918d88811f045407a8191011e339c06f849f19e9037e2a385de811f04541d580f50b2a005401c819d1c0e39cc721822501ba0a3403a86e12596380c6e285ab1cea19dc06f8de71cde023c152817a833b03d408a8191002a06742ef8547093e385203bc3ab00ed067611280a283230eac2ca80151d3233cc7088e6d07ae00e411280dd1cb601d41b386e125864b2c1d484351d3616ac6e780b3839602ca08ac65d0cb604542f08e98822b019c32e865f022a339c1d7839919c50456033865d0cbe0f241de83991ca903d607a854d241e000c0368e9f1c9e067467c8dab0072005470c8225051a037474c8e73077a10cc0c840f5a41e000c22c87ad07561ed4036801519f238646d58e4f1d3e3a9406e822500720a3406fc19d086e0642036c65d0cb61762023c11519c6011c665400380da000a01fc6191079000e001803f03ce197432d865f19520bdc0de80250a9e31b462788ff059101be00a82230442335a001c06f075600fc06f80f507de000c0a08d5e828f005432e86a90d4a04f60ea886502572cfc0ff40039ce604ac00188c31ba9000e00a8e1909523a7c10f800305da3a943be8e4e825718dc3198ff5036a16ca07ac06f0cba196c1f085d901ea19740ff803f002a1aa4352812b03aa219459f412b825618dc319865b0b6e10f417b81c5036e14bc2fb857309463a5207ac65b007e01bc1f0865f027635646a886230a8e321206fc06f0cba339c67c83e111b633cc2518cc5093e1c1c67a406f80ce42cc07a403f807e388c036c05b0cba197c37a83a0807f005432e86370c66196c37a8dff19b600fc71d85e10bb20eac2ca8e2500da00dc2db868f085a260c714406d802a37fc06e806f195e38f201fc0151bfe009e11580a2802b00fc00a865d0cb6178400a802700da126467c40278c6e18cc01380df0b65009e09e80150cba196c2ee8e73004e10f4909413d80da0054033865d0cb604f42ee85bd19f20b147308e73075e3a640a98e3a827b037c7fa40e788fe0af2036c01500ce197432f90b3073201b4073835c822b00ec01c8d9481eb0db4073c0e70796339a073c3b1077e338a06fc015216500fe00a865d0cb62462013c0670cba197c74683ad0732398200ac03f002a023c013808b0fa233fa04cc65b081100fe01f921d054218e4354865b05ee387c12d824b002220ba01fc35f007e02ec04c8cda817704e41f38d491c4a128c7194099837a0d5c1af83ab0d4e197431c86a90d3a197c35280991b1a43d40ff88db022a2154689824d02e60bc438c81791ad502660e2835f007e0eac35386a90d3a196c32f86a50bbe38cc26d83e1028e04f47118e251c5a0bc46a48367084e037c07c84030f9a21ac01b403f8756026401f80ed01ea039c0e183f107da12bc05d865d0c6e18cc354865b0d4a14f42b6889d017f16cc2dd40bb86ee197c5f980e701ea03b405f80bb0cba196c1618571083a0af416a8ccb1a0e32b46cb8d9f189e16ec29484270b2a1b8496183a908da33ea01fc34d013200fc16a82c106d2074430f8ff486d3026416a82c10cb60da410a8ff5088607141f98e9e86d3026431b86330b66155a01fc34d01320eac32e86370c66196c2dd8ca90b2a16cc7fa803f087a110422181c507e639f47378e8911be1db43b985910dd60da46d380611642041a1b4c65d0cb6197c443836919ea39741ee8e950b9a07c4437403f8cb619742dd8ff5069a026401f82c10c3d0d362c080998c9619744398c7901320ddc32f865d10e620548f487f70cfe2fcc1c084470a81026632f865d10e620548f487f10f1a15f41a6865f0cba21cc40a91e90fe21e342be8bf301310d3632f865d10e6310c1a6860d1fea131a2bec65f17e6231461d42c98cb627420e8c65d0cb615f201fc65d0c6e18cc32d93e503a20b2416a803f0b751606403926f0cba18dc319865b01a600fc2bec5bb0aad15ce32e865b10e115c632e8d1110a607fa2b6d26f0cb60bdc32e81ff1b1a0d4c59782b3065a387a16ac65d0cb60b522abc65b0a92282c752454b8cb6106c0f880a28a1732343078c948637142c18d40af8b2a02ba18dc68b06350cee19d90ac8a8b2f4c58242e58a0a0b92296c2c7212114ae0a9817e8a4b120c34683a2848b1a1c122451f893e191a27fc517045913ee2a586b489ef08c458a408d8632243c617808d0abd0b8e87b875d252908c611882e2870b19c43398f7a8637) (ReplayFast.packedGroup 6 0x1ac204cc0030c9d024619e80230982137428888a8805300bc01484ca811f130425c40798a3a0e6a03bc07717620e5474b8c9480ef07d437781e7024227a2036c221014500560368015174d01d634186591f3900566398015037e061c0b1406f85a60cb46aa406d837a005202fc4b1160d011e196873c802b31cc57e801500da196419684d30d850056023801508be2e9c6398afd153207bc0514047808e017c03786bd18e101be0238c7111ee000c02f84d700de01b42fe88090a120d246198c7315fa26dc0518c67022e082c136406f802a2e9c0238c7111ee017c26b834915fa2d7416980a318ce0c94105894880db00545d3405f98e600545d38afd0146061c1164015802a31c4023c36b15f9005601684d715fa005402380b9136d011e2598c32802b12cc5f9839700ce2c144d984931875003e32a8605071248244ce92370dba18b42f240038006053434e86a5001e017c00a84af00061a9c32e86a90cb6197c0238e23037e02ec0a1841b1c760bc46df847d07ed003e02f800f0006197432d83df1fea16ec0a68e3a80bf000c02f92810cba196c859891900ce005432e865b0cbe398425d84a480bf003c03380150cba196c8598ff50b7a39cc1da8e8c808317a4276401580060534001814f1c65003e007814d0005003e00780411c7600546ff80030cba18dc319865b0b76028c2d9822700c23632023c0411c7600546ff80030cb6197c719886f0bbe08841b18d8c808302ec001400f801e000c0208e251c5a019c08a83ad1c4501060778460801f003c716804100ce011c1db8e24808f010432e865b0c4d01060018041017638ea020c0151bfe003c71685330006197432d804107ba3894711877f006e01846c68577004a324a020c0151bfe003c00e80030d4e1a7432d855101d609d4156803704421022007c0030cba18dc319865b001e0f9471d80bf0006003c1f28e3b07b2388c1f18e33002a37fc0308d8d044e01b2007c65d0cb6003a01fc3c100cd00e661f8033822e271a001c65b081200e401980030cba196c01f8041008e334466d806f19f2178402f837702a20faa02fc65d0dea197c41c8ce2808f197437a821f1b9616540238dc104ba1b8496187531b89011e32e865f1071010600a865d006600fc37a80390006197c7068cd71606010441c8e048083165400a80c71c0d00fe01f80411996087c6bf4041844a029201fc01519ae362410d8db4807300cc00a865d0cb617642dd8cf91c32375410f84088067005432e86a90cb61a9401985d90b76080467c8e19007200fc6d5827d044a277a01fc0150cba1aa435281d5025500e632e824d03fe005470c8dab049e37da019c65d0cb600e40ff80331996106c0c480a28067017c02380390066010401f40478006197432d83ab0bc243ea020c65b0cba01e40ff80410b5607cc16a404180ce196c32e807903fe18dc31985ad07b6028c1128da30cb6197c0e28c84807f197401c81ff0066017c2ca8003008216ac01f808f1cd1010687d80d4807f011c00a80031606165432e86370c66196c2d685e1075600fc73a8e631b5a1d4c1fe8074807f10ac05182251b2e1f346ca40398066017c2ca80030cba196c01c8cf90b56178467e803f00ee0f6c6658cf30a960594649403f99de0a3c1d58ce7084e0384652865119c60fac3a984f1095e1dc498385e30f0a185c30a87d308a6180420c851b105900e60198039014608940a38d96807300cc02f85950006005435486a5007e16ac74690fb00ce0fb403b82851b560dc401c807500823a0201fc5950006197431b86330cb616b42f0803f07d6023c213801500062c0c2ca81510f9a388a047c01516063a446578e58807f005435486a500ee00fa020c3fd282500ce02f8003002a1aa43528e191c1a381c019803f002a000c02f8e191c0e383401980911b1100ce00a865d0cb601dc08382e703fe38140198d0f049a010202fc0150cba1aa4352813d002a017c66b865b1b1208a4204407780b6041a02fc05f002a197435486a50146089c09e8cca80db15dc32e865b0cbe1eba02fc22b013100fe432827c800700fc00182ad26ad000e00185b90cba18dc319865b0b5a16ea01fc0030b72197431b86330cb602fa001c0f5075600fc1f08cf90006005470c8dab044a0374739808f00be150c44980c11d4a0a646ea82ab02f5017e1f08e731d3e12a46af81411c7500fe07a80030cb600fc21d845500be05941f985df1b4d017e01f843b01ea115421e865b2206197c5f9865d108e000c6d181911d363a541e38a0b15ee215c667403f81ea000c32e865b007e3a646d181910bb100fe07380f50756023c0018015007e01b41eb804700be037c05986e100ee36244508d7e80ef0eac00a80751b6a086c03b40b3802a4b0c96580f30166089406e80751c061ba415d8db081e700546c48d7f1b06087c71540b39c0e36d47028367043602ca02fc00301ea023c073803f00da0f5c023805f03ba4b8206fc0f30f2d017e1d580150d521a9413e805f0dc2037c048c65d0cb60af40f9807880eb089424a405f802a1aa4352827d05560f5c1d592c300ea017c6f18de7093e0d9c46f8df3075237ac0d8843501221b542618dfa80eb0eac6cb88df093e366c0da8da680bf017c00a81cd00ea381c70283670936128c07b81ad1a8901d61d5865d0cb6089406e8289049e))))) (q (q (q (ReplayFast.packedGroup 6 0x7141438ddf04a10a1e0b282050a662fcc05188690b7207dc1288c51187e1a0c14e41c582ca21a42dc81f7150e08140e28bf3037a094405182870d060a5c61f829d83e2170c2bd429782ca08140e28bf304a200b4257811708ce271c33d87c313990a1e0de8251040a314408b89d285070e6438e915884a305941cb816505ea09440fb819708b22c145e9916104ff06dc589425182ca065c58282f5040a0e641288bd308b24562128c20506fe24f2122c215006d08d60e8891c84570884589420589660592063c165042a031c3248e2683eb0b4c196806f043a252204cc165013238e20b8cb9d096227f20adc1650cc217446c840cd842a084c066815a827f059400592df094e08d2095d03d230612848bf40fd8d66449a05dcedb09463ce2059c0b301763d24198918e8177097c0fa8f4e8167462c7a38181230d026e79a914f0302452203ccf352142089488d4059909616fc412404b82ca1a8402c9227002a1424293836f0cc218f4320863f0a1a1abc355802d009601e434d834105062a5415487df1a3e00341028061027e11bc129809080f30b1c293868709e6094425e81ff00f2026c1cd8d870b1a1b1c7e5812b1621026e16384f30d5e11ac28e909b1b4a091439082cd02ae0c8c18780bb014501e6163909d00f2430202cc1650d4202cc34d8059005a10c42dc850d0a12243c61781ff097a0b1c00a86870a1213cc128862101360b34093909e80b3143428480590096122c0a68165005a30bc410808880b3059435080b30d36143428486af0d5600b415f863f00b212441ef815511b603f2059c16502e2143428486af0d5600b422c80b30096122c115827e8167059435082bf0c7e190431e822b016509fe044827f0142229a115c1650d561abc0b8802d00861434284822b050e0162115c6ab0c9211cc238848b10a20c520b8c1650b721424016822b0a4e05c45d680150a1214440da8165005a116414b91d282e30054284852702e2116414e830b0a2206d48e941718a122c1428486a102ca028c63c8aa10692171c0b8429d81462b8c1718a82852f0c2c5c9422b82ca00542868509005a08ac303853f10be15bc30289630a2606d4574422b82ca15ac0ff802d0b720054343850909e608ac3898459058e0e6c2bd8545212d08ae0b280150a12149c2b581ff005a16e434384f308b209442bd8b050a8a402205dc5bf09b9012e0b2804b00b2005428486af0d5600b411580fd02ca1abc34c802d11b6080c05d876f03aa075c12986610cda149c14b8d5724de0d6c0978090852f1d2c13f83f08457059435086ab0d5e01640168509045619041b782878b0e03f2115c16500b21a6c284822b09220a1c0a682a8850f0594336828680b3059418086af0d562cec1868d71005a01643a482830bde0d843ed82848507059434d845880b30a84186405182920aa2025c165005a223435586af00b20e4c186804b00ae014407a8283053a1e9c0444059911a142414b830d0096016214bc165111a1aac02d86af00aa0a0c07a829d005a487202cc059052d083e28e8014809f0d8402741a98c9a06a4107923e85770a3443042b9899e11c42f8888909c10abe79f915b03ea458a152c1b722c10a860a1808885330aa42c38088851b0334939424f822e093a144c2151879085e59f81d50ae9019e10b81e500ce3cf210bc2171e8509e613c8f3703e6455213cc33f03de3ce213bc2d3129109d6764900503ca3fe212ecfb720de05e47f5425380560b7c92381d7035205ba128c3531376275c159418783963ce2040ce1b0102072c664417d972618045dc417ba2b23cf40fa916082cb005420d865902fa1a140b2818707f213e42c5867d1d8605ea127c467090902c67bf839f1de102662dc86611b22391c2b082cf01621a5c34f84890131092e0da800484570e4422c4223929e0514035422183b2028a10bc1f322ed08461d5844c80e70eac039401187560042033c3b700cd07d61d9806683e70ee403341ef878a019a0f2c3bf00cd07861e6806683b70eec03341d98b8a019a0e8c5cb00cd07361e1806683970f3c03341c187a6019a0dbc3a500cd06d625b806681ef161c41f40298b0e03da00dc01b0051036615880d8835b0c642af40b5836a02d40d68400816b165c05a41b58a3e100425091c68363076458241ad8ece12842cc91c4833b0fa41298066832306447b6842d1ec5064621384251ec106261f782108023004426241878022309a0bec011193905ee0088ca282cb00447d141278a16322a062c86504262ca474940a197c6081c0be4077955a0adc5da401386662d9a008c0110026079c0628250804b23144d7401190e6323400880250cce1fc4331841b10e6271c4488c16802300440e0801108fe21cc646801510e631e44398077004a061c333801109ea37e4191817b16ce02840f98c1702ca080c3f5864d024e30fa0c3c873192905ee43986670fde47cc6678c5a82cb0c8445d40c39a22030a0b1c4fd0c85051e3db842d06a105061a593550eb104f603384d70a121a04431412b94b227bc56586c516290486033837d1851045602e80a2821b0274086410794aa045c54840f787ae4e5207ac6ab0c55000e0018bfe81e7000c0f240e78006223a06fc00311d9035600181e0818f000c6b740c1800609da05fc00306e502ee00181da8167000c90d40a58006) (ReplayFast.packedGroup 6 0x59208fc67502c9041617d816481ff0ba40b240fb857e059206bc01f14d902be00f8bac8143007c5df407b8cde0592031c67302c9017e264816480af059402b84cd00960d948008ff90946127c80188c91f99015e0b28057200a0e1c02f8ff903021f24764405f82ca00d402b9005070e3fdc198814d1d91015e2dc80351ff209d40ed81532001001600f816500c6017c02b84b10cae14cc5f9868300f6145c00284670a7218343d887b30f1a1be424084ab095a0bac37e85530b3a2b147238e271586175433d407b865a017e031853317e6017c5784067803e1c0a031cb0502ca019c26b86bd0692018c0df81bd0cae1a0c081845b19c20dd2033cb13037a195c5718b170d220052031c32d0205015e00f832d1739014e00f84e50a6101160f8870c806b00d40d3816500ce40d426c8d14806b05940338a1d006a45dc02288c3006e014c036912280a7059400f8067143a136401a8045118600dc174864122ee0b1c1ad826524de45e4189931d0b3213748a6404582ca019c01a9177143a42940518227043a02bc89140358146059401a90a500ce175c50e854922f2049c0f884d4806b059403385d71a221bd446d81ff00a60ce401881c903ae07548878045006a028a022c01f02ca019c2eb8d1111b61bd4029803103aa00dc03181d7221e07240ff8339049a41bc1ef915922c20d9c02b804509be1cb4149833d2299011602281431fd5015e07f80fb206a04cc7f54035803e0934033906f1e7a412c891926f04e24c747db914d01ae00d4149940d00e5014e0b2806709b245cc837807b00b6014c02b8f3d22b23edc12e8feb01ae0d62033c11f01424584082817b0b0e019a050c165023e02842688777029e04b208fc0a3020a112401b8165023e129c09088e3224504860b2801f0146047c2538121054a01da090c1650146047c25390a50562086411280371e7a08047ff411fa14a02840909123023e053c79e411f844a047a090c165214a028426881051e7a047c114844922ee00dc2ed829f027e05ea08fc165014213441414105829e02860b2801f020a19840e382bf0d3e1a8c08f8be301421da40b28105038e047c33082bf0d3e1a8c05090a5039e45cc0da89ba814302840ff411fa2e63cf40c09160820b45cc8b081811e7a2f8c8b981db03023cf412f91591f6e095400f917722b21f2c891846f0bb645e425f858704ae083401b8201082a0e6c5448aae81ef2fcc2578c87186a314409083551189035607b8c8708b2149c06a40f7836a321a06acc3523a6144400a409982ca007c268804b0632182c021838f003207e40f2401b8132048c00d81c50bb6483c0b2801f0146035426485090d7a340414c813b0a62034440381d881ab059400f84c903721014298829901a2201c144401b82ca007c04c81230bb6006c0df84c90a121af434580a314ba06e434080f70a6a0814092811f0c7e19040b78301035a11743e3839b01aa48e207bc165003e142426486bd0372041452e86810146051418880f7122e1f1c0ecc21500b9048e091810d190d048e0b284d10a66012c22c86810551044e0ec8c9a821b088c0b2409982ca00540518661021a27b4643852709a20dbc34f81b50a22476404c8286821b05a400a810d190e13d40b285d1108e0a5c089812323ba09fa14bc01f02ca012c1b2831108e20e7402a809c821b007c0b28661040a07dc0df810c84a300bc128428783a2325213fc02912f50946170824111cd092e00f831905c215720f2c3190bfd03560b284d10d36092c09a80d51e5a3ca42518ed881ab0594128818103ca45142c3866d01aa0ca2128c165226e070489d85870cda0354247424b82ca1a6c79291250302447a115c01f073614b20b4c4d102c904f615c8828805300a458f4103803e2b22014c029160a25d409e81030a8a1c341254029827a040c2a4870d02ca071411584c902d2006c01441c58a121a02014c22b038a00a413f91c6805300a413f8f6a8053007c1988181039647048d289170f8e00a40518215091d07168e681c523b505a60b284c90bb605a403591cd23b605240e2c1811f0104f64f88165020604f433085d113da13440e242058ec2059209ec16519c2198408184d1009607140e7813d122e07dc485876f0ace4b7c9ab85b683ef05145ef413d803e059433081cf027a04365998145021907164ba8b0508b215140da82dc8207007c5648165099a1a6c5798b050d7a07142878a5d02060594266804b028a073c5ba863f0be507161968ce1161a29bc571410382ca133402583110d7a040a0decc5115e2028c00f8b9d032f083c116411b803e2e74023c04712a9041e3f4801f82ca0bd400f40af91c600da016c1b70955007e0518165003e08140cb8bf304a200b425780af1fba30ea057c01f040a041c39c874123e619e45ad80af18a20c5c28b8c5b16a1041e00f8d0d04a1007e0b28107003e0c7408d81bd0d7e112c0e989c8820f094408b801f063a02be0b2811b040a311435f80ae803f0594102811b04a21afc083801f022e07dc18b844b03a6311200fc165032e07141028bf3037a094432c896b135e119c169801f139907de0b28205032e2fcc0de825113023504344410784a208140f68107037a25aa0e2c11b037a272208dc165037a09441028a8703ee21a42dc80a3038a065c5f98c3b138231e433d811a838b)) (q (ReplayFast.packedGroup 6 0x1c82045c04d001a04841ef820301161a7c351825d06c2038c00681210b72004c01b818100364b4404dc2bf00eb2fcc03a408b809a0034090820303ae0f7c045809b037e030435586af02d9030600683e5009a0f7c04d80fb0c76048410181d70dea03046808551028214c20c2c11905ba082c1a141198232453a0a0c50f0186006c068843f0496105c0b181410409026e07d863f04e6003409085b9002600dc0c0801b00eb211c03a408b80fa00360c0808b02fe0a5c2ed860b0019022e0c38035069206040c38035030a0e7c055825d0116176c0f480e90b0e16140098c3d050a0c640f2809a81170a5c1cf401383be2194100801304ae071c07d82e70ae9004e0ef820110ca022c00d82131652230c42280cd003215d4128827f03a6081c009917f073a429c8a7870d17c607c409082e0840f074c00d9169223e428c8a4870d044a07c479c82e102422f8a009c1d3003636743868013214201e40f8839b17c5004e16e836d093a0484292801283a7104c0e9420186660d1c46541df90ca10bc12b81c701f61a7c351889d042d074e1a1915280eb04a405181d303e201d20e9c6830252074c03ac07503b5074e23c89410aaa2c4a0c2c331055d01fe1a382068037006c03f82b50146238c01b80cb8416326a00dc1851c6e38d403f847704ba0a5c07d825711c60ccc09182d50bb60d4c0f4914f01962c5416e801b0461061603f8185069200d20c2c07f007e08dc0c382c522a901fe03f818184ae0a4c09280fb04ba05fa05ec23704be060401a911d25023c9203fcc9b00fe09fc07f869f0c7a02f41fd88c30a920a5205ec07f04fe1a8c34f80a3030a063c0e9407f88d201fc89280cd0b9d01fe11582ab01a2084c0178da103be230c156820101460d6c4738575085e033403f8121017a45a481e84a322fd02f60938b1f16ee268c24b407f803202f405185db02fe01fc2b281e90cd60dcc074803484570854234418d806e06840c685a31b0906160ff82b3045503866108c290c1e307206ec60d084a0fd40bf82b5224e038414780a301ba00dc1008215030a44441d28c9f126e05ec1978327056e139c98b823a81bb028c3068715043e46047a083df110a45742078c1c808305fc15a804101ba091c5a781f3057645c2123c549230503760bf82b50076010406e80a3048e09a401b8215074b0a34155915084d3168c10c816f19362a6c589424782fe0ad423b84a3048e05bc1968c9a848f168c01b824582fe0ad410a828d019a40e206ed12104d2449a020c03b093e11da01dc17f223e010401a82b50f5a1ed48b4803b22ce1c54122403b99b2459415a82470f5a1ed48b4828f0f820f941eb87dd1e72455406e851900750ad60928292848f1eb43da8aa322d100ee01d84e30dc201ca020c477008214dc2939164808305fc051911f01c2321c057890d056a0e9421485230082091a1d2cb05015e321c11680a282ff11dc1cf8459006a07840bf87c908ee116401a8237007e45521cfc47706e6116401a420781da081c5f1834c873b34fc461866a873704840934397990e12c46284395836e458a1c7c32d015d07ce1468b26830f07cc0c39162870f45a4359914883e708dc0f98f3e870b012c28a4331870a3ce41989154870b097c0c08f36811b079416483150f2e1e640d6872b01190d5e185816282bb09fc1ab82dd02ba12c48bf91630b2e45f205ac1e501690036075825d052e03ec3e4800d10150dfe1c2837f039608dc7a443859e9a46340c0919486ff3d3c0f9918e867f0dfc8c79195067e462a1bfc37f231a097c8c4437f807e08dc8c3437d88f6273210ec20d022e08721bdcc4b014502d601182dd016a22a21bcc25d161d0dd612e845886e7072c11b8f3886e3199458f4029805225e21b7cc35190d026e1a1809a82e31b6c13d401f803e05c202cc01f00b105f600f817c815b007c05640c3803e030a03bc01f00ed058e00f81628123007c048408f803e023a1b6c01f0c690c6e00f84fa82cb0c6c0b2408d803e02321b5c38502c90da6222816486cf0dec0b24363894e0592124c01f04910d7e218816486bb007c277435b803e0e6a1acc4e902c90d5e1bc816486ab0ffc0b24353803e2cba1a8c41f02c90d3600f887a813b059400f809c839f073c0b242cd803e0b321a4c01f0f8d0d1e00f88068687007c412433d803e17b2199c01f24dd06b600f81ac838f071c0b243299cbe0592192c83b02c90b6e16d8164863b007c6664043803e010a18bc01f0bdd0c5600f84e4861b007c2604301803e157217dc01f185d0bde00f890e84b7007c12d406b80d6059217ac69b02c90086010816485e330ac0b24137803e04da176c01f10f90bae3cf816485d32cac0b242e1803e212a16ec01f09b9057600f815c85ab007c1ad42c9803e2e5a163cc2d02c90b0e58c8164858312240b242bfa0d2059215ece4702c90ae67418164854b007c90e42a1952a059214ec45102c90a5e20681648527102c0b24289803e1c3a143c4d902c90a0e26b816484ff489c0b2427586de0592132c67102c9097635e816484af19840b24229899a0592111c01f1729087600f8990841b007c5ce4205803e2e4a0fcc01f1325079600f833c83b7007c5d841d9803e0d0a0eac01f158906e600f8ac282f7007c5dc416f803e2ed2099c5d102c904962ea81648247007c16341218bae) (q (ReplayFast.packedGroup 6 0x8b455b401b83fe0b3401581d11e09005e15b80a280170c2c102400180020a1c00540138d461a7c4328217053e2c2c056400b8036005c00980a3004a002c019815a804b00040b48c3b17e62c14257802518f1006e051801b002e004c22c802d000205a401a830b17e60004257854517f6009460b800b00670ab415e402d800205a45f984af02b6116401a830b182e15145fd80258cf62be44aa401fa6ae16c2005c3630016056a00bc001050e009400b801308b200d400f80371652238c46180c5014601e41ab830c804b053c000401f803e028c1058c1c803f0c2c2e380a2802f00040b48013002e006c00f82db0ac204cc0ad869f06820bdc09f401f8002053c00f8013002e028c00d828906ba0d1461e80350b0e09e200bc01317e6005c00d8025014606f400084af1fba00042578b05006600e433d84870f1647cc3ca8001095e416428b802d03a900e657981b880672c54588820b036e2d6c0fe85a8804b006c00b8013003e028c01b820b036213dc28b802515e60752012c22d0439007e00982f70429006e1438000802f000414380a30002004c00b807b003606f4586867b03a2457c2958f430eee42ac14482252251006e0008013002e01ec00d81d103e214ac855877706ba04b200dcbf3000212bc0de80331fb9005e0098bf3000212bc00b801b1fba06f200bc0a30026095c0828125002e006e582810315e62c7a00bc0390002004c5f984af037a19ec08b802506121e4a009c2830003000400b801b052e04840ff801307ca007c0c080a300560e7461e90a3019a128c468401b802e007c009800108ee006c09083e503fe028c01590a30946127c468834f215100ae4ff832a803711dc0c0801304fe03fc35186410036127c0158037007610ec033920b035606bc024403b803e060400080870076449a015c4770036127c2518244803703fc320827f0d461a7c0c08001003600ac01d803f042a084c594884512a60a346c98387232201648b3403f805600dc03691668057007c88f4017802e05fa00fc0010245005e00b80010246060400f802b036e00ee03b80a2805702f4892401fa2ca083c00d40178a8e004e0c080a3002605fc00980010246005c892839500ed005e01a8013046e00fc8aa8297002600d43e481868027000400d812300260a5c2dc812103fe028c10780170e62424403b84bd16d61eec8f98cbb0746040a009c0350002048c23b8013024209fc07f83f100761a7c31e82fd093e01842a48295014601dc29391268027004c051800103fe048c00d80170e6242a4848828d03e601dc10a8e76802f0b346db81da802700040ff84770a6e26ec24f90a2801b0dfc12a833e8003004c00680010082005c0678347025e028c61e83450242236a00bc04d0002004c0c0801f00ea0b5400b81d3006e17e418f82dc802f0604020800d00ea0ccc097801700560b5400f804d0026080c2988121008901d600f804d008200040068013030201f461e8345024201d446d83070c4101f62a481d280eb00dc19a818d05b9007e0268041034e0004055800d0302004c00d831923ae0c3c133864d0c820b7c085861d01f603fc0e7812f02aa1a840908477066604f406f8c3d0826007c1969152809b01040d38315059231840f2879706250106000801300821e6405180371a7e02ec10f85ce808301040c085488083000400980370302006c08c804100ea342402680ba80eb01d40678041002606040068049000210ec1f880890242149c18c80ab04ba03ec32088e7061e020c15c804b00f9020e009808a80eb004c0c0800d00920c648eb800100ea097414b80fb02421904473830f047e067c36a80d3011214c4041408b84d60bca041c37905d201f60548dae80eb01040098181006e0464000847701760584026c01b009a068410f80fc8083004c0c0800d009200dc000801b06660d1c07886cd11ce190407d825d08ee14bc05d804d01fe086c090833b04e20102026c413025501061a383330d9a239c32082df01f60d344818202800300340c0801300020ccc1a380ed06a61b3402081390092239c32082df01f603fc1a681211a0501260c28036808304e4020404580360a5416e8df5002901060008333068e14c407686cd06a6060416a801300821f2c07f80b50c82239a020c00d000209c4178804101fe16e4076804900fa006c0c08013006e026c16b4041800209c40c082d506660d4c00d83470a620cec07686cd0c82239c09581d3008a049a000c07504ba14cc006804d07ca0f7c090804101162fb407a827b1a0215440758001011e020c09c81188107023c01a800d002600dc00d80c110c2356c20b821101061e02060c013006e060400d823f03a60b7433282e103e22ea2047c31503d5020e19b80828117038c024807d837e4b4203ac00d009a04842dc8013006e060400d8075001a01341ef804b02860c42026c04100260dea020c08b01fe18f4020928101de22e40eb814080830604045827f0d4634d40ce8297006a11dc350804d03ce0034009807d028208bc0eb8203027a0e34020808f0a6e152414a8d4d0181010614b804104fe1a8c0c08013047e00542a4831b0a4e0a5446e80dd0411050614b803b08ee03fc320827f0d461a7c0c08013003605b42a48325052a2fcc6a6849f01820c4c473815715620052060c29717e6006c0ae81e51c3a) (ReplayFast.packedGroup 6 0x36006800500360b7400f800702d2009c02580150622200c00181b4803f006c00f82e105ea14cc0b480d4803f0dc416981630c0a15ac1b8800505ba01641a1801503e21a1c25a401b801a0c3402f8509003e0034186810d004e0034186801b000a017c1b68509062200d40df80170686176c074842f0b0e0d24181401b800a0034186805f070a142400085511a02006c29880d1054a00d41a185db042a0a6402e401b80be0aa401b806a801b0794000800d003600c4114804b004600ec188836507ae0b02011c22919b2008a018c00d08b2006e0f2805f0a8e0e14011400d83ca006c02f81c3006a00340018088803707940b483850a4e008a000c0010d42006c00fc003004e0c42000c3750d3e1a8c00b80430d4200ac00d82a9000201fc5f1804e80271d140814007800e113a008c4670fc5001e30780a3041605ec19682768007012c0138365002e0e4c239838b0722030c018800304b607740eb8039006a0452001c38b004e005402583650c7e005c1c984730722030c01880450392093401c803508ca11d41bb80050026001c34f82750b72000c0f2801f0a1e06942938531021e14cc0df80d108460d1c599821504f6079c0288edf0f0e028c008828f051643ba008c0d9108e001445280110f36138c01e857f007e064c0ac815f00823b7201ec9c7024e056483b401f80960d9431f80050072079434f82750b72005402880228007012c1b2869f0d5a005c23980c300620e9c0e4824d007200d43228475000a0be40648ee3054e225c0d4835300a6000c0bb8147008200f2009c0450096009c1b280170072193400a8391000a0f5c90782c100d61a8c00987ad06020242003c38b004e005402583650c7e005c1c984730722030c02283a7007200d432686490c8a119423a8377000a0134024801f0d460c64190827503ca2ccc0b985b90faa096403986e70b26014400380111572008a028c8470d0e0b7417081630caa37c427c9234803f211c0618687000a0ae4052818f04fa02342ac84390056079c00f82dd05c20dc402c82d30e2d013602588e301e60fc4137802b014901261c58027002a012c1b28017072611cc1c880c3074e00d4322800500921234599818b067206fc0d99053031e0bb4293802b0162007c02c82dc80930e2c013804b06ca18fc00b839308e60e440618031008a0e9c0e4824d007200d41b086a306320c8413a81e502e616e414d8edf03220124026805509460d9c06c805080ab3b5c76e8ed11d52250c0808eba80a308cc7778f210c3608e2026cec71d6605e4776404983ca04dc1be8f4909463b72022c0050a9100f60228ecd1d723cbc01e8f22808b3b7c022853b00ae3b0475d8ebf01b6066c0a54045808a128412140459dae3b6401e8ea880831f5412c80730dc21b8c3949327255a025c29d811d01f23e2c7c68291255d00fe00287bb0f8a47cc92d86cb09d613e41a5822301c21aea000c051000100ee09a8000807304ec00040378292000201ac14d000100ce0a98000805b0544000402b84ca0002014c11f0001006e0318000800b00040a28001000a049409980290ede242c08f801b00960d94015894480530004002811f0036012c0a283108037000400d8005024a0534099811f07320222013c1450001006e002812508b2000400d8145037e2f7c0748028803700040028133023e04940a68399122e101409d801b016606f401382ef0cf60cf2013c13123420b2c8d6400580020544002401b83460762002c25704ea0974002801b05f60bdc30f895704ae09d412e80050026006c17b82fb0b1d006e002825704ea1a8c34f8043037606cc00d8347054a507c15185b08037095c13a80050d3e006c1758012803700040a2800504ae09d4351869f008604ec00d8183013e04442d9401f8de2028a00dc25704ea1a8c002869f050221942d985610002095c13a86a3000a1a7c1408865050a0d840d98043029a0974101805b033a0fbc2d887f31069001600b8001029a00141f8825704ea09743d68001029a00141f7801f04ae09d434a82cf017e1a7c17592df00320e82002c25704ea097434a80050e4e1fcc21e80c70b61001612b800104ea0974091814d005a00140518107004e12c413a80a302461a5434f8065006600740e680e5044e006c7ad8f0102ce1f7c0734033800209d434a869f06d607bc42c91af0fbe347c17f80e6804f46c45824005824600b41ad8005037a46c425891d5004e3dca016c02d006645040e08f2a8067072c0f08f30805b3cb489e80e5228900ae02a809c805302747e340258506062200bc0a3002e005434381bf004a035c057810309ea0c7405b4025802e06fc051802500522a8458281ed0eea321a014c0170146009400a80290a2236dc55b4029802e028c0128015005214446db8b1e8053005c0518025002a13d434381ed016e1dd46034017814600ac014801705c600a432c81f9014243dc280868324ae0c742904017805200ac0518017015e43dc12e873f0c2200b414e82f502de246c0ed402d8002028c014802b002e43dc39f861302ea184405781f903da05a409180a7038a081418e81f70a0e02541bb8261084208d4117844703b60aa42c38080802f00ac00b80a3005207b487b87750e7e274c0ba8263185100ae0518a5501ae065c55b4025802e00940df8aa0804b005400b823d0a22)))) (q (q (ReplayFast.packedGroup 5 0x14589800713e2296a001c00f00060014008c0a30b7e006c589804702dd003e000800f0006028c0088257002a213c1aa83510d3e048c16382751b22483401992e110190056008825706b2028c00d8b0d03b6333c11640118002028c3b1800f00361a0c00a820d020605bc0bd82d324be156c0088746802b00043b1800f003600545788b170e1a2b8c644850314b5005600d80a303ea000a007c019001e0004011801b0d06028c0ed801502de0da41a88bf3005900560bd801b000e156c10280710029003e00080190006008c00d8683014625540e885bf0d8e05bc1618bf307120812001c00f0006008e0818019865a006a001c003001e004c1ac863d04ae006c5898103161a001c6d98e310479004e1ac825700362c4c0948007033215e2007c0a300260034009832300060d643208257001e239c064823f006a0a94049400f801e000c1ac82570506048c01a80010126084c00c802f07420622009c00f0006028c1ac8257002642c40f8802721da086489982d50045009e4228023824e4672009c35904ae1e6401a85631045003e000800304ba0a0c1948377054217f41ac8257001e06fc0de82e50045003e000820d06ee17f417281bf03f1000e000802701462fcc00d86830026000c196803115e22c345718383001d00c600d84ff0145000e00080a317e6006c341810303b6000c4a040138002028c5f9801b0d06004c081802d06a22f040b785490426082c0039104805b0c7405b80d68027000401380a30ec62fcc00d84ff162e27c40f1830516260d4400940278146006c582838f015e0b4c037886703e22a8463c83511546171c23140238146006c4e481e31399007600d8af30205006e58f9103000200745f9801b014632540f88609205d00760008c5106b2095c00d80a31936325423384828037000400d80230c16007412e8359054218ec31e81e70042228c0de83771f961d0433c89d30a0a093a00ecc870142007400b80b913a500760518023000a009c00b8113003a321c5e08213003612c401682b1006a0192016cbc10426028c64d820b00361e748688b770f320c5c0848380804f00040118c8717820014109801b18a2028c25880cb21f9008e0518ab703da301c61480011f961b1c04281bc803f028464d8195156d006e0008287050603da00bc00118a10036124832d1821000e102860503b500060008003005a009c1b24003805a012a000c003000218fc0b48274800700a4025801b001a007c00b80c3063204f400c82510482000c12981a90be6008a001c003057d008e164879902e1007e014804b003600142ed401b801a1a2c00080171af60262005c00b015d) (ReplayFast.packedGroup 4 0x440514013800e082c00940158bb6000a009c32d0029004600180130021005673d8463102618b449f4013963e04cc2dc81031626078c58b4011961a2c7c008800115e2000c014802b000e2c4c1af867b0b722b8c2818669162d004658f8b1700022bc40018ae3070616e46b187bb23e639ec081400f824a000a006c1210007003400d8103065a000c0078015160a0d6400982570021005600e800d8002000c00780a30036046c0068003001e028c00d8683008e02bc1ac825708ce120c0b7400d8036000c00780a30d06011c23384b10ad20812001cb31000200345f987630006079c00d86830a42495c7e58103047a0c12006c00303fe00342c4803500490036000800303fe0da446183590c7a048c3b181e700360d041bb800d037a206c233801500de08f45278304802b00040de810300d207e2006c0a302ca00d40f2800d0de1003e00181e70036003c00a80191619005605180030036182c5e081fb000a008c00a8103162604a419680070d6e118c409862d05a20b6437d8915157608843dc816b0359008e1ac863b004100560008bf30ec6000c0f3801b0d063f2c363858d002a05f200cc06f03b5003e000800f037a206c00a81f9022e000c0f3801500361a0c0be884c802b000c0f3806f0035003e00081bd1036006c3b18103065a)) (q (ReplayFast.packedGroup 3 0x740008007000600a4006820b041a165401180c90a9204c487f40238002082c10681f904920f4200ec0130141006e00b81db0027006c051801d0026274a00dc0010032028c00d8013000600a4305800d0b2a0c840c7820b0012008422c836f072e43e200fc4b121f1004e00185b90025007600880a3000206f408b820b146209b439c8c9f2206156c23386b88037006c00185b90026028a00dc0171929006600c80a30022000c2dc8595003d00660518011000e0b4c105908f000616e400c90870ab605ea00cc011000e0b4c105908f01ad005e0008019041a005c05185bf0025005e00b80198022028c23385248023) (q (ReplayFast.packedGroup 2 0x4cc005816f0002326c0df84111391002e00280030266001c0058c7d000a000c099800715e605ba005c005000604cc004c007193500160028014800300046224007802e004c0ed80010032001c1908013041a028c2ca8003001a182c014818f04160024010800b08b2007c05740078036028c00c80110026) (ReplayFast.packedGroup 1 0x2003c004800702de004400180a3008e322a001c00d0003004400380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33651 : (runProg 6 (evenMask 217) (s33651,get4 s33651 0) p33651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h109 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,Z7163,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5123 u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,(R (R Z5726 u102 102) u109 109),Z1894,Z1894⟩,⟨(R u62 Z2780 62),(R Z6496 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z194,(R (R Z4282 u90 90) u109 109),(R Z7494 u99 99),Z194⟩,⟨Z1126,(R (R Z5264 u102 102) u117 117),Z1126,Z1126⟩,⟨Z2157,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2157,Z2157⟩,⟨Z3124,Z6666,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z404 1),(R Z4642 u109 109),Z7630,(R u1 Z404 1)⟩,⟨Z1464,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1464,Z1464⟩,⟨(R u62 Z2364 62),Z6032,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z6802,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4976 u56 56) u120 120),(R Z7766 u28 28),(R u80 Z679 80)⟩,⟨Z1726,Z5592,Z1726,Z1726⟩,⟨Z2589,Z6352,Z2589,Z2589⟩,⟨Z3689,Z6883,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3967,Z7218,(R u65 Z26 65)⟩,⟨Z977,(R (R (R Z5154 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨Z1950,(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),Z1950,Z1950⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6536 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4412 u56 56) u120 120),(R Z7522 u28 28),Z294⟩,⟨(R u71 Z1163 71),(R (R Z5295 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2196 43),(R (R Z5871 u117 117) u127 127),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3202 126),Z6704,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z473,(R (R Z4683 u56 56) u120 120),(R Z7691 u28 28),Z473⟩,⟨(R u126 Z1546 126),Z5509,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2417,Z6104,Z2417,Z2417⟩,⟨Z3505,Z6825,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5004 u102 102) u109 109),(R Z7799 u99 99),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1763 u102 102),(R Z5626 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2629,Z6384,Z2629,Z2629⟩,⟨Z3735,(R Z6972 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4119 u127 127),Z7261,(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5186 u84 84) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6572,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4483 u109 109),Z7564,(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5344 u90 90) u109 109),Z1210,Z1210⟩,⟨Z2256,Z5956,Z2256,Z2256⟩,⟨(R u126 Z3306 126),Z6737,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4718 u117 117) u127 127),Z7725,(R u76 Z582 76)⟩,⟨(R Z1603 u127 127),(R (R Z5534 u102 102) u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6184,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3569,(R Z6845 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5039 u56 56) u120 120),(R Z7826 u99 99),(R u80 Z800 80)⟩,⟨Z1829,(R Z5652 u127 127),Z1829,Z1829⟩,⟨Z2674,Z6418,Z2674,Z2674⟩,⟨Z3780,(R Z7017 u99 99),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4182 u84 84),(R Z7322 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5227 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3046 121),Z6622,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4559 u109 109),(R Z7594 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2304,Z5996,Z2304,Z2304⟩,⟨Z3351,Z6758,Z3351,Z3351⟩⟩,⟨⟨Z618,Z4925,(R (R Z7749 u28 28) u99 99),Z618⟩,⟨(R u80 Z1652 80),(R Z5568 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z6863 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R Z5071 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1861,(R (R Z5695 u56 56) u120 120),Z1861,Z1861⟩,⟨(R (R Z2718 u84 84) u120 120),Z6460,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3833,Z7105,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,Z7168,(R u1 Z13 1)⟩,⟨Z917,(R Z5128 u84 84),Z917,Z917⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z5732 u102 102),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u62 Z2792 62),(R Z6508 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7502 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5269 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R Z5852 u127 127),Z2164,Z2164⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6678,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4648 u109 109) u127 127),Z7634,(R u65 Z424 65)⟩,⟨Z1476,(R (R Z5402 u90 90) u127 127),Z1476,Z1476⟩,⟨(R u126 Z2386 126),Z6048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z6807,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z689 80),Z4981,Z7771,(R u80 Z689 80)⟩,⟨Z1735,(R (R Z5600 u102 102) u109 109),Z1735,Z1735⟩,⟨Z2605,Z6358,Z2605,Z2605⟩,⟨Z3696,Z6897,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4074,Z7239,(R u65 Z30 65)⟩,⟨Z986,(R (R Z5167 u84 84) u109 109),Z986,Z986⟩,⟨(R u7 Z1986 7),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),(R Z6546 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4422,(R Z7528 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2207 43),Z5890,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3206 126),Z6714,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4698 u56 56) u120 120),(R Z7695 u28 28),(R Z491 u90 90)⟩,⟨(R u27 Z1558 27),Z5514,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6128,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3517,(R Z6832 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5009 u56 56) u102 102) u120 120),Z7809,(R u71 Z745 71)⟩,⟨Z1788,(R (R Z5631 u109 109) u127 127),Z1788,Z1788⟩,⟨(R Z2637 u59 59),Z6392,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3741,Z6983,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4128 u84 84) u90 90),(R Z7274 u99 99),(R u65 Z62 65)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2041,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6584,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4506,Z7575,(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2280,Z5968,Z2280,Z2280⟩,⟨Z3319,Z6743,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4724 u56 56) u120 120),(R (R Z7734 u28 28) u99 99),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5539 u56 56) u102 102) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2490 80),(R Z6194 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3575,(R Z6849 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z5048 u56 56) u120 120),(R Z7830 u99 99),Z811⟩,⟨Z1833,(R (R Z5662 u102 102) u127 127),Z1833,Z1833⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,⟨Z3787,Z7042,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4240 u117 117),Z7334,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5241,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6634 u99 99),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4578 u56 56) u120 120),Z7601,(R u71 Z364 71)⟩,⟨(R u27 Z1352 27),(R (R Z5374 u90 90) u109 109),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2316,(R Z6004 u99 99),Z2316,Z2316⟩,⟨Z3357,Z6763,Z3357,Z3357⟩⟩,⟨⟨Z625,(R Z4933 u117 117),(R (R Z7753 u28 28) u99 99),Z625⟩,⟨(R u1 Z1666 1),(R Z5576 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z6867 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z869,(R (R Z5081 u84 84) u90 90),Z869,Z869⟩,⟨(R Z1865 u99 99),(R Z5701 u127 127),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2729,(R Z6468 u99 99),Z2729,Z2729⟩,⟨Z3840,(R (R Z7130 u28 28) u99 99),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7178 u28 28),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5140 u84 84) u102 102) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1926,(R Z5736 u102 102),Z1926,Z1926⟩,⟨Z2837,Z6518,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4310 u90 90) u127 127),(R Z7512 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R (R Z5859 u117 117) u127 127),Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z6686,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z436,(R (R Z4663 u56 56) u120 120),(R Z7649 u28 28),Z436⟩,⟨Z1497,(R (R Z5407 u90 90) u127 127),Z1497,Z1497⟩,⟨(R u43 Z2402 43),Z6060,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3451,Z6812,Z3451,Z3451⟩⟩,⟨⟨Z705,Z4986,(R Z7779 u99 99),Z705⟩,⟨Z1752,(R (R Z5604 u102 102) u117 117),Z1752,Z1752⟩,⟨Z2611,(R Z6364 u28 28),Z2611,Z2611⟩,⟨Z3713,Z6918,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4102,(R (R Z7250 u28 28) u99 99),(R u65 Z34 65)⟩,⟨Z1032,(R Z5172 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u57 Z2948 57) u59 59),(R Z6552 u28 28),(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩⟩,⟨⟨(R u7 Z315 7),Z4452,Z7537,(R u7 Z315 7)⟩,⟨Z1182,(R Z5308 u117 117),Z1182,Z1182⟩,⟨(R u43 Z2243 43),Z5906,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3210 126),Z6722,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4706 u127 127),Z7702,(R u80 (R u76 Z573 76) 80)⟩,⟨(R u27 Z1564 27),(R (R Z5518 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6144 u99 99),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3524,Z6837,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R Z5020 u127 127),(R Z7818 u99 99),(R u71 Z751 71)⟩,⟨Z1821,(R (R Z5640 u56 56) u120 120),Z1821,Z1821⟩,⟨(R Z2662 u99 99),Z6402,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3759,(R Z6993 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4148 u84 84) u102 102),Z7284,(R u65 Z66 65)⟩,⟨Z1079,(R Z5201 u90 90),Z1079,Z1079⟩,⟨(R Z2054 u56 56),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2965,Z6596,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z332 71),(R Z4528 u102 102),Z7584,(R u71 Z332 71)⟩,⟨Z1235,(R Z5356 u90 90),Z1235,Z1235⟩,⟨(R u76 Z2284 76),Z5978,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3325,Z6748,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4730 u127 127),(R Z7738 u28 28),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u80 Z1635 80),(R (R Z5548 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2501,(R Z6206 u99 99),Z2501,Z2501⟩,⟨Z3593,Z6853,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5054 u56 56) u120 120),Z7841,(R u1 Z828 1)⟩,⟨Z1837,(R Z5680 u109 109),Z1837,Z1837⟩,⟨Z2694,Z6436,Z2694,Z2694⟩,⟨Z3803,Z7082,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4248,(R Z7359 u28 28),(R Z162 u12 12)⟩,⟨Z1114,(R Z5247 u102 102),Z1114,Z1114⟩,⟨(R u121 Z2117 121),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3115,(R Z6644 u99 99),Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4587 u127 127),(R Z7613 u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2321,Z6012,Z2321,Z2321⟩,⟨Z3375,Z6777,Z3375,Z3375⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4941 u90 90) u102 102),(R Z7758 u28 28),(R Z649 u109 109)⟩,⟨(R u65 Z1692 65),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2567,Z6264,Z2567,Z2567⟩,⟨Z3649,Z6872,Z3649,Z3649⟩⟩,⟨⟨Z879,(R Z5102 u84 84),Z879,Z879⟩,⟨(R Z1869 u99 99),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2738,Z6480,Z2738,Z2738⟩,⟨Z3859,Z7141,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R Z7205 u28 28),(R u65 Z22 65)⟩,⟨Z971,(R (R Z5146 u84 84) u102 102),Z971,Z971⟩,⟨Z1935,(R Z5741 u102 102),Z1935,Z1935⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6526,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4392 u109 109),Z7518,Z269⟩,⟨(R u7 Z1148 7),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R (R Z5866 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u126 Z3198 126),Z6694,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z460,Z4667,Z7674,Z460⟩,⟨(R u126 Z1535 126),(R (R Z5413 u90 90) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2408 43),Z6080,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3495,Z6818,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),Z4992,Z7791,(R u7 Z722 7)⟩,⟨(R Z1759 u102 102),Z5610,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2620,(R Z6376 u99 99),Z2620,Z2620⟩,⟨Z3722,Z6955,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4112 u56 56) u120 120),(R Z7254 u28 28),(R u1 Z38 1)⟩,⟨Z1046,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1046,Z1046⟩,⟨(R u71 Z2007 71),Z5769,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),(R Z6560 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4462,Z7557,(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5336 u90 90) u117 117),Z1203,Z1203⟩,⟨(R u43 Z2248 43),Z5930,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6728,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7715 u99 99),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1577,Z5527,Z1577,Z1577⟩,⟨(R Z2475 u64 64),Z6168,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3563,(R (R Z6841 u28 28) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5035 u109 109) u127 127),(R Z7822 u99 99),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1825,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2666,(R Z6410 u28 28),Z2666,Z2666⟩,⟨Z3764,(R Z6997 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4172 u84 84),Z7308,(R u65 Z70 65)⟩,⟨Z1089,(R (R Z5207 u90 90) u127 127),Z1089,Z1089⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6610,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4540 u102 102) u117 117),(R (R Z7590 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5363 u90 90) u102 102),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u76 Z2288 76),Z5988,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3331,Z6753,Z3331,Z3331⟩⟩,⟨⟨Z603,(R Z4911 u84 84),(R Z7743 u28 28),Z603⟩,⟨(R u80 Z1642 80),(R Z5561 u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2516 57),Z6218,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3614,Z6858,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R Z5066 u84 84),Z7849,(R u65 Z845 65)⟩,⟨Z1857,(R Z5689 u117 117),Z1857,Z1857⟩,⟨(R (R Z2714 u84 84) u120 120),Z6446,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3809,Z7096,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4267 u90 90),Z7392,(R Z166 u12 12)⟩,⟨Z1121,(R Z5257 u127 127),Z1121,Z1121⟩,⟨Z2143,(R (R Z5840 u56 56) u120 120),Z2143,Z2143⟩,⟨Z3119,Z6656,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4635 u109 109) u117 117),Z7623,(R u1 Z389 1)⟩,⟨Z1447,(R (R Z5391 u90 90) u109 109),Z1447,Z1447⟩,⟨(R u62 Z2356 62),Z6022,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6796 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z657,(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7762 u28 28),Z657⟩,⟨Z1718,(R Z5586 u127 127),Z1718,Z1718⟩,⟨Z2581,Z6280,Z2581,Z2581⟩,⟨Z3665,Z6878,Z3665,Z3665⟩⟩,⟨⟨Z897,(R (R Z5114 u84 84) u127 127),Z897,Z897⟩,⟨Z1879,(R (R Z5713 u102 102) u117 117),Z1879,Z1879⟩,⟨Z2744,Z6488,Z2744,Z2744⟩,⟨Z3864,(R Z7153 u99 99),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7164,(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1895,Z1895⟩,⟨(R u62 Z2781 62),Z6500,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4291 u90 90),Z7497,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1127,Z1127⟩,⟨Z2159,(R Z5848 u117 117),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6672,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4644 u109 109),Z7631,(R u1 Z405 1)⟩,⟨(R Z1469 u30 30),(R Z5397 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z6036,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,Z6803,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z680 80),(R Z4978 u127 127),(R Z7767 u28 28),(R u80 Z680 80)⟩,⟨Z1729,(R (R Z5595 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2596,Z6354,Z2596,Z2596⟩,⟨Z3690,Z6884,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4050 u84 84),(R Z7220 u99 99),(R u65 Z27 65)⟩,⟨Z980,(R Z5155 u84 84),Z980,Z980⟩,⟨Z1977,(R (R Z5748 u102 102) u117 117),Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6538 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4414,(R (R Z7524 u28 28) u99 99),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2198 43),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3203 126),Z6708,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4684 u56 56) u120 120),(R Z7692 u28 28),(R u76 Z479 76)⟩,⟨Z1553,(R Z5510 u102 102),Z1553,Z1553⟩,⟨(R u43 Z2420 43),Z6108,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3506,Z6826,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5005 u102 102),(R Z7801 u99 99),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1764 u102 102),(R Z5627 u109 109),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2632,Z6386,Z2632,Z2632⟩,⟨Z3737,Z6973,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4120 u127 127),Z7262,(R u1 Z43 1)⟩,⟨Z1070,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z5778 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6574 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R Z7568 u28 28),(R u71 Z325 71)⟩,⟨Z1222,(R Z5346 u90 90),Z1222,Z1222⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6738 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4720 u117 117) u127 127),Z7727,(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5535 u102 102),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2485,Z6188,Z2485,Z2485⟩,⟨Z3570,(R Z6846 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5041 u127 127),(R Z7827 u99 99),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1830,(R Z5653 u102 102),Z1830,Z1830⟩,⟨Z2675,Z6420,Z2675,Z2675⟩,⟨Z3782,(R Z7018 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4184 u84 84),(R Z7325 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5231 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5827 u109 109) u127 127),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3071,Z6626,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R Z7595 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2308,Z5998,Z2308,Z2308⟩,⟨Z3352,Z6759,Z3352,Z3352⟩⟩,⟨⟨Z620,(R Z4926 u102 102),(R (R Z7750 u28 28) u99 99),Z620⟩,⟨Z1654,(R (R Z5569 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u121 Z2541 121),Z6240,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z6864 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5072 u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1862,Z5696,Z1862,Z1862⟩,⟨Z2722,Z6462,Z2722,Z2722⟩,⟨Z3835,(R Z7121 u99 99),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,Z7170,(R u1 Z15 1)⟩,⟨(R u27 Z926 27),(R Z5132 u84 84),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5733 u102 102),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z2816 126),Z6512,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7503,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5270,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2167,(R (R Z5854 u56 56) u120 120),Z2167,Z2167⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6680,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4654,Z7639,(R u65 Z427 65)⟩,⟨Z1487,(R (R Z5404 u90 90) u117 117),Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z6052,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R Z6808 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z692 80),(R Z4983 u109 109),Z7772,(R u80 Z692 80)⟩,⟨Z1740,(R Z5601 u102 102),Z1740,Z1740⟩,⟨Z2607,Z6360,Z2607,Z2607⟩,⟨Z3707,Z6904,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4075,(R Z7241 u99 99),(R u65 Z31 65)⟩,⟨Z989,(R (R (R Z5168 u84 84) u109 109) u117 117),Z989,Z989⟩,⟨(R u7 Z1987 7),(R (R Z5752 u102 102) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z6548 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4440 u109 109),(R Z7529 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5302 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u43 Z2210 43) u59 59),Z5898,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨(R u126 Z3207 126),Z6717,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R (R Z4699 u56 56) u120 120),(R Z7696 u28 28),Z493⟩,⟨(R u27 Z1559 27),Z5515,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6130 u28 28),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3519,Z6834,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),Z5014,Z7810,(R u71 Z746 71)⟩,⟨Z1818,Z5632,Z1818,Z1818⟩,⟨Z2646,Z6394,Z2646,Z2646⟩,⟨Z3754,Z6987,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4136 u84 84),(R Z7276 u99 99),(R u65 Z63 65)⟩,⟨(R Z1075 u117 117),(R Z5195 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2045,(R Z5784 u117 117),Z2045,Z2045⟩,⟨(R u121 Z2962 121),Z6588,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4510 u127 127),(R Z7578 u28 28),(R u71 Z329 71)⟩,⟨(R Z1232 u120 120),(R (R Z5351 u90 90) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2281 76),Z5974,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3321,Z6744,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7735 u28 28),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5541 u102 102) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2493 80),(R Z6196 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3579,Z6850,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z5050 u127 127),(R Z7831 u99 99),(R u1 Z814 1)⟩,⟨Z1834,Z5665,Z1834,Z1834⟩,⟨Z2682,Z6430,Z2682,Z2682⟩,⟨Z3789,Z7045,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4241 u56 56) u120 120),(R Z7353 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z5243 u117 117),Z1109,Z1109⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6636 u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4579 u56 56) u120 120),Z7602,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u27 Z1353 27),(R Z5375 u90 90),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2318,Z6006,Z2318,Z2318⟩,⟨Z3359,Z6770,Z3359,Z3359⟩⟩,⟨⟨Z631,(R (R Z4934 u56 56) u120 120),(R Z7754 u28 28),Z631⟩,⟨(R u1 Z1668 1),(R Z5577 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z6254 u28 28),Z2560,Z2560⟩,⟨Z3642,(R Z6868 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z873,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z873,Z873⟩,⟨(R Z1866 u99 99),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2731,Z6470,Z2731,Z2731⟩,⟨Z3841,(R Z7132 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7202,(R u65 Z19 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5141 u84 84) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1927,(R (R Z5737 u102 102) u127 127),Z1927,Z1927⟩,⟨Z2839,Z6520,Z2839,Z2839⟩⟩,⟨⟨Z265,Z4372,Z7513,Z265⟩,⟨(R u7 Z1143 7),(R Z5276 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,(R (R Z5860 u56 56) u120 120),Z2183,Z2183⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6688,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4664 u56 56) u120 120),(R Z7651 u28 28),Z440⟩,⟨Z1498,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1498,Z1498⟩,⟨Z2404,(R Z6062 u28 28),Z2404,Z2404⟩,⟨Z3458,Z6814,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4988 u56 56) u120 120),Z7783,(R u7 Z716 7)⟩,⟨Z1753,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1753,Z1753⟩,⟨Z2612,Z6368,Z2612,Z2612⟩,⟨Z3715,(R Z6922 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z4108 u117 117),(R Z7251 u28 28),Z35⟩,⟨Z1038,(R (R Z5174 u84 84) u117 117),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R Z6554 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4458 u56 56) u120 120),(R Z7547 u99 99),(R u7 Z316 7)⟩,⟨Z1183,(R (R Z5309 u117 117) u127 127),Z1183,Z1183⟩,⟨(R u43 Z2244 43),(R Z5914 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3231,(R Z6724 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z574 76),(R Z4707 u127 127),Z7703,(R u76 Z574 76)⟩,⟨(R u27 Z1566 27),Z5519,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2454,Z6148,Z2454,Z2454⟩,⟨Z3531,Z6838,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5029 u109 109),(R Z7819 u99 99),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1822,(R Z5642 u127 127),Z1822,Z1822⟩,⟨(R Z2663 u99 99),Z6404,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3760,(R (R Z6994 u28 28) u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u84 84),Z7287,(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5204 u90 90) u117 117),Z1082,Z1082⟩,⟨(R Z2055 u56 56),(R Z5817 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6600,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4531 u102 102),Z7586,(R u71 Z333 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5357 u90 90),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2285,Z5980,Z2285,Z2285⟩,⟨Z3326,Z6750,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z592 76),(R Z4732 u127 127),(R Z7740 u28 28),(R u76 Z592 76)⟩,⟨Z1637,(R Z5550 u127 127),Z1637,Z1637⟩,⟨Z2507,(R Z6208 u99 99),Z2507,Z2507⟩,⟨Z3596,Z6854,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5055 u56 56) u120 120) u127 127),Z7843,(R u1 Z830 1)⟩,⟨Z1838,(R (R Z5683 u109 109) u117 117),Z1838,Z1838⟩,⟨Z2695,Z6440,Z2695,Z2695⟩,⟨Z3805,(R Z7088 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4252 u127 127),Z7366,(R Z163 u12 12)⟩,⟨Z1115,(R Z5250 u109 109),Z1115,Z1115⟩,⟨(R u121 Z2119 121),(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3116,(R Z6646 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4624 u109 109),(R Z7614 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z5380 u90 90),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨Z3378,Z6793,Z3378,Z3378⟩⟩,⟨⟨(R Z650 u109 109),(R Z4942 u90 90),(R Z7759 u28 28),(R Z650 u109 109)⟩,⟨(R u65 Z1694 65),(R Z5582 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,(R Z6268 u99 99),Z2570,Z2570⟩,⟨Z3651,Z6874,Z3651,Z3651⟩⟩,⟨⟨Z881,(R (R Z5107 u84 84) u109 109),Z881,Z881⟩,⟨Z1870,(R (R Z5709 u102 102) u109 109),Z1870,Z1870⟩,⟨Z2740,Z6482,Z2740,Z2740⟩,⟨Z3860,Z7142,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3903 u84 84),Z7212,(R u65 Z23 65)⟩,⟨Z973,(R Z5150 u84 84),Z973,Z973⟩,⟨Z1937,(R (R Z5742 u102 102) u127 127),Z1937,Z1937⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6532,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,Z4404,Z7519,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5291 u109 109) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2188,Z2188⟩,⟨(R u126 Z3199 126),Z6698,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4670 u127 127),(R Z7688 u28 28),(R Z461 u12 12)⟩,⟨(R u126 Z1536 126),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2411,Z6084,Z2411,Z2411⟩,⟨Z3498,(R Z6819 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z4995,Z7793,(R u7 Z723 7)⟩,⟨(R Z1760 u102 102),Z5611,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2623,Z6378,Z2623,Z2623⟩,⟨Z3725,Z6956,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R Z7255 u28 28),(R u1 Z39 1)⟩,⟨Z1047,(R Z5181 u84 84),Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),(R Z6562 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4464,Z7558,(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u43 Z2250 43),Z5934,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3237 u59 59),Z6731,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7716 u99 99),(R u80 (R u76 Z578 76) 80)⟩,⟨(R Z1600 u91 91),(R Z5528 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6172,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3564,(R Z6842 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z5036,(R Z7823 u99 99),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1826,(R (R Z5649 u117 117) u127 127),Z1826,Z1826⟩,⟨Z2668,(R Z6411 u28 28),Z2668,Z2668⟩,⟨Z3775,(R Z7000 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7309,(R u65 Z71 65)⟩,⟨Z1092,Z5222,Z1092,Z1092⟩,⟨(R Z2078 u102 102),(R Z5821 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6614,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4542 u56 56) u102 102) u120 120),(R Z7591 u28 28),(R u7 Z338 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R (R Z5365 u90 90) u102 102) u109 109),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2289 u107 107),(R Z5990 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3333,(R Z6754 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z606,(R Z4914 u84 84),(R Z7744 u28 28),Z606⟩,⟨(R u80 Z1644 80),(R (R Z5562 u109 109) u117 117),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2518 57),Z6222,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z6859,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R Z5068 u84 84),Z7851,(R u65 Z847 65)⟩,⟨Z1858,(R (R Z5690 u56 56) u120 120),Z1858,Z1858⟩,⟨(R (R Z2715 u84 84) u120 120),Z6448,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3823,(R Z7097 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4272 u90 90) u102 102),Z7489,(R u76 Z182 76)⟩,⟨Z1123,(R Z5258 u102 102),Z1123,Z1123⟩,⟨Z2147,Z5841,Z2147,Z2147⟩,⟨Z3120,Z6660,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4636 u109 109) u117 117),Z7627,(R u1 Z392 1)⟩,⟨Z1458,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1458,Z1458⟩,⟨(R u62 Z2358 62),Z6024,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z6797,Z3385,Z3385⟩⟩,⟨⟨Z661,(R (R Z4951 u90 90) u127 127),(R Z7763 u28 28),Z661⟩,⟨Z1720,(R Z5587 u102 102),Z1720,Z1720⟩,⟨Z2582,Z6284,Z2582,Z2582⟩,⟨Z3670,Z6879,Z3670,Z3670⟩⟩,⟨⟨Z909,(R (R Z5119 u84 84) u109 109),Z909,Z909⟩,⟨Z1885,(R (R (R Z5714 u56 56) u102 102) u120 120),Z1885,Z1885⟩,⟨Z2745,Z6490,Z2745,Z2745⟩,⟨Z3866,(R Z7154 u99 99),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,Z7165,(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R Z5126 u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R (R (R (R Z5729 u56 56) u102 102) u109 109) u120 120),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6502,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4294 u90 90),Z7499,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5266 u102 102),Z1128,Z1128⟩,⟨Z2161,(R (R Z5850 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6673,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4646 u109 109) u127 127),Z7632,(R u65 Z415 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5400 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2367 62),Z6040,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z6804,Z3415,Z3415⟩⟩,⟨⟨(R u80 Z681 80),Z4979,(R Z7768 u28 28),(R u80 Z681 80)⟩,⟨Z1732,(R Z5597 u127 127),Z1732,Z1732⟩,⟨Z2598,Z6356,Z2598,Z2598⟩,⟨Z3691,(R Z6891 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4052 u84 84),Z7224,(R u65 Z28 65)⟩,⟨Z982,(R (R Z5156 u84 84) u127 127),Z982,Z982⟩,⟨(R u7 Z1981 7),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4416,(R Z7526 u28 28),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R Z5299 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2200 43),Z5875,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3204 126),Z6710,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4686,(R Z7693 u28 28),(R u76 Z481 76)⟩,⟨(R u27 Z1554 27),Z5511,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2425,Z6120,Z2425,Z2425⟩,⟨Z3512,(R Z6829 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5006 u102 102),(R Z7802 u99 99),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u43 Z1773 43),(R (R Z5628 u109 109) u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2634 u59 59),Z6389,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3738,Z6978,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u84 84),Z7268,(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2024 u99 99),(R (R Z5780 u56 56) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2959 121),(R Z6576 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,Z7569,(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R Z5347 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2268 u12 12),Z5962,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3317,Z6740,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4722 u56 56) u120 120),Z7728,(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5537 u102 102),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u80 Z2487 80),Z6190,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3572,(R Z6847 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5043 u117 117),(R Z7828 u99 99),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1831,(R Z5656 u102 102),Z1831,Z1831⟩,⟨Z2676,(R Z6422 u99 99),Z2676,Z2676⟩,⟨Z3783,Z7027,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4186 u84 84) u127 127),Z7329,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5234 u127 127),Z1103,Z1103⟩,⟨Z2083,(R (R Z5828 u109 109) u117 117),Z2083,Z2083⟩,⟨(R (R Z3092 u59 59) u64 64),Z6628,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4570,(R Z7596 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5371 u90 90) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z6001 u99 99),Z2310,Z2310⟩,⟨Z3353,Z6760,Z3353,Z3353⟩⟩,⟨⟨Z621,Z4927,(R (R Z7751 u28 28) u99 99),Z621⟩,⟨Z1659,(R Z5571 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z6865 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z859,(R (R Z5075 u84 84) u90 90),Z859,Z859⟩,⟨Z1863,(R Z5697 u127 127),Z1863,Z1863⟩,⟨Z2723,Z6464,Z2723,Z2723⟩,⟨Z3837,Z7124,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z7175,(R u1 Z16 1)⟩,⟨Z940,(R (R (R Z5135 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5734 u102 102) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2825,Z6514,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4306 u90 90),Z7507,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5272,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2173,Z2173⟩,⟨(R u62 Z3181 62),Z6682,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4661 u56 56) u120 120),(R Z7643 u28 28),(R u65 Z428 65)⟩,⟨Z1495,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1495,Z1495⟩,⟨(R u126 Z2393 126),Z6056,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,Z6809,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z693 80),Z4984,(R Z7777 u99 99),(R u80 Z693 80)⟩,⟨Z1741,(R Z5602 u102 102),Z1741,Z1741⟩,⟨Z2608,(R Z6362 u28 28),Z2608,Z2608⟩,⟨Z3708,Z6905,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4080 u102 102),(R Z7248 u28 28),(R u65 Z32 65)⟩,⟨(R Z992 u28 28),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),(R Z5761 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6550 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4442,(R Z7530 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u43 Z2212 43) u59 59),Z5899,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨(R u126 Z3208 126),Z6719,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R (R Z4700 u56 56) u120 120),(R Z7698 u99 99),(R u43 (R u27 Z512 27) 43)⟩,⟨(R u27 Z1560 27),Z5516,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6132 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3521,Z6835,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R Z5017 u117 117),Z7812,(R u71 Z748 71)⟩,⟨Z1819,(R (R Z5635 u56 56) u120 120),Z1819,Z1819⟩,⟨(R Z2660 u99 99),Z6398,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3756,Z6988,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4140 u84 84),(R Z7277 u99 99),(R u65 Z64 65)⟩,⟨Z1076,(R Z5196 u90 90),Z1076,Z1076⟩,⟨Z2052,(R (R Z5785 u117 117) u127 127),Z2052,Z2052⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4523 u102 102) u109 109),Z7579,(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5352 u90 90) u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2282,Z5976,Z2282,Z2282⟩,⟨Z3322,Z6745,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7736 u28 28),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5544,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2498 80),Z6200,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3589,Z6851,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z7832 u99 99),(R u1 Z817 1)⟩,⟨Z1835,Z5667,Z1835,Z1835⟩,⟨Z2686,Z6432,Z2686,Z2686⟩,⟨Z3795,Z7048,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4243 u56 56) u120 120),(R (R Z7355 u28 28) u99 99),Z141⟩,⟨Z1112,(R (R Z5244 u56 56) u120 120),Z1112,Z1112⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z5833 u109 109) u117 117),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3106,(R Z6638 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z366 71),Z4582,Z7603,(R u71 Z366 71)⟩,⟨(R u27 Z1358 27),(R Z5376 u90 90),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2319,Z6008,Z2319,Z2319⟩,⟨Z3372,(R Z6772 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z646,(R Z4939 u90 90),(R Z7755 u28 28),Z646⟩,⟨(R u1 Z1672 1),(R (R Z5578 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,(R Z6256 u28 28),Z2563,Z2563⟩,⟨Z3644,Z6869,Z3644,Z3644⟩⟩,⟨⟨Z875,(R (R Z5086 u84 84) u90 90),Z875,Z875⟩,⟨(R Z1867 u99 99),(R (R Z5704 u117 117) u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2732,Z6472,Z2732,Z2732⟩,⟨Z3854,(R Z7133 u28 28),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7203,(R u65 Z20 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5142 u84 84) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1928,(R (R Z5739 u102 102) u117 117),Z1928,Z1928⟩,⟨(R Z2848 u56 56),Z6522,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z267,(R Z4380 u102 102),(R Z7515 u99 99),Z267⟩,⟨(R u7 Z1145 7),(R Z5287 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2185,Z2185⟩,⟨(R u126 Z3195 126),Z6690,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z446,Z4665,Z7656,Z446⟩,⟨Z1499,(R (R Z5411 u90 90) u127 127),Z1499,Z1499⟩,⟨(R u43 Z2406 43),Z6068,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3489,Z6816,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R Z4990 u127 127),Z7787,(R u7 Z719 7)⟩,⟨Z1754,(R (R Z5607 u102 102) u127 127),Z1754,Z1754⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z3716,Z6950,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4110 u56 56) u120 120),(R Z7252 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R (R Z5767 u109 109) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R Z6555 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4459 u56 56) u120 120),(R Z7548 u99 99),(R u7 Z317 7)⟩,⟨Z1187,(R (R Z5310 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u43 Z2245 43),Z5918,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3232 u59 59) u64 64),Z6726,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4708 u127 127),(R Z7713 u99 99),(R u76 Z575 76)⟩,⟨Z1569,(R Z5520 u127 127),Z1569,Z1569⟩,⟨Z2456,Z6152,Z2456,Z2456⟩,⟨Z3545,(R Z6839 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5032 u109 109) u117 117),(R Z7820 u99 99),(R u80 Z787 80)⟩,⟨Z1823,(R (R Z5644 u56 56) u120 120),Z1823,Z1823⟩,⟨(R Z2664 u99 99),Z6406,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3762,(R Z6995 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),Z7288,(R u65 Z68 65)⟩,⟨Z1086,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1086,Z1086⟩,⟨Z2061,(R Z5818 u109 109),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6602 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,(R (R Z4537 u102 102) u117 117),(R Z7588 u28 28),Z334⟩,⟨(R u57 Z1242 57),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),Z5984,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3327,Z6751,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z596 76),(R Z4908 u84 84),(R (R Z7741 u28 28) u99 99),(R u76 Z596 76)⟩,⟨(R u80 Z1638 80),(R Z5559 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z6855,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R Z5060 u84 84),Z7844,(R u65 Z840 65)⟩,⟨Z1855,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1855,Z1855⟩,⟨Z2700,Z6442,Z2700,Z2700⟩,⟨Z3806,Z7090,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R Z4264 u90 90),Z7367,Z164⟩,⟨Z1118,(R Z5254 u117 117),Z1118,Z1118⟩,⟨Z2136,(R (R Z5837 u109 109) u127 127),Z2136,Z2136⟩,⟨Z3117,(R Z6650 u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z370 71),(R Z4627 u109 109),(R Z7615 u99 99),(R u71 Z370 71)⟩,⟨(R u76 Z1439 76),(R (R Z5381 u90 90) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2351 62),Z6018,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6794,Z3380,Z3380⟩⟩,⟨⟨(R Z651 u109 109),(R Z4945 u90 90),(R Z7760 u28 28),(R Z651 u109 109)⟩,⟨(R u65 Z1695 65),(R (R Z5583 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2573,Z6272,Z2573,Z2573⟩,⟨Z3661,Z6875,Z3661,Z3661⟩⟩,⟨⟨Z882,(R Z5110 u84 84),Z882,Z882⟩,⟨Z1871,(R Z5710 u102 102),Z1871,Z1871⟩,⟨Z2741,Z6484,Z2741,Z2741⟩,⟨Z3861,(R Z7145 u99 99),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3963 u56 56) u120 120),Z7216,(R u65 Z24 65)⟩,⟨Z974,(R Z5151 u84 84),Z974,Z974⟩,⟨Z1945,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1945,Z1945⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6533 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z271,(R Z4408 u117 117),Z7520,Z271⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2191 43),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 Z3200 126),Z6700,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4672 u127 127),(R Z7689 u28 28),(R Z462 u12 12)⟩,⟨(R u126 Z1541 126),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2413 43),Z6092,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3500,Z6820,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4999 u56 56) u120 120),Z7796,(R u7 Z725 7)⟩,⟨(R Z1761 u102 102),(R (R Z5614 u56 56) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2625,Z6380,Z2625,Z2625⟩,⟨Z3729,Z6959,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4116,(R Z7256 u28 28),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5182 u84 84) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6566 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4466 u127 127),Z7561,(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R Z5339 u90 90) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2253,Z5942,Z2253,Z2253⟩,⟨(R u126 Z3302 126),Z6735,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4714 u117 117),Z7723,(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5529 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6178,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3566,(R Z6843 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5037,(R Z7824 u99 99),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1827,(R (R Z5650 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2669,(R Z6412 u28 28),Z2669,Z2669⟩,⟨Z3776,Z7005,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7317,Z88⟩,⟨Z1095,(R Z5224 u102 102),Z1095,Z1095⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5822 u109 109) u127 127),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6618,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4544 u56 56) u102 102) u120 120),(R Z7592 u28 28),(R u7 Z340 7)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5366 u90 90) u102 102),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2296,(R Z5991 u28 28),Z2296,Z2296⟩,⟨Z3339,Z6755,Z3339,Z3339⟩⟩,⟨⟨Z609,(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z7745 u28 28),Z609⟩,⟨(R u80 Z1646 80),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2524 57),Z6224,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,Z6860,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5069 u84 84) u117 117),Z7852,(R u65 Z849 65)⟩,⟨Z1859,(R Z5692 u127 127),Z1859,Z1859⟩,⟨(R Z2716 u84 84),Z6452,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3824,(R Z7100 u99 99),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4274 u90 90),Z7490,(R u76 Z185 76)⟩,⟨Z1124,(R (R Z5260 u102 102) u109 109),Z1124,Z1124⟩,⟨Z2151,(R (R Z5844 u56 56) u120 120),Z2151,Z2151⟩,⟨Z3121,Z6662,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4639 u56 56) u109 109) u120 120),Z7628,(R u1 Z396 1)⟩,⟨Z1459,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1459,Z1459⟩,⟨(R u62 Z2360 62),Z6026,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z6799 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4966,(R Z7764 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨Z1723,(R Z5590 u109 109),Z1723,Z1723⟩,⟨Z2584,Z6292,Z2584,Z2584⟩,⟨Z3675,Z6880,Z3675,Z3675⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5120 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z5715 u102 102),Z1888,Z1888⟩,⟨Z2772,Z6492,Z2772,Z2772⟩,⟨Z3868,(R Z7155 u99 99),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3877,Z7167,(R u1 Z11 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5127 u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R (R Z5731 u102 102) u109 109) u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 Z2790 62),(R Z6506 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4296 u90 90),Z7500,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5267 u102 102) u127 127),Z1129,Z1129⟩,⟨Z2162,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2162,Z2162⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6676,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4647 u109 109) u127 127),(R Z7633 u28 28),(R u65 Z418 65)⟩,⟨(R Z1471 u30 30),(R Z5401 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2368 62),Z6046,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,Z6806,Z3417,Z3417⟩⟩,⟨⟨Z683,(R Z4980 u102 102),(R Z7769 u99 99),Z683⟩,⟨Z1734,(R Z5598 u102 102),Z1734,Z1734⟩,⟨Z2602,Z6357,Z2602,Z2602⟩,⟨Z3694,(R Z6894 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),(R Z7238 u28 28),(R u65 Z29 65)⟩,⟨Z983,(R (R Z5165 u84 84) u109 109),Z983,Z983⟩,⟨(R u7 Z1984 7),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4420 u127 127),(R Z7527 u28 28),(R Z297 u102 102)⟩,⟨(R u71 Z1169 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2204 43),Z5878,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u126 Z3205 126),Z6712,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z484,(R Z4696 u117 117),(R Z7694 u28 28),Z484⟩,⟨Z1557,(R Z5513 u109 109),Z1557,Z1557⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6124,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3515,Z6830,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5008 u102 102) u117 117),Z7808,(R u71 Z742 71)⟩,⟨(R u43 Z1779 43),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2635 u59 59),Z6390,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3739,(R Z6982 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4126 u84 84) u90 90),(R Z7273 u99 99),(R u1 Z45 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2030,(R Z5782 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z6580,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4502 u56 56) u120 120),Z7572,(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5348 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2279,Z5964,Z2279,Z2279⟩,⟨Z3318,(R Z6741 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4723 u56 56) u120 120),(R Z7733 u28 28),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1606,(R (R Z5538 u102 102) u117 117),Z1606,Z1606⟩,⟨(R u80 Z2489 80),Z6192,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3574,Z6848,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5044 u56 56) u120 120),(R Z7829 u99 99),(R u80 Z808 80)⟩,⟨Z1832,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1832,Z1832⟩,⟨Z2680,(R Z6424 u99 99),Z2680,Z2680⟩,⟨Z3784,Z7031,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4236,(R Z7333 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5236 u102 102),Z1105,Z1105⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z6632 u99 99),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4577 u56 56) u120 120),(R Z7598 u99 99),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5372 u90 90) u102 102) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R Z6002 u99 99),Z2313,Z2313⟩,⟨Z3355,Z6761,Z3355,Z3355⟩⟩,⟨⟨Z623,(R Z4929 u109 109),(R (R Z7752 u28 28) u99 99),Z623⟩,⟨(R u1 Z1663 1),(R (R Z5574 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z6866 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z864,(R (R Z5076 u84 84) u90 90),Z864,Z864⟩,⟨Z1864,(R (R Z5699 u56 56) u120 120),Z1864,Z1864⟩,⟨Z2725,(R Z6466 u99 99),Z2725,Z2725⟩,⟨Z3839,Z7126,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,Z7176,(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5138 u84 84) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1925,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1925,Z1925⟩,⟨Z2836,Z6516,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),Z7508,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5273 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z5858 u117 117),Z2177,Z2177⟩,⟨(R u62 Z3182 62),Z6684,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4662 u56 56) u120 120),(R Z7647 u28 28),(R u65 Z431 65)⟩,⟨Z1496,(R Z5406 u90 90),Z1496,Z1496⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨Z3446,(R Z6811 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z703,Z4985,(R Z7778 u99 99),Z703⟩,⟨Z1746,(R Z5603 u102 102),Z1746,Z1746⟩,⟨Z2610,(R Z6363 u28 28),Z2610,Z2610⟩,⟨Z3710,(R Z6907 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u109 109),(R Z7249 u28 28),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5763 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z6551 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4450,Z7536,(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z5902,Z2242,Z2242⟩,⟨(R u126 Z3209 126),Z6720,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4704,Z7701,(R (R Z545 u91 91) u107 107)⟩,⟨Z1563,(R Z5517 u117 117),Z1563,Z1563⟩,⟨(R (R Z2452 u107 107) u127 127),Z6136,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3522,Z6836,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5018 u56 56) u120 120),Z7813,(R u71 Z749 71)⟩,⟨Z1820,(R Z5637 u127 127),Z1820,Z1820⟩,⟨Z2661,Z6400,Z2661,Z2661⟩,⟨Z3758,(R Z6992 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4146 u84 84) u102 102),Z7283,(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5197 u90 90) u102 102),Z1077,Z1077⟩,⟨(R Z2053 u56 56),(R (R Z5786 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2964 121),Z6594,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4524 u102 102) u109 109),(R Z7581 u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2283 76),Z5977,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3323,Z6746,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z7737 u28 28),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5547 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2499 80),Z6204,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3591,Z6852,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5053 u117 117) u127 127),Z7834,(R u1 Z823 1)⟩,⟨Z1836,(R (R Z5669 u56 56) u120 120),Z1836,Z1836⟩,⟨(R Z2687 u56 56),Z6434,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3801,Z7050,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4244 u56 56) u120 120),(R Z7357 u28 28),Z160⟩,⟨Z1113,(R Z5246 u127 127),Z1113,Z1113⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3114,(R Z6642 u99 99),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z367 71),(R Z4586 u127 127),Z7604,(R u71 Z367 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5378 u90 90) u117 117),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2320,Z6010,Z2320,Z2320⟩,⟨Z3373,Z6775,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u109 109),(R Z4940 u90 90),(R Z7756 u28 28),(R Z647 u109 109)⟩,⟨(R u1 Z1674 1),(R Z5580 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2566,Z6260,Z2566,Z2566⟩,⟨Z3645,Z6870,Z3645,Z3645⟩⟩,⟨⟨Z877,(R (R (R Z5087 u84 84) u90 90) u127 127),Z877,Z877⟩,⟨(R Z1868 u99 99),(R (R Z5705 u56 56) u120 120),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2735,Z6476,Z2735,Z2735⟩,⟨Z3858,(R Z7134 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7204,(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R (R (R Z5740 u56 56) u102 102) u120 120),Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z6524,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z268,(R Z4390 u109 109),Z7517,Z268⟩,⟨(R u7 Z1146 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2186,Z2186⟩,⟨(R u126 Z3197 126),Z6692,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z459,Z4666,Z7659,Z459⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u43 Z2407 43),(R Z6076 u99 99),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3493,Z6817,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z720 7),(R Z4991 u102 102),Z7788,(R u7 Z720 7)⟩,⟨Z1758,(R Z5609 u109 109),Z1758,Z1758⟩,⟨Z2619,(R Z6374 u99 99),Z2619,Z2619⟩,⟨Z3719,Z6954,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4111 u56 56) u120 120),(R Z7253 u28 28),(R u1 Z37 1)⟩,⟨Z1044,(R Z5176 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5768,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6556 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4460 u56 56) u120 120),(R Z7549 u99 99),(R u71 Z318 71)⟩,⟨Z1193,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1193,Z1193⟩,⟨(R u43 Z2247 43),(R Z5926 u99 99),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3233 u59 59) u64 64),Z6727,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4709 u56 56) u117 117) u120 120),(R Z7714 u99 99),(R u76 Z576 76)⟩,⟨(R u27 Z1572 27),(R Z5524 u109 109),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2459,Z6160,Z2459,Z2459⟩,⟨Z3550,(R Z6840 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R (R Z5033 u56 56) u109 109) u120 120),(R Z7821 u99 99),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1824,(R Z5646 u127 127),Z1824,Z1824⟩,⟨(R Z2665 u99 99),Z6408,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3763,(R Z6996 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u84 84),Z7289,(R u65 Z69 65)⟩,⟨Z1088,(R Z5206 u90 90),Z1088,Z1088⟩,⟨Z2074,(R (R Z5819 u109 109) u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6604 u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4539 u102 102) u117 117),(R Z7589 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5361 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2287 76),Z5986,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3328,Z6752,Z3328,Z3328⟩⟩,⟨⟨Z599,(R (R Z4910 u84 84) u102 102),(R Z7742 u28 28),Z599⟩,⟨(R u80 Z1640 80),(R Z5560 u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2512 57),Z6216,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R Z6856 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R Z5061 u84 84),Z7845,(R u65 Z843 65)⟩,⟨Z1856,(R (R Z5686 u109 109) u127 127),Z1856,Z1856⟩,⟨Z2706,Z6444,Z2706,Z2706⟩,⟨Z3808,Z7092,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4266 u90 90),Z7369,(R Z165 u12 12)⟩,⟨Z1119,(R (R Z5255 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2141,(R Z5839 u117 117),Z2141,Z2141⟩,⟨Z3118,(R Z6652 u99 99),Z3118,Z3118⟩⟩,⟨⟨Z387,(R Z4632 u109 109),(R Z7616 u99 99),Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5390 u90 90) u109 109),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),Z6020,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,Z6795,Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z4946 u90 90),(R Z7761 u28 28),Z652⟩,⟨Z1712,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1712,Z1712⟩,⟨Z2576,Z6276,Z2576,Z2576⟩,⟨Z3663,Z6876,Z3663,Z3663⟩⟩,⟨⟨Z887,(R (R Z5111 u84 84) u117 117),Z887,Z887⟩,⟨Z1876,(R Z5712 u102 102),Z1876,Z1876⟩,⟨Z2743,Z6486,Z2743,Z2743⟩,⟨Z3863,Z7147,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R Z7217 u28 28),(R u65 Z25 65)⟩,⟨Z976,(R (R Z5153 u84 84) u117 117),Z976,Z976⟩,⟨Z1948,(R (R Z5746 u102 102) u127 127),Z1948,Z1948⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6534 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4411 u56 56) u120 120),Z7521,Z290⟩,⟨(R u71 Z1161 71),(R Z5294 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2194 43),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3201 126),Z6702,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4676,(R (R Z7690 u28 28) u99 99),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2415,Z6100,Z2415,Z2415⟩,⟨Z3501,(R Z6822 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5002 u102 102),(R Z7798 u99 99),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1762,(R Z5616 u127 127),Z1762,Z1762⟩,⟨Z2626,Z6382,Z2626,Z2626⟩,⟨Z3733,(R Z6961 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4118 u127 127),(R Z7258 u99 99),(R u1 Z41 1)⟩,⟨Z1051,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6568 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4474,Z7562,(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5340 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2254,Z5950,Z2254,Z2254⟩,⟨(R u126 Z3303 126),Z6736,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4716 u117 117),Z7724,(R u76 Z580 76)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5531 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6180,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3568,(R Z6844 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5038 u117 117),(R Z7825 u99 99),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1828,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1828,Z1828⟩,⟨Z2670,Z6416,Z2670,Z2670⟩,⟨Z3778,Z7006,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7320,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),Z5225,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5824 u109 109) u117 117),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6620,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4546 u102 102),(R Z7593 u28 28),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R Z5367 u90 90) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,(R Z5992 u28 28),Z2299,Z2299⟩,⟨Z3341,(R Z6757 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z615,(R (R Z4920 u84 84) u127 127),(R Z7746 u28 28),Z615⟩,⟨(R u80 Z1649 80),(R (R Z5565 u109 109) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2525 57),Z6226,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3617,Z6861,Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1860,Z5693,Z1860,Z1860⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6456 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3830,Z7102,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4275 u90 90),(R Z7491 u28 28),(R Z190 u84 84)⟩,⟨Z1125,(R Z5262 u102 102),Z1125,Z1125⟩,⟨Z2154,(R Z5846 u127 127),Z2154,Z2154⟩,⟨Z3123,Z6664,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4640 u56 56) u109 109) u120 120),Z7629,(R u1 Z398 1)⟩,⟨Z1461,(R (R Z5395 u90 90) u109 109),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z6028,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,Z6801,Z3388,Z3388⟩⟩,⟨⟨(R Z677 u30 30),(R Z4975 u117 117),(R Z7765 u28 28),(R Z677 u30 30)⟩,⟨Z1724,Z5591,Z1724,Z1724⟩,⟨Z2586,Z6350,Z2586,Z2586⟩,⟨Z3677,Z6881,Z3677,Z3677⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5121 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R (R Z5725 u102 102) u109 109),Z1893,Z1893⟩,⟨(R u62 Z2777 62),(R Z6494 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,(R Z7156 u99 99),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33651 ok33651)
