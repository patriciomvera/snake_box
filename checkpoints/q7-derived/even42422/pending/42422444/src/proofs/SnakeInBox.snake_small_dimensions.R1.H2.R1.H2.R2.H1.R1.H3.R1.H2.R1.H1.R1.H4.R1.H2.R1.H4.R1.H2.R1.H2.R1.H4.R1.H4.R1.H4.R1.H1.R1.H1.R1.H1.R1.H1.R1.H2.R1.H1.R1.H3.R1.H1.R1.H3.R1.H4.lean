import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 119852807913496) (lf 12013854883) (lf 12013854883)) (node (lf 126457260597442) (lf 1116994970223198266) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143526599) (lf 6051252713483388846100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000834017453136398098442) (lf 3473789) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1351104630041640972) (lf 900805694495195164) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898132676) (lf 1026930673317609544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 8560181045397803286550) (lf 958563) (lf 958563))) (node (node (lf 15944596496389) (lf 918836583665713163) (lf 15944596496389) (lf 15944596496389)) (node (lf 1387172460461588500) (lf 8486403088396713525292) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1531287650685304852) (lf 666609718516678668) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 15973728446) (lf 7674728330355460833316) (lf 15973728446) (lf 15973728446))) (node (node (lf 103914654638221) (lf 136347495776267) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 125351037141044) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 7305577262904345001996) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195179) (lf 118760813297738) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1117015860944044056) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035271) (lf 1026926274868314176) (lf 128107132035271) (lf 128107132035271)) (node (lf 860263) (lf 7453250299084138692628) (lf 860263) (lf 860263))) (node (node (lf 385031) (lf 7113736203) (lf 385031) (lf 385031)) (node (lf 8707709976289488437388) (lf 1035913683047989276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8486529206778466173004) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 828755800259641370) (lf 2007219) (lf 2007219))) (node (node (lf 47830836387863) (lf 1116998268757737483) (lf 47830836387863) (lf 47830836387863)) (node (lf 16644571321) (lf 981879282807259180) (lf 16644571321) (lf 16644571321)) (node (lf 52232909840411) (lf 1103509462121775126) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 837764092583575576) (lf 4228112407) (lf 4228112407)) (node (lf 9445602263833815416992) (lf 1035951066443415604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 7453178237092054122508) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8560199086184591867974) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 7046750245) (lf 9150359765465805717532) (lf 7046750245) (lf 7046750245)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 136355080093924) (lf 8560181044298291658772) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 864785690750517292) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 1117015860944044116) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583272) (lf 8560036935707285307424) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85232590957989897410068490) (lf 119852807913483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 102260353220660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 1103496268921569316) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211543) (lf 8560081977201117233194) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 123151745187864) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 900822185693216826) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 828755799320117260) (lf 57731139018789) (lf 57731139018789)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3506547) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 8412553052910864777244) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 981894675970048072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 6125057705276382412822) (lf 7449960527) (lf 7449960527))) (node (node (lf 1543675923) (lf 109955995041803) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 9150422824656682041388) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 136347495776342) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105565) (lf 7674593222366639472676) (lf 2105565) (lf 2105565))) (node (node (lf 18143888236557) (lf 1026940568519524363) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 109956800512052) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393488019486) (lf 118760544362566) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3473693) (lf 8560172052492199690288) (lf 3473693) (lf 3473693))) (node (node (lf 1008911880453079196) (lf 900825483422728216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907571875973) (lf 1116994970223018042) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 7674737324360576057356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 7114227736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 8043681241621995257920) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071984270166999238) (lf 7305631310497920057364) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 112711552868493) (lf 85763786211339) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 918820093004709916) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1117002666804592712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1044953870872936470) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 1026922976333217803) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 918828887755554860) (lf 12819308695) (lf 12819308695)) (node (lf 65426780905495) (lf 1103472078054785036) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018081) (lf 972886382169604132) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414157133615939732) (lf 837755296490422296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389105) (lf 119852807929908) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 8191020978444014092300) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391789) (lf 127557845844072) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 136347495776280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012103) (lf 981890277923536960) (lf 15638012103) (lf 15638012103)) (node (lf 860261) (lf 972874286467776532) (lf 860261) (lf 860261))) (node (node (lf 1302673) (lf 774704900767711243) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 8412697168098940895260) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 119852807929940) (lf 16040730831) (lf 16040730831)) (node (lf 134155586912434) (lf 972870988335497242) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 10256777031044682629126) (lf 1026930672914726919) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 8265123224305089069100) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844702937114) (lf 936833393143447578) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293453) (lf 118759605190694) (lf 3293453) (lf 3293453))) (node (node (lf 12819112095) (lf 94563637493784) (lf 12819112095) (lf 12819112095)) (node (lf 6644342851) (lf 125351439925300) (lf 6644342851) (lf 6644342851)) (node (lf 6913024067) (lf 6272613637970259607564) (lf 6913024067) (lf 6913024067)) (node (lf 3522875) (lf 1044953874362597450) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 11074183301) (lf 11074183301)) (node (lf 162734700625958) (lf 918820090991247388) (lf 162734700625958) (lf 162734700625958)) (node (lf 58829979639883) (lf 918844280918343752) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801067) (lf 8560226080294565445652) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 5436219409) (lf 94563637493771) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 94563771777068) (lf 16040452263) (lf 16040452263)) (node (lf 6510223377) (lf 136347495776340) (lf 6510223377) (lf 6510223377)) (node (lf 141303956185273) (lf 8781442900588476366880) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102814874558611) (lf 126450682986507) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 102261695397940) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 101166210785318) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 8560199070791429079082) (lf 3326231) (lf 3326231))) (node (node (lf 87045020344130017658339344) (lf 136347495333912) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 8486403096093294919738) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604253569890156580) (lf 828759097855049740) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342661))) (node (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 837765199746654346) (lf 864776895999770652) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 42336231399437) (lf 109958277021768) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 8560036930209727168534) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 119852807651339) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 864785692227010604) (lf 105564995944592) (lf 105564995944592)) (node (lf 6107603027) (lf 9150593986731289870426) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 828759099465662500) (lf 2007229) (lf 2007229))) (node (node (lf 10477894764999764770828) (lf 1117012563684425818) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953575599) (lf 1026930672914726964) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 134705745428584) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 972888581998198832) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 1026926274868150296) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1116994970223034426) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273252903) (lf 8781559983183671934988) (lf 57731273252903) (lf 57731273252903)) (lf 3490125)))) (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 126450683002904) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101532530700077023300) (lf 900825485704495168) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071983720075411622) (lf 6272631656766815633428) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552966797) (lf 102258473893899) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 1008892084881096732) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 1008918473160179788) (lf 5436465223) (lf 5436465223)) (node (lf 1007699) (lf 7231844337501482516506) (lf 1007699) (lf 1007699))) (node (node (lf 85771907383428) (lf 1116994970222805003) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013854871) (lf 8486421102795223040044) (lf 12013854871) (lf 12013854871)) (node (lf 136904298930377) (lf 1103472078591655956) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 8560226089090658467876) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 85767678558232) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 7114244148) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709890896033) (lf 6272568601973985820684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 1044953873557291070) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 105560230510656) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032777) (lf 936849887495585812) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433739) (lf 85767544340491) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8412724189696705167388) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 136347495612500) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 1044936278955327514) (lf 958549) (lf 958549))) (node (node (lf 153933775577110) (lf 109958276907019) (lf 153933775577110) (lf 153933775577110)) (node (lf 105015911276715) (lf 9150566939844758159404) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350171) (lf 936836691678330912) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 972886382303821862) (lf 3244303) (lf 3244303))) (node (node (lf 14966579355) (lf 1116987273641295896) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 136347495776308) (lf 14161584323) (lf 14161584323)) (node (lf 106993846205060452603936802) (lf 972865489837752332) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3309887) (lf 1044957173837004894) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 1026906483658752028) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455107) (lf 9150503904843137646664) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000575352874) (lf 6493947550754970746902) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 14026940557) (lf 1026915279751708683) (lf 14026940557) (lf 14026940557)) (node (lf 4362477615) (lf 94565113954348) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573321) (lf 1117012562409111638) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410180837560) (lf 8781541979780278698016) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120409073901723) (lf 119852807929867) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 105558753935412) (lf 1564735) (lf 1564735)) (node (lf 1008927827197264028) (lf 891809491497566256) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195163) (lf 118759605272624) (lf 3195163) (lf 3195163))) (node (node (lf 123705863954589) (lf 102260219002904) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505150469) (lf 8412634134196832010298) (lf 55530505150469) (lf 55530505150469)) (node (lf 125909316706469) (lf 909828289194442764) (lf 125909316706469) (lf 125909316706469)) (lf 3260743))) (node (node (node (lf 1663115) (lf 3506553) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8486367050803601473564) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 8486484168583169130568) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449944113) (lf 972874286601994262) (lf 7449944113) (lf 7449944113))) (node (node (lf 10403111059) (lf 126450682724363) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 864785693569187884) (lf 1532083) (lf 1532083)) (node (lf 5839151171) (lf 9150621008329054142554) (lf 5839151171) (lf 5839151171)) (node (lf 1153055660864929980) (lf 7674638258362913259556) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1279039888305586188) (lf 1117015860944044039) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564859) (lf 112155823800372) (lf 1564859) (lf 1564859)) (node (lf 14967070879) (lf 5903624713299868942348) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 999917876343980080) (lf 3227943) (lf 3227943))) (node (node (lf 2886000675) (lf 109956934729752) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 981886980462428218) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 5903633724897170210836) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (node (lf 6778429477) (lf 1035947767908483096) (lf 6778429477) (lf 6778429477)) (node (lf 119310502125765) (lf 9150503900445091135552) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 8560027921910960783380) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046286980976582794) (lf 112155286503435) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 1116978477548601372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 8412697194487219961932) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 6125057707475405668378) (lf 679987) (lf 679987))) (node (node (lf 85771907383428) (lf 105558888153099) (lf 85771907383428) (lf 85771907383428)) (node (lf 101167016493206) (lf 1008900880974118956) (lf 101167016493206) (lf 101167016493206)) (node (lf 16644776136) (lf 1103496267847827476) (lf 16644776136) (lf 16644776136)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 1035913683047514136) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545776) (lf 1035947767908483124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191840) (lf 6125012663782550487052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473717) (lf 972891881875308612) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 8264916049926136627228) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 8486484164185122619456) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 7674728321559367811092) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 9150611967044938924060) (lf 11879702699) (lf 11879702699)) (node (lf 5436465229) (lf 1117012562409111636) (lf 5436465229) (lf 5436465229)) (node (lf 8121147495) (lf 6493992592248802672672) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 112157300195339) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221098) (lf 9150620983040286703660) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 792723702222815268) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 7305703380186586021930) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 112155286732824) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 864793388808405050) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 972867688861040652) (lf 15504007363) (lf 15504007363)) (lf 3440961))) (node (node (node (lf 13422952580) (lf 3482023) (lf 13422952580) (lf 13422952580)) (node (lf 58827831861283) (lf 7084387479601361141788) (lf 58827831861283) (lf 58827831861283)) (node (lf 8043708269824413548682) (lf 1026930672914825288) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 6272613643467817746454) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1116987273641295883) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 837764094462738476) (lf 4362477613) (lf 4362477613)) (node (lf 123709085524113) (lf 125351439925334) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 1044953871544025120) (lf 1007675) (lf 1007675))) (node (node (lf 8043618172539944263818) (lf 7114244107) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893935505438) (lf 1026926274868150324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690001999) (lf 16443441336) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326235) (lf 7305793455477668479024) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454621) (lf 1026922976333217816) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571876035) (lf 981886979388637242) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 7305793435686459179020) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068262641749675245580) (lf 8043681221830785957916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 112713566560397) (lf 8486511190180933402696) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522337840) (lf 1044936278686892054) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 14161240211) (lf 136347495333895) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 900814489246040108) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 17181819102) (lf 8781442902787499622436) (lf 17181819102) (lf 17181819102))) (node (node (lf 86322065875085) (lf 1117018059967332363) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564831) (lf 112157300195380) (lf 1564831) (lf 1564831)) (node (lf 193520556818512) (lf 6493920523659648335884) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408169) (lf 1044942878038360132) (lf 3408169) (lf 3408169))) (node (node (lf 11476967587) (lf 109958276907032) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 9150593969139103825978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 7231817312605183361044) (lf 128108608643239) (lf 128108608643239)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 123151745450008) (lf 15235080355) (lf 15235080355)) (node (lf 126457663258823) (lf 7527172407557188288576) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407143526567) (lf 6125039689778361270292) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351106279510409228) (lf 9150485866255372320796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8117504253868195217548) (lf 9150611991234194735176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 8560199059796312801302) (lf 958547) (lf 958547))) (node (node (lf 29139004497941) (lf 102260219002891) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819308723) (lf 900814490588217388) (lf 12819308723) (lf 12819308723)) (node (lf 12544308434414017740820) (lf 1103463281961631756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105593) (lf 972885282657959972) (lf 2105593) (lf 2105593))) (node (node (lf 121506840682637) (lf 136348770959466) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 126450682986548) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212065) (lf 7453151215494289850380) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260715) (lf 1044946176573243466) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 1035953265466703896) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 1035933474257272896) (lf 14027399367) (lf 14027399367)) (node (lf 7047274569) (lf 828759098391920660) (lf 7047274569) (lf 7047274569))) (node (node (lf 647215) (lf 136347495104519) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 85769021210652) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 9150611993433217990732) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 7010528444612839030810) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 109956800512007) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 765696607303057434) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 864785690750451736) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 123152416636980) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 7674539165976971395084) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 972891882009526342) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 837755296490618908) (lf 7046832167) (lf 7046832167)) (node (lf 58829174317131) (lf 9150620994035402981440) (lf 58829174317131) (lf 58829174317131)) (node (lf 128108541542600) (lf 8781541973183208931348) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 94561490010123) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 900814488306352172) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 125351439925332) (lf 5436448785) (lf 5436448785)) (node (lf 1693419988264583272) (lf 7674638256163890004000) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87421711769747) (lf 123154631229524) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 981886979388424244) (lf 12953559227) (lf 12953559227)) (node (lf 999919527894007962) (lf 134704671260708) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 118759605223466) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293661) (lf 125351036878872) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128323) (lf 900822185827434554) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604255219359170628) (lf 7453250294686092181516) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3178821))) (node (node (node (lf 106507) (lf 3539315) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 837755299711893532) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1008916274136924232) (lf 1679437) (lf 1679437)) (node (lf 7449960495) (lf 6493992586751244533782) (lf 7449960495) (lf 7449960495))) (node (node (lf 1812111379) (lf 112155286732811) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 7379562415175108132908) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229187940496) (lf 8412724223781565628506) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105533) (lf 828755800930730020) (lf 2105533) (lf 2105533))) (node (node (lf 15944730714125) (lf 1035947767908483083) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 109956934729780) (lf 12953575599) (lf 12953575599)) (node (lf 12913148743045081579550) (lf 118760812798026) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490077) (lf 7674737344151785357360) (lf 3490077) (lf 3490077))) (node (node (lf 8265006124671624773776) (lf 105558753935384) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 981886979388653626) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892455) (lf 8560181039900245147660) (lf 1892455) (lf 1892455)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 136347495596056) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8265042170506912530496) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071984270166999206) (lf 7674566191972782178324) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 95118293049477) (lf 94560952975371) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 9150503880653881835548) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1026932871938080844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 8560289131788860375062) (lf 974931) (lf 974931))) (node (node (lf 46732801122309) (lf 1035930175722176523) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416508055) (lf 8043699245025388494892) (lf 12416508055) (lf 12416508055)) (node (lf 12618104422856248672326) (lf 792710508083281932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018049) (lf 8560181053094384680996) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939724) (lf 864776894657298456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389089) (lf 123151745466420) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 8559955859918876213260) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440941) (lf 1044957171689521246) (lf 3440941) (lf 3440941)))) (node (node (node (lf 873787397950750852) (lf 3514795) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125355399856260) (lf 774704901304713244) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 1008911876090413120) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500738633) (lf 8781442893991406600212) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 85765396856843) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 8486484144393913319452) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 123151745466452) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 8560054946807259938842) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 1026930672914726923) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909018) (lf 8412697176895033917484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696388194831515674) (lf 134704671178778) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 14966595743) (lf 981879282806915096) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 1117018059967332404) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 7231844329804901122060) (lf 6913024035) (lf 6913024035)) (node (lf 3162431) (lf 8560289160376162697290) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221666949) (lf 3506539) (lf 13221666949) (lf 13221666949)) (node (lf 162734700625956) (lf 85767544537116) (lf 162734700625956) (lf 162734700625956)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1044953870738718740) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187981) (lf 981879282806915083) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 981879282806980652) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1008926169741606998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136904835801273) (lf 1044936279357980704) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407060603027) (lf 7114227723) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 1116994970222805044) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 134702523793446) (lf 15101305037) (lf 15101305037)) (node (lf 3408153) (lf 1044953872215113770) (lf 3408153) (lf 3408153))) (node (node (lf 87046200935750735069642768) (lf 864793387331960856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 900822187169611834) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604255219358924836) (lf 972874285930905612) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3162439))) (node (node (node (lf 1155211) (lf 3424633) (lf 1155211) (lf 1155211)) (node (lf 837764100167843978) (lf 864776896133988380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388872717) (lf 1117002666804428872) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 6494019608349008805910) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 119856096297012) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8043645201829859950636) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 8486529214475047567450) (lf 5704933443) (lf 5704933443)) (node (lf 1941725) (lf 7231916400593078714404) (lf 1941725) (lf 1941725))) (node (node (lf 1279039888305635348) (lf 1026943867054456843) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575583) (lf 1035937872303685684) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 127557845344360) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 8560199074089963962416) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1116998268757737496) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 8265123232001670463546) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 56631493189671) (lf 8560226075896518934540) (lf 56631493189671) (lf 56631493189671)) (lf 3539277)))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 3557138469) (lf 136347495612440) (lf 3557138469) (lf 3557138469)) (node (lf 1477237857751474246) (lf 9150485886046581620800) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1908841) (lf 6493992585651732906004) (lf 1908841) (lf 1908841))) (node (node (lf 6346382602072256233604) (lf 102263909990424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1026906483659014172) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1035940071327055948) (lf 6376005711) (lf 6376005711)) (node (lf 1007667) (lf 7305631313796454940698) (lf 1007667) (lf 1007667))) (node (node (lf 85771907383428) (lf 1116994971498381370) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819161239) (lf 9150503889449974857772) (lf 12819161239) (lf 12819161239)) (node (lf 136354476007624) (lf 792714906532446228) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227907) (lf 1044953871812460580) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 981870486713761816) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171361) (lf 136347495612468) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709622460577) (lf 6493929530858903093260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375413) (lf 972886384317087812) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 4630618117) (lf 4630618117)) (node (lf 6912532515) (lf 774704903452196892) (lf 6912532515) (lf 6912532515)) (node (lf 14564270277) (lf 1116998268757917760) (lf 14564270277) (lf 14564270277)) (node (lf 991337) (lf 118759605043220) (lf 991337) (lf 991337))) (node (node (lf 1695883) (lf 85771235803164) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 1008892085552283676) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1026940568519524436) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 972886381498515482) (lf 958517) (lf 958517))) (node (node (lf 153933775577108) (lf 1117002668079775816) (lf 153933775577108) (lf 153933775577108)) (node (lf 105015911276699) (lf 8412724198492798189612) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1044923082332766240) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 8560226090190170095654) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 102258474123288) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 7379562422871689527354) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 6493992581253686394892) (lf 15504023779) (lf 15504023779)) (lf 3350935))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 1035913683047710748) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410416455883) (lf 109956934828104) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992207350703931434) (lf 828747003898052630) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 1319057) (lf 1035922479140667403) (lf 1319057) (lf 1319057)) (node (lf 4362477613) (lf 1116987273641361452) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 1035951066443415638) (lf 123709085556937) (lf 123709085556937)) (node (lf 1121530463204868280) (lf 972891879459389472) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 120409073868947) (lf 123151745466379) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 105558888153140) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1044931878425788464) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 1044936280431722544) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454623) (lf 102260353220632) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 918836585679126586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 936849886958714892) (lf 130307766132901) (lf 130307766132901)) (lf 3293511))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 9150449837458353291292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 981894677043822664) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449747505) (lf 8560081966206000955414) (lf 7449747505) (lf 7449747505))) (node (node (lf 12013723795) (lf 7113965575) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 9150449846254446313516) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 1117012562409242714) (lf 6107586627) (lf 6107586627)) (node (lf 17248936127) (lf 972874287541518372) (lf 17248936127) (lf 17248936127))) (node (node (lf 88521223397525) (lf 1117015860944044043) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 981896874993221684) (lf 12819325103) (lf 12819325103)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 1044953872617766960) (lf 3260711) (lf 3260711))) (node (node (lf 3422871587) (lf 981894675969933336) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 9150566947541339553850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 6493929535256949604372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 119853881704472) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 105558888316992) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274597) (lf 828753600833699860) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 5637341195) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 981870486714236956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 981896876067078220) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 6493992588950267789338) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10470203524) (lf 1026926274868150283) (lf 10470203524) (lf 10470203524)) (node (lf 104465954029718) (lf 1026915279752036396) (lf 104465954029718) (lf 104465954029718)) (node (lf 136354476007624) (lf 134704671129620) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 7674638259462424887334) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 85769020735512) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545760) (lf 119853881704500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 6272586616372495335436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506485) (lf 1044953873959944260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155205) (lf 3539301) (lf 1155205) (lf 1155205)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 15638077641) (lf 981890278997311552) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 972885281584218132) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354318986) (lf 85769020735499) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702695) (lf 9150620974244193681436) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 1026943867054456916) (lf 5436465225) (lf 5436465225)) (node (lf 8121147479) (lf 8560027928508030550048) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 1117004865827602439) (lf 50031738707987) (lf 50031738707987)) (node (lf 855787295844221082) (lf 1116987273641803820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 792723702625468452) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195157) (lf 7453277332776530870314) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293663) (lf 5637570584) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 8043645209526441345082) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 8560027917512914272268) (lf 15504007331) (lf 15504007331)) (lf 3473729))) (node (node (node (lf 13422952580) (lf 3539313) (lf 13422952580) (lf 13422952580)) (node (lf 90067113590792198824411146) (lf 837755298235498524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927853687049044106) (lf 1035937872303784008) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307430383788) (lf 828750302432985110) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14027071633) (lf 102258474123275) (lf 14027071633) (lf 14027071633)) (node (lf 532529) (lf 8043618180232095678508) (lf 532529) (lf 532529)) (node (lf 1008921229322191048) (lf 1117018059967332438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 25502367860) (lf 1071975469308297248) (lf 25502367860) (lf 25502367860))) (node (node (lf 8043618172539877081226) (lf 136347495612427) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1432179870104141854) (lf 105560230330420) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 12913153249393756520526) (lf 14497022075) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3375389) (lf 7453367408067613327408) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454609) (lf 1035930175722176536) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 1008908577555513402) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 7674728317161321299980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195211))) (node (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 8265042150715703230492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121509793849485) (lf 1008916274808094792) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317522141232) (lf 972881983183503382) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 7748434236364146507923) (lf 136347495333899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703204) (lf 8043681230626878980140) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 119860928987282) (lf 1117018059967381604) (lf 119860928987282) (lf 119860928987282)) (node (lf 17181819070) (lf 891813892295540772) (lf 17181819070) (lf 17181819070))) (node (node (lf 103914386186389) (lf 126450951569419) (lf 103914386186389) (lf 103914386186389)) (node (lf 1581121) (lf 1117004865827602484) (lf 1581121) (lf 1581121)) (node (lf 193520556818464) (lf 828743704692031500) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424553) (lf 1044943977549987910) (lf 3424553) (lf 3424553))) (node (node (lf 12013838499) (lf 1117002666804314136) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1026922976736215098) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 7305604288900155785236) (lf 131407277777095) (lf 131407277777095)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 125351037141016) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250626) (lf 900825484228100160) (lf 126457663250626) (lf 126457663250626)) (node (lf 127008828350631) (lf 6493974571253223391252) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 918820091662532636) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1035937872572366920) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 972891878788300822) (lf 958515) (lf 958515))) (node (node (lf 46731190542357) (lf 102260353220619) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606375) (lf 9150485875051465343020) (lf 12416606375) (lf 12416606375)) (node (lf 1531287650685190164) (lf 666609718919331852) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105569) (lf 8560172045895129923620) (lf 2105569) (lf 2105569))) (node (node (lf 6936696433977169445004) (lf 774704900767711256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 7114227764) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 7674512144379207122956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 118761215950928) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1117018059967332376) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 105560230494272) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121032805) (lf 7453277320681902964756) (lf 8121032805) (lf 8121032805))) (node (node (lf 81605370723245044590002182) (lf 136347495104523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1116978477548617756) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 9150621000632472748108) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 7453250302382673575962) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 109956800512011) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576115755) (lf 1035922479141011500) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765696389844703002698) (lf 909811794976522266) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 900814488306286616) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1117015860944044084) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 972862191302819852) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8560226107782356140102) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 11074117765) (lf 11074117765)) (node (lf 7046832165) (lf 864776894657495068) (lf 7046832165) (lf 7046832165)) (node (lf 58829979623499) (lf 1116998268758081600) (lf 58829979623499) (lf 58829979623499)) (node (lf 136355080093896) (lf 7674755343157132083220) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288604689) (lf 864785690750451723) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 918828887084269612) (lf 16040452267) (lf 16040452267)) (node (lf 6510223433) (lf 1117018059967332436) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161204) (lf 972874287273082912) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 102815008792731) (lf 125351037141003) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 1008908577555300404) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 1103509463061299236) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 1044936280029069354) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 126450682724376) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505150531) (lf 8043681238323460374586) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604255219359170596) (lf 972870987395973132) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3195205))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 9150422815860589019164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 1026930672914841672) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 8560027923010472411158) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 5637570571) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 7527136367765052981292) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 972870989006585892) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 119853881704459) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 981894675969933364) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195727) (lf 118761215451216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 972886382974910512) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453079184) (lf 105558888153112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1026932878649893058) (lf 1008908577555529786) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029942616135) (lf 8781541968785162420236) (lf 61029942616135) (lf 61029942616135)) (lf 3440973)))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 3020202019) (lf 119852807929880) (lf 3020202019) (lf 3020202019)) (node (lf 57729796874311) (lf 8412616123096857378880) (lf 57729796874311) (lf 57729796874311)) (node (lf 1044962122311188646) (lf 972865490374623252) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 112710479093893) (lf 9328558104) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 85767679016988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 112157300260940) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 6272613645666841002010) (lf 974899) (lf 974899))) (node (node (lf 83417800140907063963435012) (lf 102261695397899) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259559) (lf 8265060173910305767468) (lf 12819259559) (lf 12819259559)) (node (lf 12618104422856248672278) (lf 792710508485935116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248821441) (lf 8560199067492894195748) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 900805692213133336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 125351037157428) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961617) (lf 8781316788803793485836) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 1071984267011932264) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 7084324429206577840156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 1026926274868330560) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032805) (lf 882806691967041556) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695889) (lf 837755296490422283) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 981870487788011548) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 125351037157460) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 8781415875692177211418) (lf 991349) (lf 991349))) (node (node (lf 10604437650) (lf 1026930675532202056) (lf 10604437650) (lf 10604437650)) (node (lf 11585104751532957843482) (lf 8486484153190006341676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825607806998102042) (lf 792721503199559712) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 1044936279760633894) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 1008900880973791256) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 126450951569460) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 7305631306099873546252) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 1044953874765250640) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3539307) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 981870486713958428) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8412634141893413404744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355992209000575549514) (lf 8560289130689348747284) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10805715085) (lf 1008900880973791243) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1008900880973856812) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 1026940568519524438) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153058410180968664) (lf 972885282389524512) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 120409073885339) (lf 136347495596039) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 900825483422728244) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 101166210834470) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 8781695107665167712298) (lf 3424537) (lf 3424537))) (node (node (lf 87046201075363972919820304) (lf 900822184887795736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 9150485882748046737466) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 8560081960708442816524) (lf 128108474425541) (lf 128108474425541)) (lf 3211591))) (node (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 837765199679471754) (lf 8043645193033766928412) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495239061920104516) (lf 8265123239698251857992) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407076245678) (lf 8560054944608236683286) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 123154631229492) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8265006130714777223212) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 1026940568922259546) (lf 5704933395) (lf 5704933395)) (node (lf 1941693) (lf 7305703376888051138596) (lf 1941693) (lf 1941693))) (node (node (lf 1279039888305635340) (lf 1035951066443415563) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 109958276907060) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 972891880533131312) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 918844280247222296) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 8412697184591615311930) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 65428391780423) (lf 1044953870201847820) (lf 65428391780423) (lf 65428391780423)) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 1008926169741606936) (lf 6778363941) (lf 6778363941)) (node (lf 1477237857751474244) (lf 918839882737614912) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7047274597) (lf 828752501322055700) (lf 7047274597) (lf 7047274597))) (node (node (lf 7526974222789667537028) (lf 105557411430411) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1035913683047972892) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1117004865827684428) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7674566195271317061658) (lf 811091) (lf 811091))) (node (node (lf 10470203538) (lf 918839882200645643) (lf 10470203538) (lf 10470203538)) (node (lf 104465954128038) (lf 94563772039212) (lf 104465954128038) (lf 104465954128038)) (node (lf 15034163400) (lf 134702523645972) (lf 15034163400) (lf 15034163400)) (node (lf 3260675) (lf 8560289139485441769508) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 1008892084880637976) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1008926169741606964) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191888) (lf 828744804203675660) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391797) (lf 8560181070686570725444) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3424613) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 774704903586414620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012101) (lf 8265123235300205346880) (lf 15638012101) (lf 15638012101)) (node (lf 860233) (lf 1044936278552674324) (lf 860233) (lf 860233))) (node (node (lf 1433759) (lf 981870486713761803) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1035947767908483156) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 1044953871141371930) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 1026932871938015243) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 9150593961442522431532) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1103509462792863776) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 1044953871946678310) (lf 3293455) (lf 3293455))) (node (node (lf 14966579351) (lf 105557411659800) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 7527136375461634375738) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 828752500785184780) (lf 15369789635) (lf 15369789635)) (lf 3375425))) (node (node (node (lf 13490069637) (lf 3441009) (lf 13490069637) (lf 13490069637)) (node (lf 58827831877675) (lf 85769020932124) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 981894675970031688) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 7010456384819777716246) (lf 15906676941) (lf 15906676941))) (node (node (lf 1450129) (lf 94565113888779) (lf 1450129) (lf 1450129)) (node (lf 401453) (lf 7527109346167288709164) (lf 401453) (lf 401453)) (node (lf 114912724066449) (lf 1117015860944044118) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007723) (lf 8560226086891635212320) (lf 1007723) (lf 1007723))) (node (node (lf 6862900449933387776138) (lf 126450683002891) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244511) (lf 981890277923356724) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034775) (lf 1044931878828441648) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 972881984928333872) (lf 3277083) (lf 3277083))) (node (node (lf 106113677893777) (lf 981886979388424216) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 9150503897146556252218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 1044936278015803404) (lf 128108474179749) (lf 128108474179749)) (lf 3342663))) (node (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 900805693018800156) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 9150566955237920948296) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047094321) (lf 909828289865531414) (lf 7047094321) (lf 7047094321))) (node (node (lf 14161207443) (lf 7113965579) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 7527172396562072010796) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 9150621011627589025888) (lf 6107586579) (lf 6107586579)) (node (lf 17248805055) (lf 8191147092427720228900) (lf 17248805055) (lf 17248805055))) (node (node (lf 88521223397517) (lf 1035953265466703883) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 1008918473160097844) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 909834889216999492) (lf 3309863) (lf 3309863))) (node (node (lf 6644097059) (lf 1026930672914726936) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 8412724206189379584058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 8559964871516177481748) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3342673)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 1117012562409111576) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 981890277923520576) (lf 13490512069) (lf 13490512069)) (node (lf 8121032807) (lf 6494019607249497178132) (lf 8121032807) (lf 8121032807))) (node (node (lf 385041) (lf 119852807421963) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 1008892084881113116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 9150566957436944203852) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 828753601236353050) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 1035933474257109003) (lf 1237015) (lf 1237015)) (node (lf 104465551376534) (lf 94565114216492) (lf 104465551376534) (lf 104465551376534)) (node (lf 136354476007624) (lf 118757188919316) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 972874287675736102) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 1116978477548142616) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 1117012562409111604) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397715736690848) (lf 7231817308207136849932) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522869) (lf 8560289157077627813956) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1220741) (lf 3359079) (lf 1220741) (lf 1220741)) (node (lf 126455515504802) (lf 8486276978811053899804) (lf 126455515504802) (lf 126455515504802)) (node (lf 15638143177) (lf 9150566950839874437184) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899593) (lf 8560172037099036901396) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 1116978477548142599) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 1116978477548781596) (lf 12819243183) (lf 12819243183)) (node (lf 6510223439) (lf 1035951066443415636) (lf 6510223439) (lf 6510223439)) (node (lf 7986798679) (lf 6494001599448057430048) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 1117004867103031372) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 900822184887795764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 134702523777060) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227925) (lf 972874287944171562) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 5771788312) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 864793390150582330) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 828753600296828940) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506497))) (node (node (node (lf 1638532) (lf 3359091) (lf 1638532) (lf 1638532)) (node (lf 90068884478223274941366282) (lf 837755298369716252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 109958277005384) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 7010483406417541988374) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 105557411659787) (lf 14027202705) (lf 14027202705)) (node (lf 4362477585) (lf 8412553061706957799468) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 126450951569494) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 8781695102167609573408) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 1432179320012783646) (lf 1116998268757737524) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 105784551419033653416149022) (lf 134705745166440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391773) (lf 7674728336952530599984) (lf 3391773) (lf 3391773))) (node (node (lf 864779649745649808) (lf 102261695397912) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 1026922976333430842) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 8560172032700990390284) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260747))) (node (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 8412616103305648078876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130305886871693) (lf 9150593976835685220424) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385142991847472) (lf 8560145016600784257046) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1220629) (lf 136348770959412) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 8265042159511796252716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 46734814781461) (lf 1117019159479009382) (lf 46734814781461) (lf 46734814781461)) (node (lf 17181687998) (lf 1044936279626416164) (lf 17181687998) (lf 17181687998))) (node (node (lf 103914386186381) (lf 1117019159478976523) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356162593) (lf 119852807913524) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 7010429357724455305228) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3457321) (lf 1071965575314260038) (lf 3457321) (lf 3457321))) (node (node (lf 15235063971) (lf 981896874993221656) (lf 15235063971) (lf 15235063971)) (node (lf 113263121064130) (lf 9150611983537613340730) (lf 113263121064130) (lf 113263121064130)) (node (lf 131407277777063) (lf 7674539170375017906196) (lf 131407277777063) (lf 131407277777063)) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 126450682986520) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 900825484362317888) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 7231844334202947633172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 8412634117704157593628) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 9150620998433449492552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007735) (lf 8560226081394077073430) (lf 1007735) (lf 1007735))) (node (node (lf 46732801155093) (lf 981886979388424203) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819308711) (lf 918828887621337132) (lf 12819308711) (lf 12819308711)) (node (lf 52232641372183) (lf 693631316683603980) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105537) (lf 7674737337554715590692) (lf 2105537) (lf 2105537))) (node (node (lf 8117288054694580748428) (lf 85765396856856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421857) (lf 136347495596084) (lf 106115691421857) (lf 106115691421857)) (node (lf 141302345490649) (lf 972858892767887372) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 1044949475108126800) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 1117019159478976536) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270279) (lf 1116998268757901376) (lf 14564270279) (lf 14564270279)) (node (lf 7047258185) (lf 7674638249566820237332) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187979) (lf 136348770959384) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 8265123215508996046876) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 1117004865827848268) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 7674611231267590848538) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 109960491614280) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 1116987273641639980) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 909811795379175450) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260685) (lf 936849888703545382) (lf 3260685) (lf 3260685))) (node (node (lf 10805829783) (lf 918828887084204056) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1035953265466703924) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8559982881516640485388) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 1044953874094161990) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667527847972) (lf 900805692213329948) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 58829174300739) (lf 918844280784126024) (lf 58829174300739) (lf 58829174300739)) (node (lf 136355080077512) (lf 972891878654083092) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 5436088337) (lf 918828887084204043) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 94563637559340) (lf 12819226791) (lf 12819226791)) (node (lf 5436416017) (lf 1117019159478976596) (lf 5436416017) (lf 5436416017)) (node (lf 206716307144808) (lf 8560081971703559094304) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 120407194837147) (lf 125353654517844) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107357) (lf 1026922976333217844) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 1044925281758674980) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 972888581595545642) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293649) (lf 7113965592) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 8412616119798322495546) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 8560054939110678544396) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3227973))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 7379562406379015110684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921869) (lf 1035937872303800392) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833839) (lf 828753600967917590) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5570224147) (lf 5771788299) (lf 5570224147) (lf 5570224147)) (node (lf 105564995960976) (lf 864785692092792876) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 1008926170412744794) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 8560054952304818077732) (lf 2007261) (lf 2007261))) (node (node (lf 10477894764999764770828) (lf 1117012562409111563) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581247) (lf 1008916274136809524) (lf 1581247) (lf 1581247)) (node (lf 15101321435) (lf 122060287205470) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 8560181059691454447664) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453062800) (lf 981890277923356696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 918844288368394372) (lf 1035930175722405946) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029942616103) (lf 972888579582279692) (lf 61029942616103) (lf 61029942616103)) (lf 3457357)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 123151745466392) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874309) (lf 8486403099391829803072) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166769830) (lf 8560009907512451268628) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112711552835717) (lf 102258473893895) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 981870486714220572) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1117004865827668044) (lf 5436465227) (lf 5436465227)) (node (lf 1007715) (lf 7010483408616565243930) (lf 1007715) (lf 1007715))) (node (node (lf 83418980732527781374738436) (lf 102263910383674) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259543) (lf 8412634126500250615852) (lf 12819259543) (lf 12819259543)) (node (lf 12618104419007622332438) (lf 720657312494387220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 972891879727824932) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 85767544340504) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744801) (lf 126450683002932) (lf 141300197744801) (lf 141300197744801)) (node (lf 123709890961569) (lf 5903633720499123699724) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506477) (lf 972891881472655422) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 7379472334386467536924) (lf 125355869642884) (lf 125355869642884)) (node (lf 14027399365) (lf 1035933474257289280) (lf 14027399365) (lf 14027399365)) (node (lf 7047258185) (lf 891813891221798932) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302667) (lf 864776894657298443) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 9150566931048665137180) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 126450683002964) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 118759605092378) (lf 958565) (lf 958565))) (node (node (lf 18143619768341) (lf 1035937872303685643) (lf 18143619768341) (lf 18143619768341)) (node (lf 11585104749883086422042) (lf 981879283881033772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610379350219) (lf 792721503602212896) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 1071957877524906022) (lf 3211535) (lf 3211535))) (node (node (lf 12819095707) (lf 1026915279751708696) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1117019159478976564) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 7674566187574735667212) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 8560289163674697580624) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 25841543503907) (lf 1008892084880834588) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291233317385788735498) (lf 918844282260521032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549482) (lf 5903651740395191353366) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 11879456909) (lf 1008900883859898412) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 1026915279751774252) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573325) (lf 1035947767908483158) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410180968632) (lf 972886381901168672) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 102815008776339) (lf 136347495596043) (lf 102815008776339) (lf 102815008776339)) (node (lf 864795044787617948) (lf 918839882200645684) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832738461) (lf 101166881923120) (lf 14832738461) (lf 14832738461)) (node (lf 3522841) (lf 891813893100847152) (lf 3522841) (lf 3522841))) (node (node (lf 106113677910173) (lf 918836583665713176) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734412128261) (lf 8043699252721969889338) (lf 46734412128261) (lf 46734412128261)) (node (lf 130307497681061) (lf 882806691430170636) (lf 130307497681061) (lf 130307497681061)) (lf 3227975))) (node (node (node (lf 1400971) (lf 3473785) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 8412697192288196706376) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449944145) (lf 7305703369191469744150) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161191059) (lf 125351036878859) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8412580083304722071596) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 9150612001129799385178) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 7453277329477995986980) (lf 1810621) (lf 1810621))) (node (node (lf 1279038238836817932) (lf 123152416636939) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 1117002666804314164) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 8560226095687728234544) (lf 3211559) (lf 3211559))) (node (node (lf 3422855203) (lf 109956800512024) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 8486484160886587736122) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 8560289126291302236172) (lf 61029808136231) (lf 61029808136231)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3162463) (lf 1138821) (lf 1138821)) (node (lf 3557072901) (lf 1026940568519524376) (lf 3557072901) (lf 3557072901)) (node (lf 114912455614661) (lf 918839882871832640) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500755045) (lf 7453223277486374420500) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 109960491499544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 85769021194268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 972865490777276442) (lf 811059) (lf 811059))) (node (node (lf 10000416900) (lf 105558753935371) (lf 10000416900) (lf 10000416900)) (node (lf 104465954128022) (lf 981879282807242796) (lf 104465954128022) (lf 104465954128022)) (node (lf 16644833497) (lf 1103489670777962516) (lf 16644833497) (lf 16644833497)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 4228128799) (lf 4228128799)) (node (lf 7121298999747529801888) (lf 1026940568519524404) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8302034753247350751392) (lf 8559964867118130970636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424565) (lf 8560199085085080240196) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 11745419427) (lf 8043555121041219354652) (lf 11745419427) (lf 11745419427)) (node (lf 128107668971721) (lf 8412697187890150195264) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835916005) (lf 7453367392674450538516) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695903) (lf 1008892084880637963) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 1026906484061798428) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 119853881704532) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 6125057710773940551712) (lf 2007269) (lf 2007269))) (node (node (lf 50031738724379) (lf 1035940071326973963) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816351084699) (lf 9150611975841031946284) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1044923082735419424) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 828759099868315690) (lf 3326223) (lf 3326223))) (node (node (lf 14966841503) (lf 109955995041816) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 864793388674187322) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 7231862344203410636812) (lf 15369789603) (lf 15369789603)) (lf 3408193))) (node (node (node (lf 1179780) (lf 3457393) (lf 1179780) (lf 1179780)) (node (lf 58827831894059) (lf 1116978477548339228) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416439491) (lf 1008916274136907848) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 8559982887014198624278) (lf 15906676909) (lf 15906676909))) (node (node (lf 1712273) (lf 1116987273641295879) (lf 1712273) (lf 1712273)) (node (lf 35737416605713) (lf 837764094328520748) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 1035953265466703958) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 8781587015776552484896) (lf 1007707) (lf 1007707))) (node (node (lf 8043492070650799079562) (lf 126453166162006) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893935505438) (lf 1008911876090232884) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034767) (lf 114361558327376) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 8560145030894435418160) (lf 3293467) (lf 3293467))) (node (node (lf 123705863938193) (lf 1008908577555300376) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713432342723) (lf 102260353433658) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497435301) (lf 8560145011103226118156) (lf 130307497435301) (lf 130307497435301)) (lf 3408201))) (node (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 900805693153017884) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8412724213885960978504) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522337872) (lf 999900282413105174) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 12013756563) (lf 9329000500) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 900814489111822380) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1117015860944126048) (lf 14698569923) (lf 14698569923)) (node (lf 16040845503) (lf 8560081973902582349860) (lf 16040845503) (lf 16040845503))) (node (node (lf 103914654638235) (lf 125351439925259) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564847) (lf 1026932871938015284) (lf 1564847) (lf 1564847)) (node (lf 53332689952801) (lf 6272559594774731063308) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375401) (lf 936856486981271620) (lf 3375401) (lf 3375401))) (node (node (lf 11208532131) (lf 1035937872303685656) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1008908578226700346) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 6272586620770541846548) (lf 131407277777123) (lf 131407277777123)) (lf 3375445)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 1026943867054456856) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013063) (lf 1008911876090396736) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274569) (lf 828755799856988180) (lf 7047274569) (lf 7047274569))) (node (node (lf 647185) (lf 119856096296984) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 1026906483659030556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 9150593979034708475980) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 6494019610548032061466) (lf 2007251) (lf 2007251))) (node (node (lf 47830433718291) (lf 105560230330379) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711688377) (lf 1116987273641623596) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1103509461987557396) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 94561490010136) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 1026943867054456884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9445746396616225063072) (lf 7305604284502109274124) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3359035) (lf 972888583474593862) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 3288653861) (lf 774704904928591900) (lf 3288653861) (lf 3288653861)) (node (lf 8560262142083443769540) (lf 8412724209487914467392) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 972886381095862292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2214731789) (lf 1116978477548142603) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 837764092583641132) (lf 16040468655) (lf 16040468655)) (node (lf 5436448841) (lf 123152416637012) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 828753601639006240) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 5772050443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 102260219002932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 1103489671851704356) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162391) (lf 8191147095726255112234) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 119852807651352) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 9150449853951027707962) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 7453232280287582666764) (lf 1876069) (lf 1876069)) (lf 3522881))) (node (node (node (lf 1638544) (lf 3391859) (lf 1638544) (lf 1638544)) (node (lf 90068884532267569981440010) (lf 8043618171436002656284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981896882577490058) (lf 1117002666804412488) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960551) (lf 7305631311597431685142) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 109955995041799) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 837764095804915756) (lf 106114751783085) (lf 106114751783085)) (node (lf 941365585509941392) (lf 1117019159478976598) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105581) (lf 828753601907441700) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236565) (lf 1008926172627337306) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575611) (lf 918844280247222324) (lf 12953575611) (lf 12953575611)) (node (lf 12913153249393756454942) (lf 936856482887630916) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 972885283463266352) (lf 3440925) (lf 3440925))) (node (node (lf 1008894837821505680) (lf 1116994970222805016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 112713432342661) (lf 102261695610938) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074083391570215076) (lf 7453376395475658784780) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667))) (node (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 8486403079600620503068) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 8486529204579442917448) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317119488048) (lf 8560172038198548529174) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 46732801122323) (lf 864793387331960843) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716796102272647188) (lf 8412616112101741101100) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650685304900) (lf 134703731400778) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140753462083774) (lf 7305793448880598712356) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 123151745450036) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556703776) (lf 7231790286609372577804) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522857) (lf 936859785516154954) (lf 3522857) (lf 3522857))) (node (node (lf 11476983971) (lf 1117004865827602456) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278210) (lf 9150620990736868098106) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 128108608413863) (lf 972862191839690772) (lf 128108608413863) (lf 128108608413863)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p33428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17622f0c6b70bc1177635b85dc8bbf1adc2ef46cf8d6a1b3a369c6b50da53eee0368fba82af01b40ab415580da0552801c3b520053fc601f8ff09fef035c7fb40598082016288bc7050de14456165909aa2271954378478d8f32061e42c878c830b061c3778184a223196414c510f8cb21202886c1ab0b12077a3d8c58903c11eb63a187ac8ee3207c3d8439f8ee221943d64397873e1b8c1cb47df8f661f7a091c0e1025e048a885c29f2213033c173510780da06c487a510584323f2a881c1a7017544060fb822a845307dc11447818f02097a80fc03f203d3f460378fd0a1ff00fc02d45238a463f4a399c4b10c21029639980a4a1fb00ec7fc477380761dca87dc03f1ff143e606e84a5017543de2778fd8a1eb0374879c4a7017543c600d8056a1df04b400c8ff8a1db216c3e087bf0709436e1d590da8227012c08950eb81ba439a874c7cd0fb721dc3ed50e780de0ae405d445d80e2117283bc0a520ee0492872c0cf21c511860388460a1c70aec05d50e1815a02e417250df815a0b9a39bc7370149437605480b505c9436e325844e8f5f0294399884f0f5e0d5a396c72d01494366193835c90bf21f442f869aa1af012408850d5909e1eba869c2bd062941c600a80a520e21c423c2c81f0f09434609681b3062941d60379074a19f06d409650cd87160c8259fc10502062cfa864c19d00ca43223e3c8650f8d432e0d3812c8fab1ecc3ea50c986ae04f43d8881f0ead1cbe39780a4a0e70c9c05290730279096e193825aa18f13bc2aa8526a17f02d485f50c580ce096a861c0eb031d43061698384a087410c3bd47a190fa1e8243dc87d10f61b6a85fc0a905cd42f601e8ff8a17700f480f50b981b20b9a3fac7f50f661caa85bc049022d1ca63c2881f0e5142d615d82e6a16721ac3dc50b19336271c5c2810514a9266e4cd8103020e2a5a4cdca090212266a857c28d05c91b0e36190ad8db621a443e887aa1571e643bec8590ef942a6054907c8e3f1c7c3ff50a789c615ea852ca6302122f7a406c87d1019428e16d837e90d721b443547358e6a02923fcc87d0ff1428635982ed05f9427e0ec839ca13b0bb417d509b895202ea840c0cb210142660fb8224a11f1acc176908e8f0302948388780a03b00fc80e509783e217bc11a509590ca1dc2849c04f0245424602780a520ee04a2847c2fb20820caa3cfc8870f3d423635982fb20ae1b0a391c8770e453f4e34d86db1fa62172845c5c520031a6c8008830a11321dc3c0508783b20e82842c19302c2420e052807d0e5a21d4390508180d600ec04947318e6202923e7c8650f9d41fe1d5850707f13fde01f8ff6a0fb00f402b507b80e241e625180ba8e8721943a150778e862194398473f90ea1cfa3aac84f0ea91d4643b8750a0eb07e413647cb90ea1f2a839c75120e321dc397506f8ece072a833c0c503920294833876682b301b40ac47738196015a3a2c745109e1dca39dc8770e754006443885c845f01bc117477580e2400238cc7190ee941b601d8056908b21f4422506b819e0b92117c2c304d1089e113801b045d41a6219805c82b701b4078815aa0cf21d43965065858e418e0fb823c90af19e438ec71d10ad418600e802904493f9e0208fe690f321e436d505f80da056a820d0410f3d080e10082030d5140ae1a5854f20551c7e38f8870a0bb06fc2bd505b810e122a82cc13702d5415e434879590fa1e5238dc86b0e361ee41bf50558d62139c2805053838a26ba828c6bd07e2142a822c6db0afa411443d46d18d6a1c2c18f86d0a09f07ec015504d838a15ea825c1c50701412616d8fe4a08f1fe4822c87d1045410e38d87b8a083221c3c9479785fa07f636d81fd0f2d1b1635686c4a07f1d7c3fdc86d0ff5202e40588870eb540f63fb903b910e202a81cc1d90b3d40de28587f71007221c401503586760cf417b8266a0671d7c818c86d0f2d16f601280270b7940be2a7808703ae062a816c207058a099a815c1d5010e062a814c34b0de109961618264904b0b0413344e390d621b441244db89b602b427150278e061b3a812c6b109ce13fa811c019004e0f9a810c3610675407e06a8056a03b10f402e501b80e212ac1da84609943328430a862519493286651861d194140661a2833ea02f02a40568572a02b06d42b947ab90ea1eaa809c70720230d24378500f815a02dc0ef500d8fa2402e4278744a01302cc01550078d5e172c802c6db106a07f6436887e83f707ec0fe86a8a00712ac1fe5001895a11827ffc4b501753ff62a584869ff706ac2b94ff981a6015a02cc0d30866016240bc875102d079e2a5848a83c3079c05481e09fef10ec02d4ff58d6a1b427f9c4a709c13fc606a805a9fdf10d402d4fed872a0b9a7f5c1ab03ba077c38685830de13fa6252842307fd3f9e06b842f00b13f9636d837f10f621f43db4fe38cb21a7c7f0c54f1fbf0d343784fdd8d3e0d2c7edc54f0de13f6636b84451faf14947eac6db10163f4e44388789fa30b141344fcf83fe09927e6c6d7088a19427e5c6ad0d861714434883390fa20ca7e4c27b1f8f1b6c3c6885911013f1634f86591f87152c3784fc18dae11142954fbf89a2136405d4fbd8d5a1aec3624fbb81f2055a7dcc6ad0d8a1a3417d4fb785b219fa7dac6d70aaa13bc29246c18d5a1b027d9c4bf098a327a208c3f10821) (ReplayFast.packedGroup 6 0x22e40a685171a5523c63af876510d6234e36d86870d891d860318067230a0d143b088d311e2061c1098280a33f467c36c806500ce46924bac06500ce25d448586d911e21acc67f51a591e233fe43c82ed0f3e0cba4bad18b0a5e46844b1806906860d8437886fd0d561ad435086b712fa40844ba89550a6e1aec3128cff0d854686297918b234222e436b806500d2469437886ab10f2252481d917ca34b1b5c0328069234a469c29551a580ca019c341869910f21b6c3cf8765065e460c48583431239468636b852f2316019403491a1234745f44a451a180ca019c40a903b0f5221e434286ab065e1bc41a3890a8a5f14bc8d288b88a5f14bc48e806500d2460c3b0875b0eca1f9c81d91a312c61b5c29586830db514be03280692342242c1b086fd0aa646a44b185470a6214bc49b8d271a4a46ae43e919aa353019403486d70a52469e409919f10c5469603280690a92153c4a48963126e45f48cd87e71021468636c806500d2019c8d0832d065e0d4434286fd10c221e42a987e7207614a44b191a3a336151c49b51a18f521b6c8cfc6b112914676176832ea33307e4133518ba31646648cd89370caa25ec8cb8974a33701a40319188a33301a403387e712f61b54329868110c1465e03480672301462e0348063109621043f4918b232b19544bd89750daa464e3578860a3231bf437d8339058a12d4336518f90d6211a8c6d0ad0d89462e49b9189898211ba8c3c2cd03720e728c1c06500c6460a8c2c06500c60d1c45c9183838605b28c0c5a50ca545fe257866ca2fb13a4295416980ca01a4031816908de45ee3f38760a2f301ac06680baa2ef006411251758a9e40ac1a580bb00d6062a8b9c6ed0dde12028b8c5470a8110661d6841907f945be0238094a2db117423083af03cd45ae024822aa2d31c8c3e651678356036c879484f809e141c427900d02514596017804f017e458409191638e7e1c828b0c16500f5457e154837d06ad457635b822a8f5f0aa41be87ae9bd315340c74ddf9bd217bc6ef515b807602528acc2bf22af12a43365155835a03c40aa51538cb212222cec5351f75165e2ce86e10b2d454615e82e49fdf03540208feea29f030c019846b00fd45360aa815901f214ea8a5c2e50172137a8a4c043022d451e21c805ea28b147c2b946018c021aa21dbc3b9076e1aa2839c067055e41ca3c0c067055e0c9c3c051438b26136a8a0c3b307cd44fe2748524a27b0374173513b89261cb22c5c58b03c944e600c8056a0df1cfc837513781ba137a89ac38d057a42e2899c327033a04f2898c2bd036e43d27ffc1b71ffd44be1d283f2a22b06cc88a4769839601f43918768a25b12c42024fff85963ffa895c4b1080544a625883fca24f009408b512585da0ca2891c46b00f944861f486551ff9447e25283fc852b0bec3ca87b706fd0a4e14a82930de144763cf8878a2371b2c28c50db8a0e04a2854c72d20dd425e01f8056a11f17a4842c3a507e90a6e3df86da852f0a6c3768296a0ff1fb4265506da00a1722417c809105d3fd681d8524910f1b6c3df838087670ecc1d886a8910b067c39648838e063fd2440c863105215e243fd0a9025921f63f4886290ef03a409648758d961912436c0bf2109096e033825a90cb01a486d485980a6425a427c49920fd048e0ca81229093035483648438db2423a41fc0490449194636a86508ca71b54329464f8daa193a326c6d50c9914b636b852c8a531b5c29445258dae14922e3c6af0b8d172635785c8827b019409e407f80c601fa041c06301050976033825c827f019409f414180ca05021fac05307e901ee031807a889b01a422643f380a60fca1fcc05307f10fde02983f6846b014411a4129809e04a2092c04f0249049e0278126889701a4225407d80c601f2040c063010120d6260846c85ff1acc17f42fd8d660bf2180c6b30601141635885048a071ac428145018d62140217dc6b305f5097e033825e889f01a422743298db20ca2295c6d70a55149e36b8526865f1b64197432d8db20cb2195c6d906551b1e35686c689ff1ac427f45cb8d5e172a2e1c6af0b85171635785c4905721b441f480790da201a3bdc86d0ef51d36436874c8fc721b441a47c190fa1f8a3c4c87d0f111d7643e875c8e272194389473d90ca1cf2396c8750e591c3e43a870e8f7f1f043df47a98f821ea23cec7c10f391e463e087908eff1f043bf47658f821d923a7c7c10e9d20a64158828902720ac4094809905620223ffc82b0ffd1fa641587e88ec720ac3b1484190b2212241ec85910811f9e42c87e68fb321643ec483790b220da38bc8870e2d20864438842903f221c41e47b38f6620823e4c7b30f9116c640f85b0903b213c40e476d909e1db2388c8770e211f1643b87c48db7221436d486391061b6a430c8810db5217643f86da8d37218c34d482f90c21a6a38bc85d0d3516c641785b0802b1c5c00a47158e2a0052389c71300291c4638880148e1f1c3c00a5119864e06741578356a13b1acc84e50c78dae431a816c06f20592096037882484cb01bc13250278d6a409a22cc07108b1026e035809a812f01ac04b45db8d6e176a22dc07108b5117e038845e84db01bc136426780de099a134c06f04d13f3e0378fce84d701bc13546cd8d6a1b3204ac06b0129024e0358092813301ac04c45d98d6e)) (q (ReplayFast.packedGroup 6 0xbea97ec2350e8a04a28eec34d23b94bee2a4814d03114be63ca82fca5ef0d841a1839ca5eb152437852f3820e4ba4978d24b21414bbe32b85e0a5db16cc30652eba54a469a417c6bd105e4142974c10720a948f6374923ca5cf10f402f515f832e457a972c26d04ce4b8e17892e1868a0cea96fc1ad02594b4601d92d0a0d3010483452dd89660ffa96dc0b7015a0792394c3af08b1001629a905e80070c9c1398005027a000c0078728800b1d5c3aa87850e4e096c002807a9fb70d1c7ed52d98a420502394c2a50e514b5e0cd80e502514b561de86a8a5a70ab411a417980960faa08dc17902354b46065805a926f24dc36352cf83b6135c2cd52cd869a062c6f492cb81d6417a964c4af077a116a963c92f25554b1643088410c994b0e4208810a58320843c952bf826a0caa8f0c34323c14af695e92bf132e041c54952bf8206042450252bd938629440828b80a57721a441985c2a573202c0b652b786861bc295ac6b90d8140463869010a56700f402e52b187964abe2d285c2a55b1a2c346924ea55715342cd52a986ce491284fc6ed0dbe427a953c1a923e94a9631392a3879646fa950c6ed0dd6062c0c48043012d4a1e2d99286a53f21843f38472a39b16948e6864c90fb21f441a529d8cbe169c326529b869a1964048829ca05f152c26b8087205e1bb4243529987b20f840155297859a19e294ac20b24cb1acc93252939e2e3c943258f2ea5231f8c42a528d8d664a32947c70b0d9d4a3642e903105f54a2e7a28dd504e63d4a890c07100d6008c00b912109054a260829054a50f18e42ec528586a21bea941c2771b8110de2a38436a503168c3578fd2a4ff01c403685490a7d49f62a7843780e201ac93e84370862120a93ec0b3014e01c40358023002e49f405980a700e201ac32a922aa4fb13841f48482a4f747dc2bd527989a6167a93bc7ff09fd49d6035801f002e01b408b818ca4e7087484e52718a9e121a937c5730dfd497e2a2925ea4db1e54850526b85fa49a63ce88730d8948ce035806f053a0a5c32b9232a4cf20dc3cc525d869601ac036925ca39f473c36d526583fa4272931c6ad231949862d285c4a4bf01c403685670a7d49762a681d90315496e30985daa4b3111432652578c52171292ad24b24a1494e2228524a4a313a4280524f8a02493617e924b8f3a2002924c06b003e005c03681170309491e2778fc0a48b1c1c37e52438bee1aa2920c8610e3a19da91fc34900d6005c0378021202648f68ae829ea4770954197864f10821e9291cc85710c148de43088370b8548d6420864ea467005c010822aa4632474327522f90c21c7433d522d8db221ea90ac6d9242948ae2708486a4530bb43cb471f8e3e14026d1c16502be368a913c0b1014e0b92912c71d10c1462e8c5885ca447471427f52218d5a1b04434921f906621ec34785c4a43b058c6d8521b858207fc11e52198576418a90bc047012d485612a88790f3e0ca2909c205040e1aa2874c6a9040e0cfa227d0e9089d484603484990e59483e06c920d835202ea905c0d9241306ac05d52078966100a7dcc86b1f71481627485268b9316942e4520388ce11946bf520185b23f928ffc67923fb1c7443751fb88ce01f2862c52108951ca6139807b0e5243128fcc4e91fb147de4148862a3eb01bc16180baa3e703dc82f5077809e41da8f8c04d005547be38286f8a3db034c02d51eb8b721aa28f4c49f0bca0fd28f3c0b9015a08f400d805aa3cb0d44126833885230a44174c0cf012d0b8e17480ab05c5478e81887b8a3c30d7c8efc2f1067147762a78091031d476e3198629175547663108678a3af168c2e251d5903e20c2845c5a32115474e38586f0823703ac0aa41158236006408a51d18d6221828e7c76502dd47362e187e3108d0fb6359886087cb0f9400e83eca397218438e867ea393034404b51c7808e11e41d783e6a38b1ffc43151c38796170a8e0c7e708e146fe3fc88330b861a5427f51bd879a11c28ddc06300ce242a8dcc547012246de0a6818ca36b21e44108650a36721844208652a3631a8c2ed85d9009a0ec41f351af8f4640c485051ad83b20e6a8d2c549234946a63b18862a34f208c2bc51a5829a14f28d1c5b7005546863ff919f90e21b128cac06500d245f4274880f23171fec28050b387ba122a4bec1c50afd25ee2db85b5005525b628084ff01fa0f040c7848b037212dc2bf452f92f614bc36a870312fa1ab4034806710f221ec410886912c7194c45cc6890d8914be4bd88b910222104297896d2166258c2b3806900ce19448c2c65d0df142ce36b91a71171255603480670ca125261a286f0926f42cc1c0492f83ae074405d490b85b209fa296c4ef0a5922e6297896d117201a403180671216258c2b38949126e255437e86f9059619744bd866d0ca212a4423884b0b2a21ac3f4846f097e24bc2888fbd12f934ae084816e929314bc4b685670df214bc4b68567129214ec229866d12eb0b2c37e49498a5e25b42b386fd0df20b2c4a484530cd92526297896d0ace1bf437c82cb0cba13944a4806900ce25ec33686510952211c42087fb09fe0f048ca8480923b2104430490b80ca01a48d148b980ca01a42a291a312c51d861a883808d571e7c3ad452fa31615d4032852f2342258c4ba891d233e242c3b086f10d561ad44be88f12306) (ReplayFast.packedGroup 6 0x1c1c9be400583620012683c1b10b3924d638186fa91970b047e7478f88fa0a2c3c780970036007413380b908b5231e34a852a904f053429f47eb829a14f4353833e8fcb0194033919c8f1f02ac05682670052116a237c4b5058a02ea0b4c27d02d21f943f387eb0eca232c03280690aa61e3c237852912ca468445d938d104e154c46588c708c61acc0328063098215f443081b91a4624d468392a101a234a28d0c8cb00ca018c0b78109129545ee26085788fcb232c03280690aa61e3c237852912ca4e3c463446f9196231c37586df00ca01a40318811102a1f9c3b2919b08de25bc25b87e50b3e06e40ec91a0926b232c463814d0ace46d48cd896e8f1f1e3c9c488cb118e22ec49a86d712ca159c8bd49359196231c35986eb0dbe019403480630db621843b287e702da460c23781b912de12dc3f2859e8f1f232c46386b300d2018c3c789351a4621843f38471079a252a691c06500c6019c36b86d912ca24340a68d230516341a3c7d3891196231c46a91bb0f1e061c3f49385271f466c9c6c56712dd4e26465891e82d309f40b4938d2712232c46386eb0dbe01a403191b5233611bc4b784b70fca16528dac7e723694e3646588c71176247c9c6917b92de466c8bd9182a71b231c37586df00ca01a403187e50b2a166425b81b908de45ec0b65389918e118c37586df2712053429e853f09ee116c9c5c4af0df14e2646586b300ca01a44b286d710c6204c9c3d17d12954e1635989650dae21820b4c27d1196231c36f816912de466c3f391b506c21bf29c0c6b30db221828dac6b310c21b64486416984fa232c46386eb0dbe1f942ca8599096e06e40ec8168a34305b445d4931843a0a020b4c27d1176266c0b447e59196231c4a587e5126214444c088a1234225623f2c06900c612fc1e3846f0fca1fec8128958a3431aec8d092e892d7235449ac65712ed246e43586c091a3076495548cb918e234435986df00d2019c48d91970ca2194c32e86950df2232c2a986d510c23f643f389612336159c4b548cb8dbe1be42a986d50cae21847ec87e71196466c2b388cc923b18dc36783070c15246e36a89018d662472468c6d50d6601a403391b500d2018c0338fc704fe19cc43087e708dd231e35986df00d2018c03388d10cae195449c88c70daa247432886530cba1a5c37d8901122b3f1c13f490186a20b6448a9215120123469c086b30dbe018c03389350cb223444bb86d5270a09fc16c891b123a1b54032806900ce1944329865d0d2e21e43cf86fb065e0d8448453858daa3f1a9c0d387270a19649c08938a70f019c031821d05021e2c81887910d660bec34986daa70b23549c0d19726f7169442387e312c5495e178831492c7086492b490186c2240213ec27d12c6238c32c937a92c74e149c088ef00d2018c23787e11042258a9c2d38111de09f433986af00d2019c47a93838daa46d29c0c27d0cae4dee16a88c2a3b31aec3604963a32e23d213ec8f5270621343c8896304fa14ba4b1d383108a214c32f91d884fb4e0c42387e304fa230c32b865911de238c2d286292702170a13ed37b11f6018c033896304fa409c10a863711dd4e0e9bd88fb00d24a748cb852f11de18dc32b902712c6230a9c0c3cd11c94dee47a937b108e21ac36286bb11cd4dee034806300ce465c32988ef0d12195c36293811185258e034806300ce4dec47d827f0f161e1c435882112c54e06434878904fd4dfe1b086faa6fb0d9c37d537b863e1b7c031806711ba09fc9bd81870f764a141bf537b80d2018c033865d26f6230c13f87871042194447a537b8cae23bc47a91970c5221144298678a6f3186c10a91d6a6ef009400c822aa6eb0cec1a0834520594dce8c786c4a6e319fc8fe86c6a13300fc84c536f81a202629b6c2c50cd94b4e0f892d2a43b1c1437e4e97879a17226d2cda5243a3a5a9b5c6270c3e18c467c53698b6618229b3c0d505cd4d965b48c59021229f29b1c6350c66320a9b0ccc7079a32929afc6150c4e1894643535d9906187463f535ba52219e2002c0f900094d6621c92d0a2b7032c8ad5357874e119422552dd8bf64b72412c1ff10494d5607c853920bd4d4e06992e6a6a300e420785c107a928ee9a88a2b043228ea9a8c213042a29429a7c2bb04794d3606a92e6a697017c02e80ad269300741fe52bb8d72168c95d86c0a68f153c0c750ada15a1b1a9a2c6bf0a314d0e27484fe8ed300bc3b453418e361b1a8fbd1f70afd4cfe2c29144a67b14dc0ab533b89f61aa26d2c16502be369299cc8290afd4cde1c2857f266b20a43de53338d4e0c72998c1a30a0e0492849c1a32125467e0c086f09013151c243450b8a1620248cf532f8e4601ea996c165017e01f23b4c1650ed14cae13b807ea65316cc2ec47b38f661d22993c7bf06fd15863e8881d0ac14c963ce8300a0af1b0482b82fca647499c2e55321829a0bc419d5269a4d2428298fc68d05f907d60fa81f30e2d4c763e887cf20161cc40048124a63716cc2ed53198c8e19142d985de90db01944364e938fb61dba6d6c7950601367e6cf8e9302c636b26cfc16502be367a98bc6590122122a98ac3ab08954c4e43493118f2a0bea987c21921394bee1a392faa61b139c828530b8db249ea984c65720254a3e18f928ea60f195c37853058e061b32981c2db07094c068eb92ffa4ce))) (q (q (ReplayFast.packedGroup 6 0x177aa7ec6d70daa32da9d0c54f0caa02349d054fb8a9e195400e808d07c6508aa7cc2d504f548ae0358071014e02cc91554f789ce488aa7ac2f7067153ce06d905aa9e313042628b5ea9df1174a76c4ad095e5272a75c5a70cbe193aa74c6d70daa2e6aa6dc34729b60cec0d48188a9cf18c45b650ad8d5a42b2a72c33b067a01bc17b54e38aa64912a70c06d00de0cf2a6fc4b51ff5534e1a394b502920d1ca5a94d3028a04b217bc2f705f200aa81ac33d00de40d23cbc6b30f2d53761b0839a9f6f13147db54db8312063406681e4a9b31b5c36a8cf2a34f11148d348d390e6234aa11d4230911535e15c8266a06b1c1c1b09035067a535616286faa9a70bc41b894970639534619c902d0d51533e43c903b1f8153361d7845aa34f15548d38fb4a99707541ce548b86be0bc4a4554c984260bea9cec0fd2739531e306860b298b12cc1fe53eb8caa4faaa61c6b70caa3f6aa60c1fb044952fe09a852aa97b01cc13f54bb8caa4ca2a5cc799106e258aa5bc14d296b0bc41b8833aa9670934a58c2f106e20ce2a57c625295b0874a49d493244152ae36b9470a95321eca53c7b70709529632e8678a8a347841af9450a94709dc18054a18e0650daa4fc1bf24f5527638186f8a74b18943188c80a4d74e94343869324d5526e0df816aa4cf1acc3af876520621b6c34982fca3af499c8eb549989de1492a4bc8250671525619f833b0586099a9d2c6ad27491b0e35686c2a74b50d442e868d2749524e3469312a9230bc41b68338a91f1ad4a46c2f10d51522e096831ca9131acc43d4b1589de2c5238dc71b0d81521e1788340a8970b34a25548589de32c293bd277255d4ac61e592b124ef49dc41c548389d2139c668505b8a9e416aa40c3cd278951fe358887aa8fb4014957547b879a0f2c6275479820e1402a35c79d28d551de1e69222a8eb0f2c27f5473809a0fa2a38c4e9244551be1e691bea8db40c4a35c68d05f551a608393e4a8cf00941335465843a50aaa31c69d0c11518611f8d74a87f0424a1f85c8a8bf09348f0545d86ea1bf2925c4e72495516e40f8866a34717842ed83e32345516625b91f6a8af499c18054558f7e4302911c6b124455136358944d10c5514e083898ca8a3209492b544fa0621fec9f082fea89b1ffc974524da49a4ba2a25c1b9070918ae31592b0a893070c0de89c0a88f011404d47eb8a920d1c3f552d587764b52992d3250db551163ce82fea0430d0c1789020a88704249f254418386221aa1fc83910761e743ff943f05fd4f9695693e4a87f1a64281543d8946116aa1dc073054150e63cd879d0ffe1b6c3488502a86f0dc437e537da6fa140aa1ac6b3231950ce8e28504a8630bc48f5542f808210faa16d377053150ae36a85a5285340142e252c58daa1694962542782124652a10c0a92841509681f9054943f070c0de8a1ea8471184251848a93d327a4537542182ae02b4a0fc02708c1507631286271911506e1a491d2a833211c3f192aea82f1ab43578baaa82b070c262857ea8271c0c37e5411a63217829f7c0b5016e4fba99ad3350709469e40691a6a81f04d48ce540d804e007408b496d92da1b1aa05c1350315502631a8676a80f135405d540583720e02a01c6b50e121bc2a00c82110a14ffe1de8460a7fb0dc4380496d8a9e21a443887f9105225b29fdc4b70ced4fe638386f8a083410489253f78db248a63599228a7eb1ffc41c53f3895e0b149f748c7918e1a043418653258614aa463c879236640ec46353f1877a0ebc2ec4207840e07e42ed52858cba4a129f7c26d005211829b9c6b926e64a729f6c61d25694fae1ee9286a7d30c5c9f3c1ad01e2055a9f2c6c527c721a43ca87f927094f8634c8500a497492c28053df9f6a40f482a5313a6261b1a922c36124894f7643586c6a7b7189485653d990d21b1a98fc87b10ba21a4818931f0d814f5e0e18170a7ab46a40b853d38b46185491b53d1a7261402994c63726514f3e8e28502a79b21149e5c8530ced4f262d28962a78f40c418053c589d245f481e84fea78746fc43453c18212041c4c55105a3c60e12316c62d22094efe0d2839ca77b0b8415051d38d6a474a14dc29b07054eee05a81e489c7138c36353b9a33a410484e53b787e217c29dac10920a94ece1e59024a763134c2888594a75f0f742ef53ad87be122a9d5c3e30446177a9d4c2191c314e9e08486db23661e7434b82fca74b40c417e53a38d5a1ac45c353a187c6122a9cfc2190c52401a9cec20b060126560838109132946ce36a91b2a7371a1c43d539985b6472a9cbc2b905cd27a60df89e8a72b14149c9d24b06014dd63579374a723070c0b5538f838a261a9c6c1ff058209b29c4c109038638329bac6d526e94e16280937d8d320bf267fc6d919fd4dd62d291b2a39f1ac408491cea6af1aec8c653018db21b545a452cd8c2a4c0295dc54d2599000e154800291e31ab44785073833a41ca3c0c19d0f01185e30b92ba8ed302fc3b4523d8dca48f2427c1a3109d436615790d8a67b1a949ba532b80624caa890c54b22414b660cf92d8a247030c891520f857a483a8b0c02f22c146e61a391b884b70abc12d4865892e219242cc2b110b1209e2a48826a65b123c9ab531783624cf2950c02f265946d62a79316a34303c496f4fcf8c2a475a091c04f024534a61a190209a47) (ReplayFast.packedGroup 6 0xdfaa6dc54929b559a61a3833aaccf1ab49165665826e431a073c0e701c21402b31c2ed065547f68fe86c0acc31b6417687168e3f1c7c360565f8c0e58129d8c54b276143660ce90d8824b04bc09254dd8e0e5372afbc0912bed49e62a59278ab17151cac548d18e1a23429d5c65927554cae060932aa2c302fc8b0562f8e0625d2af6c5492bd9505e32b962ea63b1acca0b47af832e1eba242c04f2639120e24286eb090504960ca8124a20b441485054a390f621743db903129460e12a19c6b12865487e357921eacbb0b8416f80baac871c142a29642acb70d841ce82e1206959660de903e92eb25d437c5657807a016ab2ac66b0df545668ac86feaca70424850404b80960f9ab28c56d0b35593e82c9033a0664282b26c6fb058a535419e80f702ad592e0ed964487070b641c1564988a614ea81fc4e9020a140481f9058ac8f0e64905c2bf241559161b583690175427e38283690df60afc84f56438ace166aa6ec34329b959060e1857aac7f0a8414f82df04d94ef604293bcac7b010402e563b80d601c4244563980da01c42a056378196025a001c0c1000558d60d281e4ac670d2c0ec8de8ac6313a4281562f8b6e08842ed4207840e09b29ddc0ab277558b60d2905eac57063c0c580eb216d58a6015814929c9589e12a827aa5830954b0792c10c9d58960d88184842f085c84e561f849a4492941c06d00de0cfa79bc6e3031d3b8e79b92831dc53cf6038961e9dcb06dc19d4dc59b8a3cf46e582751de53716772827104ee3712772cdb904e63b92af6c14b2bd9588e02685d8a24700cc8915621835e417a8bbc02522ed587e1d7802a824b0384092561d858609b2b04d60915a5586e325825ca1a3434418c53a38d664e8ab0cc2c7047957d622a8480a013152427c814b201254cc2a050098a9257d429e845b029640220a3c1470a79585eb0386a8ac2b2084327561384264ee2b08c2ed2429583e109909cac1b0c64b05c0f50d5158265a582551761581e17982f50055137625384dcac0b0b2411e56039e963e441938eb4ac03052c2a05271812249c267fc6b319fd57fe0258116abfb1534a0155fb81da03bc35450b38a9e42caafcc2f5062957de2a79152abeb152429d55f385b619f2af8c4bf239557be49780bb010a4aeaaf6c4f90a7936b66d68852abd713142608c4aabd30b6c91c55e785b62d72af2c4f708b545b615f86fa88a33ff48b684510ee94c8e99182faa85f50bc02b55e3994a111467855e186420c6aaefc321063157763138b6eabb7169432655d986e21beaaebc6bb0d85575627484e71851572e1e695caa76f197c9db55d3842a4d6aaa9d55310f1574638485112b9f18ec36652798e12144493c5001a0023f3aae6c34706ea051419d55cb87963142ae3c3cd2b8d572641b9378ab8f0f2c6254b1589d22c52668d4d919723344a268a1ca90b13a4a4254d586e6535419c55c589ae133c05d52c3a5863f029abc6ad26ad570e32692c30a51533e36a94cea5ff053419d45c9a5fe1722ae0c5532309525e1b89496ab7f1fd4265542b8d5e21ec43c942b10a6208433c827129295066a0c9494ab7b154caddc65d0e0151b6a36885cab7306e486055b7aaa61e4aadad4cb017556ce9fa8e969feb3fd4418549785e2525c92b535b8c520b6c9ad9260ab6320ec41987bf10a60dfcab38678ab5f04bc28655ad8e061bf4ac78572ab57145498255a98fc63f3aad3c1350311569626091f6a7c3041c42e87970ff64f82ad1c2d92a295686357887aa92b169432750e9a1d25252a3ec6d528f9567e16c8914ab3b4bfc93050eda1da19faacdc2d92402566643d94a586a2214ca52893499db1b5c36a8ceca5d713149755339838a4ce2acbc0d3031d4f2e95293caab2b0b1449a523590c2169491a5593820e2792ac8c5532aee06e493d558f8e0624d4ac6c4b50df9562e2b784530a7d449e00d9126ab1312b42b95407895e4b5423044cd899a501aac3d2c30c995616222846ca9b70534a6d558381a6017aac0c4c1239551963579464aaff15542bd557d8d5e50aaabdd3f50b9549de1e69276aaf312fc23651c1a3822042abbc1892292062a9cac107272955d631e9304aae713044be55718e3a1eea48ec5b3123955be32e8553293949be05c82c524dd55b631982db26e155ae25a8572a4df1c1c937556985b255547f295678cba0d4449a55658f6e4302ab1c1c52ac3515436d555f895a1172aaec2d50cf1556e260863305aa4dc2aacd03b026a5422aabc2d92471555616c922eaaa740ec2935551901e1fec9a14c9b8dae1b5464d554f8aa655361a89412aa970b6458b5549aa16011c0c65547878e488aaa2c4c10cf5550e94c85d8aa832094a9fc307067154f61e09222aa77009401484faaa730f842ee524d820e493240fc81f10a10b5e16b82cf014954de1698678aa6b18e4305503586c240d2a99c4ad08b554c60a6952f868e52d2a96c3c7204954ae07f9070aa531b5443d55278aa615e2a92d3571715548e0839250aa431c3c3e183d4aa3f082c2ee551d8b661772a8dc5530df95466233867aaa2f154c37c5515838a0e12a89d4e30a4954462a98524aa1f1f9c3fe550d9faa4812a85c189031a033404b550989d23f02a83c01b00520f9aa82c6b70b661aa2469c8d30f3a0bec349868d2319540e34982faaa0319142ec54ff87b6)) (q (ReplayFast.packedGroup 6 0x518689585ff28c15d1e24787ed20d235fc901840909955a6e15182a5054e0aac6bb8d752d36363285ac4091afe0104203805c9fdb0fd42f48d8a84b719cc6bc420183fe07dc14b8d850922014c1378d8b1fda35c406390b506920a7c36f86eb031e08041c48d7a840307fc6bb8067040207a40128d7d06720e6cba382af02aa1cbc12d8d6ea16b07fc0fb90b5052d5d4e6b982451af15d469a98d86887710ec02f574f8ce63612877c1a721dd5d367f6974b8cea35e27f6cd7b2e920afc0698fecae9319bc6c6574783425d161858d6cae870c2c6bd56c5895a5b12ba0c3071af55cfe121823f1b1635cc3398ff71b095cf633a8d84ae77407c6b95735a35e598a20dc41b25b935061a68085031d34fe36a97349a13350469f846b1a115ce66138a7302122d724d4c9a92e7228cc0838a2aae73040c0828ac6935326a44c28109133d051e2a48146ae6f13bcac357358dae1b645f84e39a40638e2722d7351c8a11a46c2573588d611946c15733874a47a2202c4b30809597e35b9100880b597c30380290809096e844825a809b01341f5411980860462b98c4b308095cbe83b8485152b00441f94a5393322a540838a52ae5b06c4298815895eb0bb457a536598ca4d9482a5335838a4cd42bd572b88c6458a7d1c40f1f455ca606a805e882f105c2ec57278d5a3f92b92c6d526ad243e36c86d5121d5c8e260857eae4301c4037806d067a0d0437786a70a815c7e08487969bff13a408285009b4b36946ff571d8a9a445ab8dc321062d5c662a992a8ab0f1114ac385248047008c00f84faa38b415435891c4ae2f09d41398e12ae2b04dca6752c58d5e4b127f0c6591fc15c4e3528608ac2b589c12a96150f0d5c460de81031c095c3e309928eae1b154cb85c4ef0a4d5c2636c81c3295148ae32a922b07ba58ea941c2f125055c1e037806d05e240626fdc6d524c9367e6cf8dfaae0b35cc2e08d7eae07029c00b8056ae0301bc0368371290d5bfe037806d2df55bf6037806d068a0cf2b7dc3430679468e32a91a2ad2319542ec5171804e13dc8b896910a7556d61a695b4adf30d14b7c826329e95be6015815329c95bde22985650a755bd619b86a8ade71b54931567d8c4e59f2b78c46b22c55bbe51084c113fd4c469888b86974f189430e8ba6a6230f345bd45c7a6221a5c2e356ed8a6e3feab75d0e30c15049e070812683e707ac0f982faadd30b6ca3f94a6adcf2e7c10a8accadcb08641098b32adc71a5c17d55b5acba56d2b70c1d90b315b7e3e587c2adbb168c91b56db81b20a82b6cc6b52daf317c5b7810915055b5655a810919815b4e4e4821d14495b4654c810714ad5b3e6628615198d570e22295c2ad9b0bb412a832ead974aa49058d22a7e34fc422d54dd86c2563ca09893506861c1ca6e5647866e341ca6854ddac8e5372b3dc65f2cf64a72b64c6d91fc95b1e10a9260ad8b0eec2998460ad8757ec01556bf8c4a5afab06c315063206ccb06812cad834a141bf5273a06249cab5fc21929255af636b885cad77195c2ed491d8e06247449a56b9897e19fa9dbc65d1a454dc625f9370a41712d49054ee583623b9290bc61f276d3a2e35b818308fe195c90b433f8336067c74541cd8aee073217cc347067e0be408b56b78dd61bb40c556b58052008400d834729e95ace0fb916aa26352748988934ad6315142a68156ac6f1bac377829c807700ecb1b4abf95ba086455f4ff589d216941e685c3088a3fd281bd02509ce40dab57c4ef24a55ab635886b313755aae32a85e09b3305940af8d989d57019c0328eaaab1b563433656a9858a09b2b53d6a71dfa3d4c11f8f2cad4f5a9c12282411e315a9e77482431dbd5a9638396450df95a8e1e485c29d23165406d85989b571894a3e4d9d9b3a058c0af8daa9b3b36740b28e909bf737ec6c04e09a23e381e00e805a9bff361c6ff81611c1937e66fc81611c0d37ee70481611bf55a7e319969ead43084c10a8baaa3fb47f433f54c1807e5302b4fc6290c4233e2101c20304795a761a5818aad3707fc2fe823c84cb484c13256998d7e191a72ac1971ca95a5e1d5849707e95a5605480b709bd5a4e03c89b0ad2306c40aa568f80ce01946cd568d825e35ea3e4c0411fce016c219859e8e571f24395514781ae451ab45c03f04560894b44c6570bb15a1e06b843b09c24b4426d84a309115a16384859ea5f316cc31b85daa16b035485a4b0d807a045a255c0d303c90ed625583b5080927964f281c5038626424f2c9e5037e29aa584c4a1092a15e2583c5450ace14f257ac10725f12b5656a863316252b565848b07158a184c57a928f2a9a2b944d38b0d038a4bcc9748ad50ff2208c38194370aa615ea57ac63515e95a0e11c8224a4431abc91086890d0e50a2b40c6a30a7a15041de9532acff157409f8751103159f625f83c90cee4a442e1567b88ca19da10dc21b21394f369e6864caa9b1c2428886cc870321ec93d87b70aa655341c052358d5e48d2b3cc20b054159de41a950f2049467e13094d2a0f3069403680db20f1060e0c1919eaceb19641714039874e00e438a535188ca4d42879c0d7036e43cab39c0d30b3d59c624b83ab07e559be0718193027d0e3e1c783870de1436e0d190daa2c74a848b18122acdb130482253cb898a4f2a925d24b2141546e1a8951aa59b0864966566b86a6) (q (ReplayFast.packedGroup 6 0x424438c87d50a0e1424b9f82351b1235e400981eb03ea43d41fa87771b0a103412542f7834e360404f8d6d01be007c00580bd0ac202ec6c284a7094636244278d82827b009409e82f72eda4d3c6bc42f78f620bdc16082c7057635dc6be881d1af10bde09e82f68f63069c6c0801f0016123424f84911b1a3614164835781ae02ea09ed741027a158412fd74d1b0904f612f8d8b1b0e04f49a68d78827b35f412f8d8b0bfa36340d38d81093e20746bb8d7b034e360404f8d6d00ca066c06f80a32122361c2838d89009e1cd43b8872f0ea21ebc1ab813d1ae20dec0ae87b0903b069c6c0809f1ada01940cd80df014642446c385071b12013c39a87710e5e1d448998327223205743d7837b0f6235c212fcd7d026a069c6c0809f003e002c309881d05924034246849104bd403604f81a7026a184c40e82c9038235b40cd8065009e028c39a877121b20d746bb8d7b86464e3240ed7130c121a8c07d47dd815a0ff20d3c027034e12942598d851b1a361c3ee8401084a5d823eec1a7094a36146c384b31b1a0fec6bd866f2236362a0d3c027034e0ff23a2c74525a5027e04f8783803218060558056813f027cbaf8d7c813f03c46b780f3013e43541a8802521d65c1204fc09f038203c46b7819d2e8635d4028806501ea03cc0518d03014a1e0c248848f1b02360c30083b48f07027c0788d6f033a019405197431aea01440e080a5003e002c246825fa01a02ea0e0c01f001602f42b080bb0952361204fc0f11ade06741a880f301be007c012800b1b1a097c05e85610176361425284a7094636046c48d830a42027c3ee886521d635da04fc5611b0a129c6c484a31b06148404f8755103a04fc2af815d0aea07048078d7084bf36340788d6f033a0d44ba18d7500a2019407980a301be009c01290eb1aee07c4193878304be192c6c1901b014a1d540a0851f0eea1c0280dc027003e002c2468495093e116c6c28d81099a447a3c1c0650146037c3c190890eaa1cbc0a0849f0936147c6c0901b1b0543ae13692e104cd403606b8d8485ef009411e40a381460bdcbb38d8c825304a480696708c0f0bd4078831325b10bde05182a3004a0bdc1368d77055e181a17bc01f0546028c0138019004a340c17b90eb2f0308f4bbfc6030d5143ae151802501f243aa96cd2e1104a0d02875c37125ca521a051c2a3003e002c6ba82a71af2028cbae4fed804a09b2051cd75055a35dc151802504da0ad46c684af1b0612cc6c083ab096a36248758d85055a35dc1538d79056635f405180df06460cd46b7852125b21d4c3ac87cf0fbe4cb46bf8fef216a3fb2875c2b51b1a002c25490eaa5af0ad428385ef25ad5df615f80bb05ce12d4954577b892a0adc3985779801604b2bbbc5fb07695dce259800b057e5c0cbae48758bc617a46c5843d10e9426e15f909aac370ac4b0d5771857e19b2242c48507e54d2600582a305565d746bc50f18482090c6b98ff11af1423e21390028017002c6c093491b0d1586063976a834f109c6c3400b80165dc20c8c409225d002eba68d850922002c6b681ad1ade01940c890f11aea01440d38d71018e06cc6be82b30e621f3c1fb8d8680175d346c2849121e235d402881911b0e0e9c6b880c70016141c6c481b7036235f46b782b300ca1cc43e7977107ef101c21e84331b16423c6bf400bae9a36141d38d71018e12448788d7500a20644054800b1afa06bc6b780652ee6158439887cf07ee5dd6203805e8ac35dccba68d85074e35c40058d7d036e36242bb849121e235d40c882a71af25ca4203856107ed5dce6c390f11aea02a4bb9400bae9a36141d38d710922031c6c390f11aea02a4159800b2ee717a49738d8aaee302a402f576fa42609b2bb6c0c52ed70e9c6b857459af2361c8a3973ca69302dc05484272692016a878d74521e202a4bb6976b00bd5db611c811d1b1600b46bc82451ae600fc11585b32d163f9cb9e50f1815202d4878823caed710f46c3576985ca35e2bb3c2b70c0d107e20f9002ae93141c1fb5705a1b235daa99c00d1aee0fe42f1921aa3d30a141724607ae8235f221fc1ff2e8600b606a82bb047a015c6b683a71ae25d8c6c5801d005a00fc02097052e9a35fc6c58d85081e0e9c6b880d500be10fc2138d8109220e948f487cd0fa21f1440e83d508c63914a99845f1b12147c2bb85070ab910fe6c28d8b087e181cba4510381b2440abb2c3110d520ecc07a84faaea30eac1fa574da28e361a7f4c4231c0e3fa29a8c66f1b094bf63388d78874f361cba88d8b228e5d346c2400f874e4d42005c1a1009e00243989091212a003c11a40098012002c97e52d7846a1d1496b5763832a5d8aba5d74b1b09582e079960aaec735b40cb83131af95d863378d8aaebf0c246bd575d81aa02eabadc19705521cb2bacc067055e1cc2875c2a7055a35e48758d76a3e30ecc8f85745ae8a35ea8f4c3f523d2178c2f48d8d1aea43c4b0257578cea362aa30d0b5018e014c24780692e8e35e4b4d94610e62065c0cc8d7d1b1219cc37b8d8caeab0d1c6f45747a69a361aa30c48f0f9e59c4063805300d25a6ca308d89033215dc28380a51ada20748d08d6f0a42157aa30d461032a064c6b691a11add5186b4d805300d2123c063872f0fb61cb46c3843d203a35cca308d812e8e15d4834805f1afe02a405691452659) (ReplayFast.packedGroup 6 0x9e613c878d05f5142632b85de894f0b6c993449f8cba4a5a242c4e7079a13fa21fc6d70d62543220dc65924e10fde8d094868773197c2d39614874f0b2c906435b9ca605846ca42f786960e72003c4930186119c290813f0eb21d543ef87270896001c03e425f84be3d0413a8ef684bf09dc1398ee684b71b8479b420188ee472400e943c83eb031c89d41f1a6be4d720d3c58905ed00360fb91f0801716147f940098016178c12d800d001235e2006c25f001a5d5a005c00d1b1607d40f88d81001a362c1008d750bd25d14004c1f11b0200246c6800d1b165c0c1d38d710016004c15f81a71b0a02ec6c185610922103425a83ab1b120fd42bb87cf0fe2132c90182c18082015a100c1f11b0200246c6800d1b165c0c00582c92c0a096c05d84a91b0a080433a976884b700346c581f581aa035cba541f1801a362c0048d8d2ee635e40f880d72e7907c60048d8d2ee635e4259800d1b165c0c00580bb0592090c6ba4009801a362c00485e30bca36049a880d71fd100260fa8d8503e2360424f800d1b163f9c6bf840b074a0fd43e98719001235d406b800d1b164b4c12182411aee35e46b982b923d10026004852f03e2360424f800d1b1607d46c28fe71afe102c1d283f50faa014c1d38d71243635dc15897630e6e5db46bc921904b500260f8800d0cba5c0c004860f058200fc0fb802b0b721822160c65d001a07c43078d8b04b610fc97e425b801a362c0fa8d851fce35cc0f88d81093e35fc20583a507ea1f3484480d72e06002c6bb975303da438c15d84a31b060b94137961a83e307c42528d8503eb0034bb041f1801a362cb81800903e235e412182451aea35cc01f81f700560eb41dc968a83e300346c5970326920e9c6b8800b01aa439cbae90e31aee0af46ba806703e235f402890f1032e108c6c282350ac24254bbd400d83ea36340068d81085204f696e809f803a0172006c1f51b1a5d1c6bc969b2e9a36142b083a71ae2027c6b68195009e12446c3843d001a5a34b1e901d1afe35cc12d87310f9e04f40a088751ae9096e0338d77047e35d42fe921a801b07d46c6974d1b0a0e9c6b894611b0612bc04f8d6d0012002c00685071b12096c0328d6f262e14dc2b9975520bd096e1d38d71013e35b4ba68d850ac25d1c6bc969b1b0e10f42488195009e1cc43e7813d203a35d411f8d72801b0e9c6b8809f1ada5d346c285612e8e35e4b4d8d87087a12440ca800d04b65cba006d7471af25a6c04f8d6d2e9a361424883a71ae206542b08d87087a0034242825b881258f46bf41f5ae8e35e4ba6974e838310a42ff91e70805069e25782bf2eb905062488409210904f6248805f20d201740558d7f003610241d2823d0bc60fd2051c3ad0835027e0049778805b0664908401381ba426a004c027034e36040098d6f0012123424e849705823622004c02d1aea00246c481a71b02002c6c3809f0ac25db40a08d851af202e42c282bf057215cc6c68d770bde4b4c749825a813f027c6b680a3032a5daa051c09f1ada361c02780a30f0607046c6813d0e621f3c0168d75034e360400c81f4838300b46ba81a71b02027c6b6804f014617bc0e08731212a5cfc11a8d7903d65cea0e0c0091b12004c6b7802700d2360c25681c08583360c0e0c53708c100b601682c11aee019c05182bb1af25db404f8d6d009e0b1c6be81a10e6a1dc40e08d7106fa06841ad425b802635bc0d38d810a3e14dc4328d82838300b41608d7700ce028c15d8d792eda027c6b6804f058e35f40d087370fbe0b246c680b9001236240098d6f034e36046c3858905ee3fec6c1851f10c900b60e0825b005a363212dc0131ade03e407b80251a065e02016c0131ade03e404f80270032007c0128d03047a585c2fc802d04b50bde25696ec838300246c4801f0016361425383568283007c00580bd0ac202ec2538d84801300246ba8141058e027c6b681a3034e360428380131ade028c06f81c12122019c6bb83352719070601282f70bc608f20a0cd7d034e360406f809f1ada436c3a487d50e8600246ba81a30a0e013c051814121225d64a994141802635bc07c8d032eda35e415d82030bc60bda004c1411af2069c6c081c11b1a17bc1fb809f1ada068c28380a301be0bdc004909087ef069c6c0809f1ada037c15c8d770e8a436a0e0c1411af2027c6b681a3034e360428380a301be0afc0e09091027b004c6b78027004a019c0348d77027a360a0a0c09f1ada068c0d38d81009e028c00c976d074e35c4b9f8d8d02821cdc3ea8d8703eb0fdc02e4141804a019c6bb96a9002635bc0d38d81013e35b406f8323066a35f486d87ad22bd04f6257826d02a61182009c13d1aea004c6bc823f1ae6090c6c3901d1b15004e0098d8d003e002c15f81c12eba004c6c6809f1ada066c03281a71b02013c051848d095e12d425487371b0636246c287d50756141c85a83f2802705046bc976d002505060fa80b9034e360409e8d75013e35b40cd80df00160ae415e8d771afa07c419392d710b2004c6c48d870ede15843a88d85267e0502009c1a71b02127c04f8d6d0336028c032804f0e6e1f5439a8719027a35d42f782352e7e004c0f58d7907ea35cc2038ff083eb069c6c0849f027a35d42f7809f026a35b40cd8065009e028c06f801f0016340468282f501f6139417b87350e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x470e09a843f170913468ec8bb10d6a153488b829116b60b6c1c18b910ace2e6c27780f30aa6195c32c8ba916f213445b684bf079219fc42987c1101a11cc293807328150a468ec8bb111ee0a4484fc31f29b90a461c1856d0522159c82f80eb0ee658ca42fc31f0e3103ce0eb805f01e62e440ec8b5b05b647645d8870907061624366861311ee574431e8bad1752168c35e86af0ace15aca748b9b125e13bc1bb89350cba0b2433c831d10a60bac42f48658a9a47645d887090d6a21943784fdf895a5034230486590ca0d1c9808fdf1736427c07e8b9b172213bc8068b84a13f0d2c5ad834716924c0456881850a1b01cc2864fdf8ace0e0a286c3830aa614345c248658a9a47645d887090d6a3f7a148c34b0a9a0764021969d23b22ec438486b5070615b42b59117213e45d4148880586ce0bda286c6b1087e567c193920081e70e0c0da812d01e603d48ec8bb1170a2e4435a850d0d121af43548bad2ba216cc5b68ba90c4e0f2c26c93b28a1b21945c28b91238614348ec8bb1070606d4384812d0d9a006431e805c8a1b153427386b1023a0e0c2a985892342433c28680e9100a06241a3930110f5470e5c891d917620e0c5c284e7023a1ad42a98ba9238614442868b6d100a1aa431383cb1066480e2d085c2a3872ea45c891d917620e0c0da8b8509ce047438486b50aa604b435486cd0b7a1684309850d2ba220145b688332385219652a8383170a2e4427386b1023a154c4e3810520aa1fdc40188650a1947fe2a59116a3d352d4178837127d1479e09b9552a3b30e0c2b38b910d7653a493151ada3fe1b0281cc54d207144ee89d8b78a30b13a4928852722c703f4ad3513b96da539c9b843838e0a0e0a88fd62b05411e0e35887829f7f041438f4e8b8c662ec2713c3c1250d17be2a696e08b230b6c33f458f859a0b541ce834915a1163632c8948871f1adc98343838b220e0c2a6854b0a8a16342c78b8514aa2de45cd89c7020a49443fc8869071e12fc5b685110bde2ec21c7ca55170a271c08a81051c1606f474843838b2223dc7df8bb10a22504cb17949d16da2e1432e8b9107060e3c7138b7906f25712713d52d0ffa1c74a04438f870616447df8bb11722527432e8b850a222db4a09859b1c4e362c1c78bad16f21f6630f8411aa5a0f1c3fe87d90821389e2cd83831f7e2ec45c289c72c5e504c47b964b241e4b1c5ad8a55022a041416d8e26870716447df8bb1170a1ac45c8949d0cba504c1a889c70a222db4b1786b511ee12dc25f859b16f206e41c7964b258e2d6c52a810520aa20043fd87bf07062b4432c8949260221721c7c6b5015a362ca768bad0d7a0fc430f838f1752168c1e590f523aa170a1c7c1a90caa0e3c24084871d1607727dfcb910c6646148ec886f0e3a19e495482db16b53a469548b5a8b231bf447b85911d2216642ca86f91c7712a41d345918a9a152c2a28b8529d21ac42c885971c762ec437e84b711ee0ddc1bc86f91f7e1974a7392409c772de45c28a552c5e527498284a90cda18ec31b8b6d07ca0f1c4e38115020a38ea2c8c591138d17be7de8b908b232e142a28b9b09d2153452a854b020a1644a77845d1762362c2f78bad0d721c7a2c8c54d14aa2e1408281b90d621514a74859100e64f522c8c54d022a29545c281050b2215145cd84e90a962de435894e91c8a4f3a88dc4e7172113669fa85c289a3195c5d486ed0dd61b7c47b95d10a225a145d68599096e136426886150ace15b4a74911b2c8a59741ce511b8cae2ea4357939916b544661bb86faa1eb168c30c85f0a1e3159ca4e50e78c6e4a3a86cc1090a094356084816aa18b151c32a845507b6122285ac4a909c1426e03c8fc79f8e0a0a848c6af0d623162844c5bb04d9421606c81e4a0b30bb417f4fcfa8ae3f3a80dc21928ae258a163c31706320b1c101500f888a4b0c326500d8d62462a7f9c15f24f50e661cc86fc9fd31ac436c829b2a9e49ea7a0c3610732491279bc3510e013c360e190ec8e57086474943d380660f4c395807c9d271acc43086db106e1e747494ee7843a20cc3ca8e93adc617126e6c6b327c136ee70c8ebb1b7639947868f1108ce458a6e3c103020e29a26c6c2ed2645362e2b586690df136261ee96aa87331c1c1cd839924161bea6c3c07304e63b8a6c2c3b707f9294e2489072940f294c503810502122712503ca0702062e0a6c1c0cd01313606245854708c2120a6bfc4992189010e0c58043031113b612a94ea89d7217434785c2843f1acc26283cb0c4e4a949e59007244647dc8e588231612084410f84eb09da071c0dd82d120e135f68d490589af703ac0ab41f1a6d607c22b4c569028d35e601f805c9aef1b649314d75898219da1dec3bd08bd35ce358885d231649ec40395ae9ae31acc7f24d6f972e2b2c9bc8b989adb0d84ac74d05879a170a681c5b30c7254e2680c1bd0206441243ac1bd110d21963458687231521661a68188903b18cc3d847df8916121c1d784608fa7209418e47b18d0e42b23d6c6bb0d72333a3c1c10523151dde3bb8a8f02062df23bbc105020e29323b7cb3509822c4a3acc071095a482212fc25f1b9a36ec1388dc68e8b134c0f347378362562239ac1b120bd17d61f885f48e331c341a591ac8bff468418b45f98cb2137a2f7c61d17591586176821d2d9a0954498816305fd) (ReplayFast.packedGroup 6 0x5a8a983c56724394bf61bb9654a5e3361430852d78d7a4a02969c34d0b4a2af2967c6290e5540fe0df903ea5871b5c36c8b42a56b1abca3e52a581121f7e37786ed0fbd4a5e0d88158a4e3189c9e5526f898219fa936c6ad263d48a67f39686a41b168490652118c724c6a825c8230f6e0714908904aa43316cc2845211aa3615ea906c3c10a1148261e0820b0a1147660dc8886a38701ac14b4111803e0442819d26d0f6d0126afd8048884304dc0849032882f108420b505d826e56dc850400382c6000a3bbc777140204244df4b3f967e41744d9443b81ae10ea8b8d2f124a144ee084926721a9446e88d96d1020a040c5c3511b9416267408489c89daf1b648564ec98c4a5772761c625292519c67648ec30ce23b5a764c6750cde3b22876c6b10d662d42163c6a5058d439617690b584325672859c1092451429e35282f52a8542963668320a12b451c2454a51973e29440e18b58a06740cc86a505da0ba296c0838988a0bb042408189d0a09f4294079504d84da0a5a81ac2b3055e3c5a804c6a10d4e5dba7edc6d72bd6355a7e3c4c5097e325a71dc0db1c753a4624e974888ab11548b84e8b8696532a2c5c1ab0b1529560128a549b170d2c9de49c78d46271a6bbc655216523d605a88f4800706740014d73892e4c52694c0dd216917be38685ee832312440c84bb18a8a5bda5d6c06b21c92ea60af966e89c7152c2714ba38e124ec25cdc7051b152e16031968e82b706b40ad4b7986e65932463c6d7118d2db61a3962896b70d24b1f4b498daa50aa469c6b311a52b4635894388f5f03143d74a55803240224e3c4f7298d23d61b4926e91e7151cafa4865868640d239bc57128b9138e38692ce8993089c11581f92c6d12f635686b31739094629b87368093012482741eb88165cca098c54b0caa134c1ee8480823f138c82e40f384a212f40798d29099206e40f5813081e703cc5d1811f16b606ec69484c991e62db225ec86501e62e8c08f8b5b097a23cc5848b9b10de1c74af9425181e62e8c08f8b5b0992071c479857e83d704840f58bb10d5a2ea408f8b5b05a203cc5d18b8511e62db40e18a5504a2446c0f58bb101e62e8c5c28865023e271c5d686c710d21fe432b8b5b11e62db40e18a5509fe14041e080fd250e477489d4251824221940f58bb10d5a047c5ad8ad129a61b0c36d8b490d1a1ea41a98251065123ce43281eb09c62ec2098c86503d62ec447988f50e5e1c8c0988d2909c62db64e38bad01e62e8c2bf9723098a2de49f58b6c9a5304840f58bb10d5a2ea69ed8ba8826307ac5d8811f16b604c4ab64b9b90ca07ac3638bb08263047c5ad80f31746070c52a89c7175a21940f58bb1170a1ab426084c516f22db49f58ba902624f0c36349c783d62ec45c28865256a21a4090947e8ccb0b443328678824307ac5d888650d2203cc5d18b850d0e1c7c98086c110e220a4a7480fd17365c8c5bc88690ff213fc1e0857f096e048452a8105138d2e6e08f8b5b01e62e8c0dc81c325f629525c8c1c3266d21960f58e8a8a1b168c242861527ea34120f5c70301e62e8c0f58b7909822e1435880f31746047c5ad89c717220714273857f10461fe428080fd020a295443d94e926020bc4a6d41eb970a21945d481eb16da0f2c35a850d11ee4c043578861244620dc34a862f0b8507ae5c2850d10ca2e6c56886b511ee4c045d486af03d62184ae48bac97371ad47f048f789e2534a432c50d01e62e8c08f8b5b29864c045c286b1138e1dee0e283808e9b0414706458f85b64cd2286c0f3023e07844e38b5b174629540e18b91170a045427381051a1e1e0a278c6591fb50a4616d94a8823f23dc1488bb1023e427c980411f85222ec45c880f31746271c954855309e2208c2bc84c516da2e1408f81eb0d7a2eb2278c87b0d622e1226ac87b098a208c92095c10af1134635392450a6a34a2148cd230cba2e4435d80f317461c1c6bb8b490c6649141b091ad0aa60a442c744bb8e0e0d0cb2d43998e0e0e621c1c6ad10f50a460dc8249a14e3ef2104c1f92d5107ae4e38b9104920824124855303d6439c5ad41eb8d6207aa124c63b01e62e8c1248ba927d62de42608579104620b43fc87bf204a0f04943928f0cae2d6cad18ad0849318ec0798ba3251e2d6c0e2904d104620b43fc87bf20aa121481290c101fa04145bc83c115a229542a791b5069a02448ee84d52c6a0632104cba90d5e154c74881eb8e0603cc5d181c5070250dc9804131975212dc1e0815d236a04848918ad12602085416a8fc6824346d4a69411f89ce03cc6b98ba2820308e410440f3a3b22ec40808b6d2a9a18f428880f314aa0e0c4e3856729d21b445ad82db037a1344a5341018522101c2868b5b01e60b6c52a89c7037a0e143dc877b049609240f587bb0e3a201c3a683830aa623cc47a90ed0cf212ec26382b5172204c40998121023e04043988713212a13c482882348a1b47645d889c701e629543848383251e0c7c36885850b122e1408a81050ee64d3402f805d20d200241d080ad003a1bb41a48d8115a201e45bc44d1ab422ea2148d1d905222ec2079d1d9176203cc148c6130c6a55345b640f381e6470c14886ed10c90a468e1829116b648245a483830ace2e6ca7480f30a9a1344568850d0315470e1c185671736154c8e152098706159c5cd85532a5e)) (q (ReplayFast.packedGroup 6 0x1ebc18983070cea3d523d7c03f00ae02ac83197032cbe07dc0068229abf6048e2d9822a81f700fc0fb970311e6015c05590632cbe003407d95fb0b665aca07dc03f03ee597c21a80492e06015c055906311e60d441d98a85001a10cc3b9901f21f60c4c07d812301f24b92091c04f2e06597cb0b977f2a0a4224114832304de048c0318a8b22ca1ebc3378e2a95173b6c3398ec4824700246d881230e8e372c3b8915e81f710d401f80570156418c1898a852cbe07dcb8188f3076600343b990fb0866107424a849115161ca407d8ed11bca5cac7214a8b891e12447cf4a85807e0d4421a970303ee23cc219901f0ee6047418b907f0bae426414e86e306924292479c2f5215521fe38286fa907f2a2c9ab8a848b7307dc9b4822a867f013c0298e6e86270c4cb8184331fce00fc87d901f00ae1dcc05e833f06223a142dc8e551da6048c0978da30e861dac0e48f8f06fa3db22dcc4331fce0c1c7c24311807e597c0fb8311001a03d443f433f9fce391a189c41d007e597c0fb80570156418c18986031d1e08aa189d36920fd01267f3883f00923a1c7f3830b1f0d012601f81f7045616e416481f72c0a180c2f1901f1f52101c20e8049107e3a04248803f2cbe0f642eb83dd062601bc85388f31d1e5d946fa8e831ce6395cba880c90f9a1c8c19f8d97051200ea19fc02f02c647ea189c3d903ee16e4b0285e3203e3ea4203841d009220fc7408491067e01b403583131bea3a0c7398e6d1cae365cba880c9005e09cc0b1932f0f990c4e01f801f03ee58142f1965f1ff20c4c18583112efe13ec28f8f451bae3b1c7b58f57018e0abc6d34dd781920a947c18da780d60184036849100a65d443e687cf0fb61cc46b984671bae06746d3433f87b216e40fb96050c06407c7d4841d107e3a0401f965f25320cfc07a9616867f581430185e30922014c2038e831ce639b474780692ea203241528e570f9e1cc419f819d0dee39f22dcc03f03ee16e47484fa98e520ebc0fb803f0b7208f405c822b07ba116a394c3af007e07dc79e80712cbe581c39483dd20fd3a06740830b1ef53a46300823c907f20fc21990fb1db13a3e1ec806d253203e4b0b483f809210cc20e8407007e597c41f8e8f243616e43018e4b02461d243ea8fa70bc601bc7d48e91075e585cb628fb09d1f407c84c8433009200fc83f85d71d1e015a7d4c4911f513a3e13780cb053a1b8c1a486cd064237548b28e348b73107401f93691d1e182411486590b720faa41fcfe708663eb2024d0d7003e009c077803f2cbe07dc02b80ab22d620fc83186570091435e01f90d700ad3ea6ba88fa8a1af00fc0fb80a7215521fea82822a81d303a443f50aba53208aa747ce8f20ff00fc8804e8fa6d210749434049a63616cc0244e69898219ec32e949d1cbb154c8bd4e3b8b4e197cac345998e0a48742cc8e3b0b29044e86b81130bbd395672a819b032a06847474e559caa064c0ce8e5c9cab39547274ab98d66042499248f3805608f427c95048e5312bcb02872909f25dfa442c63926d1181e257845a81f701c4b03938d08be181c0a984f901f521460c89169229d11be037846e90730194442402d891e031c016907e905f02a405b84e08f6b11943264717a7da463ca754665a19e0c72028c04f00a239a201ec03d2d85192610e92648c375c5c00445af8a8a159429f45ab8df6482c37e45a987ae23ca281d0ab0495131e8d49390852b024432c9422843f0864987861b23ad085e1a68aa51532139c2d58a83042e1a2435e8abb052a2ae42d9821e852b2a6431383cb0b8620e43ff911b0a05087e1a68a57154a2a64273834514ca1b64911920924c9085e1a68aa51532139c1a28a650db254f41a68a570d660d1453286d905da2a9454c84e7069229cc10b88bd0b562a0c45f8ab5043e2ae426385a915161bbc37486e30dda176428482932452122a10bc34d154a2a642d58a830b522a2c2738a57068a299417686d90d6623043768217052a0d4490e85530ada15ac2d78abb25020fc44178ab9206e16841e095008b5f1b8cb2a95c5254a02ea14ac34d15322a94273834514ca1b642d79223069a16ac541834914e62a6452b834514ca0bb41e083cb157216cc28482db04160a522d7c34d153216ac55284e714ae0d1453282ed0db21acc3768abb25022ae4a7b83c12a02131e2d08fd2842f0d342d58a83069229cc54c8a57068a299417688bd117e1b8c3328abd0b5a16bc16d86350e2e1edc3dd87950f421c7410b90a10cf219fc07f8663092a19242639071233a0674194471786fe0d442b386fc8ccb0d345528a990b562a0c1a48a7309ce295c1a28a6505da1b6435987170f6a214416d8635260619fc0dc84b72c8516ae1a685a915160d1453286d914ae2a942d586bd15764fac98f45ab869a2a9454c84e714ae0d1453282ed0db21acc2d58ab925a63f4a2d5c34d154a2a642738a57068a299417686d90d663f4c1a685a915164fac55d85a7157916a61a68aa51532139c52b834514ca0bb436c86b3117a22fc1a48a73252a2aec35e86db10c23f4c3df879d0e3a16a42d582db2606188410b86791ae219fc3cb80c70cca12541aa952aa52b0d3454c8aa5068a299436c8a570d66218c3ff952d15064a5498fd2cf15714a561a2834d14ca1b6452b86ed252a48426c6c2190c52363298ac6190b46) (q (ReplayFast.packedGroup 6 0x34684880d102723154ae38c73027718a4a3e413981a20b748488139062611141248879258a40ec32e83c5293904e6068824918ba51eca3840d185ba0f448488c59190231bc22284e9125624a4381824910f2218443194cf1fb21e7c41087e70e3a20a409b81390276154c94e8a7d293a31fc32e8e8101a2193412c825718ee16b443e8557231239a41e780c120e10f465e58bc717822f14189c629079a11147fa956f23990b7616e8c51189a189418986bb18910b768488249089e31545e0892518ba248c62c8c5f088a0b746028879258a40ec32e93f9078b154ca4c8c5285bb189422288791b564dd4962903b0f3e0f141e8825904ae197433082dd0fea533c29486990aa63cdc19547f5827204ec83842dd89860b748e5444fa122113c63d892d079a1fd463a8dab18e51fd6848844f18f624b41e6824910f2218442e8821106e1f9c43588b90fea1114aed866f08d922e61e692af1a0a22e4644492d990231bc22284e9049221e4a67886110ba218c7ec879f104204d409b87e70ff620a42a98a7d01a231dc9289723231203f40dc807303090346496870523de2e6c90e8e8105964b1c12a892f2d2a137c06892bb15fd321638291ef1736487432e82cb27f64b1a63dcbcb178e2f145e684e90c4a49da227cc7b079a113c6428dab190d31ee6378c81190631fc2229372960751bc9ec47cd84924b3c5af471f86ce0e622acc2492401113e1248db486271b0c124cef306263b6ca0985672b1e24d422782490cda0fd631b95aa84931b5477983132826159c63d8553126a31741248c111d1e0b1407983f515020d1c0a6833c889f1b546408c5d0492304418987030d6a3bcc7478edb2826154c2b38c7b01e60fd454088f7189e0f9426d947b089d14ce1a392f48a17214ca9b444f8982357a1fac69102123d52189c6d5191231747798e8f16061adc38f85e30b6631a418985530ace144c1fa86910d0e142a1fac3f50a66358a1fac6d50dae0eacb4b8497089d0c4e77986d518ba2c0c38f85b30bc632246348edb0dfa487438086df18f6144c32e8d670ab23e9c8018d61062603f47c143138b7e1a4468e8fbd10d221bc3fc871d09fe0f0401b83a50bb20fd430987cd1aea0c4a7d3c6d51d1e209c540944301e51c7e36a8c8918ba09246088ef31d1e32149f6861d10e21c7c41480fd1f4e154c2b38c7b2c8215ec54081b925f53e9e36a8c89190a187476d921d0a2619146b54b038daa3224747868719021fd4360871f10d203f4a3780f3189e52bc0848b0323722a02299c53329193e8e62f95cb19053e7e1a391b69f3726dc10e89f49f1f070cb914f838daa03cc9358c889ee3159c92f85991ed3159c8f74f57879a30127aac501208e5902779c6d71de53d0686095712a6d3b6e1b88e8e84931b5436b8edb0492159c6394ef38daa31ca124cedb0daa3bcc2a98e8f06c21c1c6d786fb0cba092418f8c8884933a3c1a186870492461c8d64ef38daa184c31995ab1911092636a8c7b049231a276dd2451d1d3b462b392a89d2314544414e8f8db21b545e547eb8fd6469413180fa9d031bf437c83510cba0ca434b864e9cfb58b40c74e7b8dae3f5a73bc33502b1214628388509ceb03649cb4e7381ba438a737d60b025939b62d392168e3f1a1c348871e9cbf1c341a590869cb7041c9344e598aa619749fc4e578c6642b272ac6d924c9394e28886d09ca30d1c99043f389220fca715c61d0d7238aa727c3c12049390e41987952dc6258a715c65f2359382e1a680911be719641504df1869a195cafe4de58432168cad885c49baf197c33b4dcb8b4618542e14db58d5e4f4a6d8d15501e206b4a454daf86860d84a708f409b4f320490a8afe9b430b0c8044d95a436495a6c9d56706fd363e77486cb1de52b461ee969095172b4417e86930d324f3a542c0f92a151ed63da867694a716dc0fb85da91e74d1c2a786ed09152216b7296e6909f213c0b181611c15213e004815f1b5d1fd69d2941d19f51f762a284fa8f8b1e44b1347af8c524d8a3a2c07900111ca61388db48c0b0fa41f38655263510761d6841d0fb917462058fa28b733e6c7d384091f59001e0038d78891f11ac0198409074a0504b6f83d486b7018c0348da0805b15dc016433f868a0ce2189c7c507a904a62838128862318a4651407f891e119c26587f500fd08a62778c1c838321fc2b941238e0a595208ec6a901f713e427b802a800f00fc02b80ab20c6001c0fb80fb0bfa180cb4540fb823a070407d411d807e015c055906303ee221411540fb807e015c0559063000e07dc302968a809319643a24007807e597c0fb970300ae02ac83188f3001a08a407d803f00ae02ac83184352e06597c0fb88f3083a003406f877321f60c4c188804922020c5c2e893691d1e1ca437b8e5b1ca639d46ca8e7706b6064c0034049886a0124b81803f00ae02ac8318311062603ecb2f81f711e6107480f800d01be02f43b990fb08660c1c2dc977f01f24b9473d811d1b1e37c472f8e4f1cb2014c248816320e5047633a8d93067e39bc7288df31cd6059452940fb807e015c055906303ee048c21a803f00ae02ac831841d009207dcb8188f30f5e0c4c08e965f001a037c304872901f60c5c21986f70bc6407c20e86751eca3da44278f7081f710cc21a8049203e00fc02b80ab03ee5c0c479906301f6) (ReplayFast.packedGroup 6 0x93432e8527246a31ca189cc4918d20c4c6304505a3b2166a195c1c32b490746848832b03a10f4610e8ab886570cac12483d1259e2dba1e8c6bb049250d476486c286570924195436b8b1a534a195d3db18d507466418b6928d227d209cc567160e579429f402d91be00b41e8813903a20cac2a38397124a4244124836b204e184c282885d10f21b6c81887fb0f3e1e4429e864914ee31a42b08b628c934154324868b81e622e4691464982125194540453d945e2b0c9da8af88a0b0cac21bd091049221743fd936486d70f4418f81d086570f44016813903a20d2c195831f1106409c21b871e8657497c1b5427f90c61ffc5338b4d0212415460341d1924a424412486db0f3a074413f8a772ca62d8a13fd09104921b6c3ce84e7049224b4b298783136d07461e8870302720744492909104fe0cac35a8fe115c609243248b4c86ff168c35e9000865707441e89091124a04e438186b51fc209fc1bf85530c52092443d882310a60cac1a889350cba555c33c8afd06fa15ea1bfd41306a20cae16d96c884ff1c0c35a8fe10492303463b8aff05b255a436d8863096e1e443ff8c650e061ad47f08aff204a41547f483c101fa06e44798c8100e6095413f41d187a200b409c8925065642443148567243a0d4412481d106fe301c4f8887514ed0dfe2b3921d06a243c432e84e70492490425b96430372221c4f0878314cd07462b3921d06a21c0c35a82491fc20744603920115f107462b3962f21e20924273865d24be159c43d92412446214c25b83c1190a590c0e8868a8657159c90e83510e061ad41248c0d18ca27d4273878314fa3f8457f82d906fe1edc57a8b688273237c28283d1124a04e42a98a7b0a7a0caa53dd0910492313463b87cd8982220229ec3cd0c52363417f8b6682734aa409c450582723b4401643c5a29a14fa195cc4913da4bcc5af413987a200b484882490272159c43d882310a60cac2d6802d0272159c2a99091049221743fd887b10461f34242917b18c504e62d683d1124a00b48488249078a21ec411885302720cae6238c050ab2315a09cd091005a24941e885ad078a0924a4e865d10f6214c09c8c03181618a46ba4139805a24941e885ad21220f1409c8c49049221843f388790f3e21743fd941306a20f34911850509ca1a6419581350a8614f42208549110e20d40af8a7a878b09245e588790f3e0f14a0983510a8a0cac09a8b070a7e13dca76845a9797504c1a8824910f21e7c5e59223079a04e46244bcb89ca1a6495f8b068273092442e87fb09ce121409c45ad8aae31622acc2db1cd1155e1248c6513ea51345b443d1924a00b484882490aae0f442a385ad18be156495485530ace31f4635927b09ce06e48c58c8917962c1412a93b724692f2e07e8b3d23ba5b6259ec6592025156662f824918262cf463e887b10ba1b6c41187fb0f2215642a98c6b24f615e4b209055204a06e425b8a8301fa0f0447991dd00e632245828bc784aa242a2acc24918be31f436d879110ba1fec5e38b0518d640945e5870106a215625e5c2d904921974aab8c890b82589a5e3cc6b0492317c42e87fb20aa409407e83c12dae47748da81b928b12f0604891dd236a57dc83c818c967b159c6098933049221ec3db8f69243a0d4416583792b8a5014b214af78cba3cda345c5470cda114cac5848302ea45321e8c557212209241e893db18bd16be911868b24c50f462ab909107a242441248c5110ba1fec2428c6a889f2e6cb5243978cb2506a1b5c5470ace58bca0984e306d65a94ae294ed0b5e23448a642ff879a46fc411885322f655bc6ba42c384da5aa416186fa81a30d3404895f7031a1104a5f402d81a24244227802d05fe2f0462c89ef16c2315412483970c922bda1cbc7030d6a09241a486591fc247fc53a8c57020606fc6be42ff989e2cf45e3839716ca2bec4f982ed020e087417f8799106e4f24639439781a2113c0168c4f167a2f1c2748bcb072e31bc62e892d207e37fc0828b6715fa2004176821d288931be8138883069649f438f439791061c0c1b392a91a46563c2b685890b0a0e6c1cb91210dda0afc05d80cf08a131764d289b7131a3e6c084925520b12f2e227831f00592f1e5b489f525e6319259ecbc7167a2f2c4e685a5020e406a627c02d089e034435a8659069247fc18f8e90925b0924523898d020e4032495c15f201900b601688df98b22d84210c249259d00b601684210c5231bc5b49171020e27d2210c629178d00b622780d121222494016842111be09245718b4d043a3a4a46fc2490db61e7446f930f1585237e124959a884309246068aff16d2555c176865d126a0d446d3402d8d6a1c0c1248fe1005a2d948598a78805b1ad43818fe10842118c848892b026e13a4124886110f2479c38e903b0f3e154c8be949d282619741a892410cf2598c19682a5169a237c016888692571ad47f0892984924b3c5234421981a2da453e89f5037a10821e7c3cf24c124961248bc7259e2cf2491c351240122e632e8b48889f113c3facc5918be5afc5b0444fa1221fd42278c6e8feb42442d6824910c61ffc5b784e928f227ea3e2c65901220a7a2d6d09107a2155e3d78249215a320a227cc7507a309249ed43cf8f8a20ea1e2c2ed16c10b7632e92c481a303446278c4d0c5255f410c8b5e8273462c4f6810716bd)))) (q (q (ReplayFast.packedGroup 6 0x3c42156c2b5055a3d326f6c0790505000e7b98eb51e963e4472580031bd938de7228e391c6d3df601383e88bd331442608c7c8bcf591483f45e58bca179c2f48f7c8bcb3c8c2f28f2e83bf02ac05a81dea3c702e40e0514b81ba452a8ecc0d700bd475e8959207293904e62a28138a39b095458f51bf879655ec9d951b78d62218441b83cb0b861a549114e59a4e2396497551a98a920e3a8d1d45b0d81463e7b885452316159c7b483c5095e116c09c802702a9462e1b893069bcf11942358de6963b28fc0848b1c89d721a4435883309d5419e2a29116961313046ba972322f619fc58482ab0332419a8c3d2512686034607e80d0a2df01bc035829ea2d700742304f5787923d5a8b2c5b30239457eb5483310df543ae05590eaa2b31afc3224fefa5a23fbc1504229abaa08a2871c65526325aaa79ed4d317b52bb60df8aec9ceb0b545744dd79c1639d43e24c3f80be4b44959959695834f046e389e2948f46d479e841a943f1b5485649e98432085456048df898a375a1b5c36b11be291a4cbd44921c5053e4cb8a1f13d230fa00fc01f029d357e359952886df0dbc6af51558d6659823f5d27f0fd5073606381cca07336848d14fe98e1a40e273bc1af1ced3e7e2a48f9e82431b5409044558a8e11522c5c0db0b1529560138a549ee31c147b84da18b6a3fa21adc06506b50cc61988da0a29f0cd4b23514d8d66528a896c6d923cd442e36a923089d71abc2754b79816a2de20cfc19f2cfd440636a92349b0f0b346c340c5818a5d6a0fac19903e907360cc81cc807301a401c50f1adfa5be2736d4e129e92ac635e8e6c932f29bc4cb81c51561438e9c78a4e95b3409456c50d79a7e42b27dfcfbf215942ce6b590aca15757142cd487390e61efc437871d05b25b04a9b50a58a2e3e221bac3751dca1bf2114c22918353efe31986d90d0e1a4436a8a6317be3efc4ee509f86c231da84cc1d90a9a58cc075969c950b1bac35495fb150903461e080d085d30d1c0c7428d851a0ba2848c8d1085617ba843c66b0c1541fe8ac839c829f0d14013801929ea5394130814f01754166b128572a08f169c91d503f9986510c55b502989d2494a238d50f08e116be80085aea027045400450018d2213fa56fc6d90daa2b7a3bac7750df13fe61a6838e9feb5cc489686f89fd30f6cb484f7ba4363dea7ebc089090d08968bb9061044a13ec0fd4fb18cca4aa27d6d65d03b60d241ce4fa98b664bb41d694c69f4f31dc7d386fa977b1b6436a8bbc9f4f0b2418e4f9b8a9a1c348144e8f8dbe3a3a7c1c657202103be07795fe9eff02ac8b74f7b847a0aec14c43b5876a120a7bccd792c7a17827bbd4b1104a2ec27bac5bd2bf53dc61bc856d0df93d56084900c9e6f1514378429b8db249eca8d829a9de7006404b4bfb8db22fea76dc043012e5a72764c1cf07351f4e178835f0fa53a4635f851a8fa740848f093e70fa536061ef8d8086db0db41b780ba8bff0bc492b85ff25b13a3e375859e8c1f0fec3074e7da3424cf2734d2a9096a348a6ffc4b5057e02ea5d8c70505e20dc4a1b831d0ada46840968341004a4b922ccc5451ee11596382859888af159429d8bb111a2115ca1e4dd585e20d1ca5a83711ba7468418e4dd1896a56d26e7c66b0cd202ea6dac26316d936ae6ad943497f71b545fd4da7859a0d446b14bc18a9e2f026c6c54b0b3d35f61a68d678122153c0c54d638e1a076417b40d18a9e03426b0d21304d5357e17881b503624b6418e4c85a7ce0c72641c6af246d32061b083432552348cb2391e098ff4ae42954c7b84aa525263bd58d0df531ce418882129290a460de82908b33166437c4c6f85b6340262ec4c12481316637186fa989f3dec6ea8f8b1f0e39e44288f78989b02b405b81dc988f07540e78ffb08de0534b7d4c0d8b46406a5e5cbcb181a119c2328dce981b3dd42358dd09797374c7bf84691eed2da615f839c96bf588482f856d24392c1e73e818c95ff1bf4a6f86fa95fb417cb4e4af5868e0bc41b895cd25fe56b2561d1e321812a0607e89ec94fb0bc41b894b523425c6a53dc2550cbe53aca00953682470ddc09149f58b3252724f6d1dd2896382a496cfd1045e1c023e2c34d0f890746885829882771a8c35392f08253068c0708128805b074409d802d12530d84b7f909e91bf0daca2947f584921e5a0e8c1d10fe922e61b08707248a55ac37d478389ce1e0a21bc3511ae109fe09a84c68277237c8488249027609fc09d8c0d03a21c0c35a802d049223dc60183cd273e2d32189c65923fd04ee189813b03a21c0c0169091086e24a445c81c3049249ec492c553286d22e612492cf16cd10de189843690eb04d4324c345296915860e193028aaf4e4c974413b8626074438186b5005a42442ab813b0a96163412488630ffe1d8c2b08649259e26da324c249037a04140b8905516c6528c57c45618492263453b944d148d04ee09d855686d7042408289b68277424412488630ffe0dac1e6813b204a31a229ec1bd07090c4e0e883130d6a00b438188f70a7a0d1c28a93050c260daca5b83cd05fe52ac636453d8d6a00b438188f72122092463b8c4d10c621ec41488530ab10c4e0e8802d0aae4244189436b849231245af944d13d90c4e124886310261ad42a6870306d60d1c12494a10aa6159c18984e706e252d4a588935026a) (ReplayFast.packedGroup 6 0x2fee36b8aca81df07446ca8d231ef6074432e86ad01de2fec3438d0310c2395438e8885042635d45874bfb83a22fec36140ef959e2d1c16a80ee9ef74aa469186bf06864784810914f022a4af428b8d1a9ba70b5484d4d9583a2463c6b0cced1cad340e56e82d52529298653092ad17b915a61e6943e88af49742a684570ad13236a218c8a977b1b1c43888292e452d0634688530f2a5322531c2cb073908e61a592f483a307442d980970a120f043198a6304712b7e1a691a894c707442d980970a12195c90896bb068a3fba04bc6bf012e0c8431981d114c64844376949726420f0411c4a638c661afc04b83210a32356c85648cf868e52c211cc5af1919074611c8adf069a195c04b86bf177a233c28481d10d4a16dc1908d030629233e35f809714c618cc46784351681340e1bb961d053e0a6404282e6991b16548564bbd95be025c35f832107b12d0619090a495bf298c11c863315bd2c7680b846e94c71c147b886330d6e298c86b80970e0a1adc7b8863314c64c1c54b8351037224dc5de90ac95671c1437c915725552a5e7b493072c860ddc8ab4a8585e2374c19d41d183a23dea03fc0c300fd233e04b86330d7e14644674a6385e20dc437d8fa71cfa39ba467c64506423e221ecc34506e23654a5842378ff208da11cc0970c660f6411c86870daa53f43608a97191a30948c78871197e20a47c745958db21b545ef43d987b218cc54288cf0d76165485692ad0db21b545314a85868a0dc4a58826118ee1c1454297250d8e21c4414886f0e3a03cc9568ab3151245ec6ba85530cba4ff2542ca1f1509233e76b88ce8b5f1b1c43487f90b5d2a1607992ad154529762739154919f29749568b408b3f045436a90b11a390f6631982390d0e1a4c36a86c101e621a482b879529922c7211cc6c30d761ae45c78aa1264e32ba077c6d92529025e2cf8d610696233c2d993210c72340c90896bb0dd6534c04b822f020249d41ec86b72c0e2a1494c40978dd60f642d9834b0d6e49d4b0b960701de2a14aa4809725324b4c11c831c919f0d9c4678fe921670b7c3838c769fd33584467865706963bce3b982a0919f0d9c4678d610c66358c56fd4d30d8e21a4356939b15be498a76dd4d321ad0b1e35182c69b634aa473492bb0ae535862cf8db10b6618e4b5d8d609b63348c734866d058a47847df459f8b3e36c4170805e9b63167c69182bf01aa0b925adcef315f9243e0ec854d06963b6a089d5fb0225233e38383671a460afcac6459f8d6e167c2d98b5b0696233c32b829905421424045950707ce0ec41d69431271a5aa430848cf8b3e2d6c35f86ad0e0e0d9c69192a91cd20da46b182f71d16154c28e94d30372073c237917901763714487927b119d2d6e2cf85b30d6e358432b834905320a8428480472a0e0f9c5ad83b1286135862f78fbe82030bcc08045ef85e20d7c8f09021104a36c418e459f8b3e18cc35f851d0c8a42ca18dd5f9219e0c6a2cfc6bf0b3e49746b183630a3217bc8798fe895fb07642a6909915f9167e35f963d22b2045499b86570dd61c3431986b70c8a4b943518d610a32392c2cf8dc513514cde376870d06be0e740ed805ea2b358f48ac85e087c30f841ec8b6c8b2b4c04361442d885a10c42ca532faa12458c92852ad82124ab49f186c0a64f04249365323943e03ca990c6392a394c7e06a82a0a5ff12fca788b66a5e315b405d52ed8dde0a82800c6390a25246e343891a846f400443d41d1a43608dc0e84f7f990a4b825adcb5b1efe09b2975d21b2a7d4b9632285dc8713535c1c48338a5a739bc8d090cf016e116c29f52c7a27a14e420d52bf8ee610ec2415095a0d242528f1c65d220124b67e88269045e24b405a91e2a57702d41bc8c769f7f18cc7df50958dde1bb43b990948b0b1614ae2837724394ae61bc812b06394abe3b9901f0539167e6c1936f0b3d4a2e50e844513fd313e9458c4e97fb0b6c5fe460f8cd2183a639cc7324c1438e1ed90e2a54b188467a428d8c523312022c0450519484e90982c286d31c1c1b4965497fb0b545794bf78c522ff2546cbf7151a13bc54752958d5a48e2807c5a7026e403a786c2db1e192fde27484e715352f4e1e696dc95bf1b6436a8adf17ee556c5e95281895e3da293fc6d70db22b6a93ec2d523590a562a78294a36f189c8db52718dae1b644ea526bab8a3ff2934c65f2215122696a8488a4cb56a442e5255859a50ea929c01b01253e8e053805a9f330fc47cc4ca399463e8a836c6af20d948ee22288c69bf30c5c86786fc9b3b36746fc8008a46f1b6436a8c00a46b3f4411786faa4630f3495a522983521bf28bfc159035e06c437e41478ae2051a708c61b1c213f6e1d9933a9473071451c43c5a60e3dc42b38f690a8a0ddc8bf83c497d7136c36b86d91fb62faa51cc1bd147129ce9148a73038a2ad2539c9eb245229ca90bcc8918a2111463a51d580f224522b4c5690175473690089ea9f67485c4ce4097960e025c054905e9f33168c2f891d50b893e4e66491cd17c1174600e802900e2047422e45b98b7217447cc840d1f25328e7d98cc5078e0f2c6514fb387920f2c64745e99f6617a2914c1bf037a310290bca21038627aa904c6af285147eea41900ca3cf1b5c36c8bf2a0ff1b5c36c8bec9e9b1b6442e4e4589ce49da71cd76f052d0ad67b78f33047e)) (q (ReplayFast.packedGroup 6 0x81480483ad0e021b8405a93190382082c2a0813527714d9601685b316c60dec48e8c6b18c24e3430886570d66092405c90df09622e6c13686f90e02318c0fc86e306a2510415081d1012229da630c02d0d6e0d1417893fd296a1aa42a981350a6a318421f8c52a6c700b42d986b718d22d8c137935f17860bc49fe8c590d522094399813aa6bf084c3c6d6270f1a583a62cd4b106e231629aec91d00592bbe16d82d515dd4d465cd8f71024602ea7d1c0171f454d3e11182210055424e070909284070b2410183052efd4d26314814ea6874d0c0c74b59910a07144f4c9e916b2084c5775343831603ac58653418dde1bac14f82a105724d9a99fc4352c794cee31b96baa66f2c6c1098b80a64f01ac0388486889f159c227531f89ce551a6c1c64b0cf534b66968d831a154b9631a96b8a5a719549d7525b8e1a3b5279fc20b1ca93ce67e495570416496a735cf3f1cd6141c79c4ed58d6e3b5295cc6b326492a564d8825513bd1cfe2419173221e06240494333866647ca24ec73f0f96141c24e8a95266107eea9d81faa5630b5416d89a2835306a40d594129e633cc411f8f08a4ff0b6c903c2d515cd3fd61db8ff4941f27945074e7585b639d286fc0b921bd44ae02f843b01a65a127bec0191ef9447e96a8458a0a71dcc98f805e9f87017c76ec0d72ce53b5632a8fc288070af449a4401880610040568e069d2b44ac90386f881bb037482d4b3395de414c5994e3186ce0c6c9544e2fada626c2399c4b50e6538b6791849d1e5537f67188e2d081238ba6d1c6b32c211b3e31b86ce8ce319c476a8edd0ce63b1a080c2630201367e1a6911e9b3b154c3e6484f9b3a367c204884f1d2a213c6d18dfca4db5864b028934a44b486cb0c8338a073505c01582232071487e31e928ea407195c2db82210bbd470e2a38396a31f1ad48c751a9995a46d28c7c7031fc135ae6b586c2a31721e4aab88030cba545c986504796f62f546528b13194e0bb48234099813226c25c1cc8719be331ca968ca48e8b4fac5c1409993fe045488d80990e8a26728b1c6d70aaa1f328afc65f2aad45662d3910a8e3f0d2c38f481f8c3e207a8abc71d2ab94556912955ca29f1ac43598b60953b06f454e51138a9e444a87ac23d2a76080a879c3db07c6581a853c6b10d662e02852d69f0c823bda845cabd02123322835ccc702122aea832cb1f021229021b1c36320d5418e3e28e0b07820ae489e91b49907488c34a8c82a07f0d2438f4acb843208545654e1da1a241948318317016a04b230dc0090c3609dc70e4df9842a08644cf42f3804a0bcc6fc5037941633040df8a988b7b39bc2de812c9d9339a42b992a886cb0d2c1b28ec88ffb0f2c3fe50178db21b544ee4fe98d6a1a8c353960c97a71abc5e94f998c323e627d6c615175d20f627392b08ffb0fc435e9025206e1ff42a9883d1f5a1be246fc2f1068a53541b88c76903f207c46f44d98d1e1a4412494750c4e136240fc81f15613ec6357908a8bff0dc42ff4fad8cba43d2147c659051e246a7c7c06f00d60a727c4d089271a18327bdc0d7091516167b885849ee71a847f04f35811e0f7c0244edbaafa03ca6e8c37124ad36561af92569a0701bc8e14cd9849a5062656c091069a153c8ee85e7031532362a7808d275932062b79648977b507c82f4b8d8eb24e2a5bbc70706960d84ae694d5248a374437d45e781d657fa271d40d2bfe508a267cf131e6a08fc7b9444fa4ba0764386834b11a2138c22784cf0bcd2d6e85091632cc52c26438882910de1c7443487c123362c225a3c90f16b6417a54fc1f905852a2611380ee950f12041e0920294a321ec90f92c3043a49fa50fc02702ad246e48d81d119022a1c6468b769237320407781d1123618cc5288a1f0d761b0c36a903e94a318cc5cf8a511779287e0e88c81153e2e34a218cac9237246c31995d7143d246e64081d10db2246c6764a1f8c6632040e88a1f19b1246e3198c8103a2462c48d4a6186a24d0248dca61168d1ee635687b70f72246c43d483f95121b5441f4c81ad7e31ce319932298bb49b4343869320ad155e083855697831c14b284205840a457a2ddc34d17810bd617a92b8820316ec0804c47896a311a5fac6d72aa52f460538fac86ff1abc1bf4b3f86ce3ec2563cc812041266e0ae8b3e8eef05743bb449f85e6429a077c0ef0c66348c363886f0e3a127a077c1d10c6603bc1b387071d164aa469182f7039e11bc734970301760b244cd8773052d266e319865b1db60d9c3838a5504721a847d847b1aefe2a12077c7b12d7e1ec4077899b159203cc98085a51a46197473492a906ce0d2438386ad252a442c166824d073a0a5c0d581df22f1266e3d892a91a4639a41b380ef0e0e3dc4983899b2d7e4b0c85647b19a46197407781d1158e2b243d886c10d8621bc36c871d17ea35d45e84ac99cd24aa4691836706921c1cb8391e106de597423780d307392b1e9548e691a460d9c3838f71260e266c83f90ac93375c1c8f08fad08dd03be0e880ef1a461974564899b2d7e488444292210d5a340c10a868718ba2b124cdc0ef2552348c1a191e1204209348a78ac70432045432e8c7313363442563cd95158d2b260778367260e2c0cb5f92c3244208549ab8ac896070d9c98387d2958f2b145818ac69b2b08549104d038d86488436c8215157d) (q (ReplayFast.packedGroup 6 0x57dc1ee84e0809327d4621864b17fe07c455d83d7198e012467a81c3175e21d489d43df83861efc3b2838524aa4f5a024c3d70092195c35b8cc70d62192c5ff834523fe419c6528cf10dae21e467e903b10ea5422024c1f11576331c1eb89f5188633e41ef8baf20d6499c54583c107964d84643804900e605c40de8a2687bf2ebc67e81f113ea310c55d8cf50386331c35883d70c962ffc36a944122760d4409a92e287af2ce40f88abb198e2ebc83583d704262ae21ebc6910d26493a0f8c64b17fe534c21b8cf913ea192c5ff8c4312fe2ebc5c18bc319fa169436a83c1256a412c83681f106a2082c1ef83d71b6a1f125e1ccfd19be33d465284c117060f045d7843719f21abc3258e5117fd2e0e5d7843719f21abc66f8cf50c962ffc5e18ca51706130467e8e518daa4a7c43e8073088a33c46638f9f01fa2a2a5e1d5f7088233f421b8cf90c962ffc9ba824d119d2e0e21b936119f110de66f8cf5178632942608e510c962ffca69843704c609348f28cfd0daa25fc42e87fb21c633c42a4814d2d02295428492991705438e36a88630fd21114ac2920d23652f0e728864b17fe25fc5e14e5193ea310c3258bff29a60b6c5d7820b086e09348f28cfd0daa35c443d86db10f20d443db879d10420e1418082fb037203f434b8e5123ba578c329443793ea2ebc8ef8cfd0daa310c21b90e2a3bf27d416d8c42a1c7192c5ff834723bd337e5d790e3262633c43258bff068e1c1466f84ef296a50dc09a85530a4e203c3fd8cc725d2289a989c3510c9639445ff50e393ea310c359854d0c962ffc1a390e319e2053498992011672221c0dc80430ace1faa989c6d519f9438e36b89f518860b6c6b8504b8d66221c6b886db03720b343ce91dd273a382a325c64b15762ebc17686d92095192e98c8baf05da1acc4fa8c430db2192c72a86db0f2e082c3df8a808c9727d46219319069a2ebc35986d91caa1b6c105879d0f52192c4438d71224a06e4166824d16b61bac14c464b8db233f46528baf0d6621e481d83510c964c4c871921c8c9733f46528baf0db227d462186b3245a214c36d87bf19ea130436f936b0c951b7e1a886fd0df6154c32e904506fa19ea325cbaf05da1b643cb80fd27021f9c98c86df0dc2096c42c8073026a462467f864b049a4d929b5c1b926054da637086df069a0214b6d8d40a6cb4c641a68baf0d663954916820b10a61f1414c8ca526c70b34aa25319967245045d7531386a24c1a545c6b11515323632c84cd191a291a93ec4cd083547963598baea2c31acc42e5157837256924facbaf13ea2ffc1768cc7144e493466f514184263952871c55319e25abc66f50a7842653e2825d71f198d31a635986d522161a5c3cb49f5a3c20d7c90d8c688e4f31545b2810914f10b5e5bd82131625093e28889f481a313a47de88690ff2203482a80d120490726393849900d202fc8b080a50392083c12782d71f9141064e186151389402635790a69fd748044cf4fad96ae0b645664e5b9f5a2eaa708c9970701186e30d8e109b4325ecb48419f8a42067a1c3c70d0dde0e1c2cd4d95802612d42cd4c6998d23652635c227166e35125b6d4fb16d92cde59b96a104322b4a633d0dd277d2cdeb508b3698cb1afc87181d098a71ab4a3692628d571aac6954c0786961adc383911297870d1c1b894b5296254c40a494fb16da098ca694b6d8caa25eca7f8b6c96c71b6ca3586c2968341048504af986c20d0c32b86fb248a31dcbb880ab058a0e7414e81831fd527c6083904b124f1e543fc8c648e3f0c7c38f400d96c62d046038367001a249c5e18c691b5d249e0068c671682301c493831f18d627c435c8e5b18a5249e0068c670c422d046038d230cba249c81f8af92c1e455c3cc4c69868619a2632c2fd0d3251e2631c2d326bd3186a598716968331a40068c670cbe1acc12486212bd119a617892eb15090036124800d18ca4b3c5b1450b894e216a09dcee70a15003609d865d16c60034309863718d6181457c866910a62154422886b0d8a1a24634864f049a2d045e18c49868a52c25a0c66910a62d8c53bc6b3245919a609d865d001a184c33c813b0cba2d8c00686130c6e31ac3028af905b6301c1a482cd0cae17f4334866b25520d9c383839d150a06ac8bc8bc32cf23952302d27d16825572006cb630b661adc09d8669001a181453b82f106e23614a82860d104a4b64a5888cf0dc6341ca1b4a7795f231a45e1873385aa4d7a302c5b30cae5aec2ec820b044629dc399400d96c616cc35b89271b425a4487983e3298e585c302800d0fc603e410586490e6529de35b82f12281298690091e51f911f8e2d98da12d220f8ca6396830c091cce72a8bc2875b0864a7c830d8f1640c43f194c90d2e258a09dc13b1a46301a09dc2db16c61acc124802d0b662474635936315f231845e1813b075a154cb628733061a21fa399cc6b05b60924631970914ee55b43e684b7083631221d6c02d123a31ac1248701061b0d44b93413b805a2474635863302762984380413b805a2474635950502762d8c2d98c6117860bb432b86330d6609242a983ad061a21fc631970914ee4c4c3e6820b0f8a31221d6cb63005a24742d986110c161ccc1fe83ad1e7e4c6209dcb63005a16cc48e8c611786195c35b824d271a1844305900326ca36141fe813b0662) (ReplayFast.packedGroup 6 0x16475f40f181e2432a092c1251e51028e0aa8f29238e10c42158f271e5a12bc051415588f25332008c15b0021043e2198f2880233c9c790801108120652008cf271e42448c392873d0066020470d802f1a9a004427e810f021a05540cac3af1e45055689187250f8e1f3c390846b00c6014c1d2819102820f5438786bd042218541778fb0821f020470d80e101c629d2008d1230e4a1cf4061802f02aa0044087412588ea0f4a020c1950102386c070804f02ca02fc0178069006600046a48d4d024a2f0c3a08743201615d4391873b0ed64a84086846308d23c84020842f07ce13741d18f2b03921c521e9c4a3000210e426f4095812a007422d42698a0e294a014c33504d25aa4379834d003600a41c783ea875f3ca4187c001084e017a149c5810b0e0a4a167c483221e4202139c6150c3a2892019c0331e4e07d68a38f2882c34b44076c4391e5100ce3b98032814719bc7974033800200cc1608f2080670004bba8dbd02c2005c00c803f1dbe07d479685c101465a9c18a846b006603b475f83ef074a123c1ea85e50f86482c3e58f2b0322141c8658e6683eb000402f843d1e5107363a5813281db00040768e67025e41f470d41618002015a0aac46b07a503b68d08001010203b47944119800203b689c90691e423a7470d815f219e3cac05184070872109c7938e2d018e15dc21280c58ee636f2051c00100bd020683e800198860ebc79580d31d7e035c793857709262e0c05e80630232132c3f787ed0fe61c8c3b680a3039a01f4000803103ea3b7c80f8f19059e0202051c0ed1c36034c75f80a3015205740b080c48233035c793846b16c23c82076c0d71e4e0ebc79580d31d7e15dc2498b83017a00bc0b284251e422d84adf807c8147147c13981551d3a028c6de81610da5028e051851f02aa3a74139815d019a3afc0af8e1b01da04620aac27302ba028c05480f705e20552139c6d3019636f406b8f27075e3cac24980a3170602f42bb8199083a3c7c1878e67084a3c84225855d10361d0c0928e1b04e63ca2225c3af1e5602b42838bff1e45109623595bf224510761d78f2b01ae3c9c20e81cd06fa321a20ec3af1e56066406b8f270aee124c3b388170abd0ebe06b8f2701aa3c643398f2f0dee0c6a18acf29084e3c8a139c4332565056e8348f288147028c79440c59af63a72051c0a302b63c8c0658dbd20d23c8406b8f2701aa3c644b8805301ae3c9c248846b1576034c75f80d51e32018c06b8f27018a1c8433a8b391e59056e6a580ad02b63cb406b8f270cde3cbc05186f70629056e2128d848147028c79580d71e4e15dc36940a39e56028c79180cb1b7a1b4c031805301ae3c9c2498b83017a02b40ad81f50fda132c231846708d61744792415b975e035c79384931706035478c82a9054a3c7c78b82730fe21fbc3e787db0e460ebc79283ab08ce59c46bf844b0a0e3a7428f8e67066a056a1d7c0d71e4e02f405583af26563b7c0fc91992d5209bc19a841d01010ebe231846b075d09ce5c180d71e4e02f40568d4b0996118c23382731e490ebe79083af0c0d25c63398f2e8ba35334790427388b64b242e840a39e5609cc0518f2512e2321a20ec1611d39028e06b8f270926028c3f787db0e461074643c0d51e31107606b8f2705520a9478f8f17019636f4643841d1e41321e99691230a3e14840ae8e771d39028e5c180d71e4e02f4265846708ca36f479080cf1e320aac051427384e6310e0658dbc92e3035c79386730cea3cbcbbb8f2c84e709cc369c0d31d7d028e33a8f2f01463cb2139c06301ae3c9c7958493170602ac0dc8c4303ea000406a8f190da63c9403f826f04ee09cc76f91991e2d1b4e06b9003084e10a42cb8f2d0da618cc4b84c439706035c79380bd015a1fb4265846b1e422ffe20c8f2897073ca406b8f27015a2e0c6218f2d081e2ffa621cb83080e04f45d7cbaf1e5d2ffe20c8f20978705948378124975f035c79380d50ce63c625c1c40701ae3c9c79184092c7a3c825b0c0d71e4e02b42318467299a3c9259cd32b203a3b7a55dc6f71e3d29d674e8a53a342399a523ca030386263a513c6af10f127d668f86f0938f1ad438188f68ccb1994a0943378c6e0cda4bfc6b7222525eeac59174879f0b5410a8629079d1bd63ac91670835192e0c6824d281d03ee07d96010055170e3658f648b7717142e1820b20c510de90194170c7a541a1ebd4b905f50826705820925350dae11382e31ded0cde32a86b526524fac2d983e321e61aa408e8a53138d07c61b589ef14ea040c5b041e58cae3de20e0d1f508de070208bc5a724d1036e06d91dd069a359c075806d07ae024408b87c52536088c110934f148e42fc862913d2922417a08bc0db23ba0d346b380eb00da024435b8117269e0f6c86295f725aa0cdc9f791f2822f036c8ee834d1ace03ac03683d71c160794a7d897b0a120f6c0158263022d079670582b9069a036c6b383d70d6e0534963976e822f42fc82f40db8cae036c35b834d2e39036e1eb80910a9e0d3435b922b25b6036c889811708c207c49d08437282e40e407d814b2bda051c0c686f5210a079407690eb253510de8da83d70baa375a0f8c3d70a9e48ac2c595ed086d045e1eb8657004e00741ed94f303ca02d408b85ba81b7106c06d81f0886f4d3c6eb43d78a9e1adc59e41f18836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c1a5800f006b0d9c1ce400f805e13e4353834b0a9e07540e79275167e1c1c1b386fb1b9e003a019c8f3023614e4241402f805e40ac04380ab0e0e0d9c9548e8b0a6e441c241402f8a9e58e438f854f1902051cb1c80bb0e0e5914b2a844f180e1904b4f801f0df60b24bb88517099d009e38387c51c161964afb91b51b163f8c15c814720f5007e603834b0e0e089c04886592bee3f8c7b98453028e2ddcb2e8a9f05390046383937e801f1c1c16483672b19002e05582bf2dd50006794830f00163afc8778f2300163afc0008e67001e141c7958f29221a05743b981251b79003e00780811c36399c070801f1e4a3c8c1d5849700a6002c75f8069002259c401c87410fb61c8c6b9844d0a3e009c79585211d3a00cc0ae81751b7a00bc03e80c101061c4478c826f03d2094ca6b8f168067002c75f81a5080e055c00c91ec804f3c8c00f8f251cce003c01c87410fb635cc28f87470ee21c8c3a8800b1d7e00040d5803308de3c5c01a80410dee3c7c02c8e9d02ae4a5c00c8027068639b202cc2af06f6066c1938358806b057402c80351d3901660ae800b1d7e020470d806d02ea482c6de8f19005e030403e403580163afc0d5800108de3c5c0408e1b01c244cc55d40339e46007c79283ab092e399c007801107f200e43a087db089a169c6b987470ee259c420380811c3603840298069000235246a68f2f2526199c2f690ff1dbe00d438881ef0066148c74e404180163afc0d5800100b500ce029801f1e4a01a40408e1b01c20eac01a871103d2002c75f81ab0fb635cc28f84070002010478f81a100b200cc02dc1e30b123ca2019c0811c3600d439d872300163afc019815d02ea04346de820f010501661bd8359064658b400c805a80830cd4b0e40399cce020470d8033024d00460408e1b00661f448058126801f007c792800f1e4e0044790846900b100460078f2708c6002c75f8f290856450a007c01f1e4a11940ad8f208017002c007801080170c54203800b021e3c82005c01f1e4a0eac005800f1e4e15dc063849908ca132c3f880390f9e0fca007cf29087200cc0408e1b003e3c9400581991fce3c840078575008201660b08dbc808311a43b4400f9e52003c00f8f250102386c0058499033201a400084db09c2118c2528f2300a6024c397872325424d646de400f8002003c07680391c123c8a01cc00b010209a428381191e51003e076800f1cce020470d803901be038c96f8e9c8073003c73380411e323fc476f80a1013a3f9c790800b0332007c79280811c3600cc00080591e2e40d415881ed1e3e3cbc01c91151a521db4036806b0aea36640e54059801e399c0208f1905463f9c790801f1e4a020470d806f00b23cbc15b8f1f036643e47918f2926b236f49a684691e5a4a848b481ea80b3007c792800b0932020470d80131a5206b42ba8e9d02be067a020c00105520a941558f1f1e2e3cbc0379114801f007c7928fe71e42002c0208dbd25a2020470d80e1003e3c9424c8033080e108c0518f2280173ca4795800f00160046008805880173cac0078001001500460408e1b02ca0042049c0bf00b34b446de400f886610e41d7843d1e423c9c7918f2d001e3a740d89703000219d43378f191bfe3cba007d703003e3c9479380c70102386c01b83ab092e014c034800101c6057c0088dbd0cea19bc02c8f191e5e3b7c15f8fff001e3c7c3e190730e1e3c5c0f4828704cd016600086750cde3c6479782bf215d007e00f8dbd018a3afc0408e1b02ca07d4008401f803e3c8c8478f28803f031475f809508ee3c9c23180811c36016479080331a92353400f8e9d00ca038c0c9815f012605040aa819500e2000415180bb036e3c7c81a82a91e320a1c92982668283020470d80c51d7e007c74e815f0326038c0328155032a025423b8f2708f6118c02c8f2100e200cc0008d491a9a46d40c4834701260a8c05d81b71e3e0adc81a8fd11e5d024e2048491074a014c06380370e5a1cc483887390f861f3c08683d502820844932401f82aa025423e847b1e52352c00f817d0de2161c128401f832a00040388155036202ec29b9317252e00640498373003d055604a84771e4e016479084090922031475f80c708c6020470d80331e5605540cc85770396132c0af87f11d3a1f3c1348190832b025423b8f2700b23c842048491018a3afc06384630102386c01984ad08a63cac0aa81990aee072c265815d02be1fb474e849d27ce399a04ac0c51d7e00cc0ca8f27018e02542568f2b02aa06642bb81cb02ba456a04ac095018a3ca4040915b0076068c2c088590a6e557a0d1c03b22b60254062808104a221642a4845c812b031475f81951e4e031c01980011e5606642bb81550396057404a41559e5205543b381a300660164790876b0f9e3cac0628ebf1e5202040c88269093a046608c8e668347016479084070812400c791419587a63ca2078c51f08c103160628f290102386c0788e9d02c604968a3801081e3018c02c8f211e52020470d803301e2399c07081a71e56068c0929079054606547918e2d2662141c3a490770faa03048978f1908164d347964195883e3ca2092cf2901e2399c0d38f2b0102386c07080591e4200cc793812502ab423c791412588121244051d3310a0e1d243ea912e80b33ca40408e1b014636f4092801102ca) (ReplayFast.packedGroup 6 0x26dc09389ba850b084414289c8853b1abc143c6d710f5046e08d815582c2271208dc6af050e26dc08d899f02aa14442cc89bf042a1b5c932415582aa26e208dc9b9023605560aa89c882370a1c4db954d0c26046a143c9b50c3226e498a883310a6094e25f8590824b0c7c69181250e060d9c0a0ce3105e65812092c5bf028226e43148124828305044db89bd1376139cae889c10d5e094c4cf918f2386261c4df86d70aaa10fc495927a84a718a43454141880e094c2df86190d6a0a744cf828702810a76137829c828305044e0429d8b7e26f435e80f30cbe020c7cc42878692049418989b882371abc079812102360a1c4c38a2720760a8c32e949d1ed20a744df42a381e655f410592b507820484357887b10a6289c41085a52482442c96287b50cf212dc126844113720b348b99110853b1c0c35a8553137a13bcb57912d137226cc149c54b0b190a1e08d85a5111a15348c789bd13720a1c32e967d136e144412785990aa65cdc4df42879ee2527449a8f690ad60ddc1b895ee850b03cc08dc9c10d5e1b5414282870cba348c49a89b506a221eca20882310a6261c08d87030d6a3f847f542878b4a1abc08789b3111a0c7c81f910b04aa267a142c9c101e6169436a86af06e209a435a8703125224d4a0989b50cba154c708837105e203cca6995312cd213c44df81352b8626e2134c9c9042303cc36a86332bae26f20aac617079a26ea092c9c3024a055404189bb04d208444e295d105fe27020aac125138605544dd83cd1a46172c32e883310a635d472989c082ab04944e18463136e0f244dd815507ca09a411386431e0909a6108825382aa2712092c9c308c62724077820b01e616940928fca8423168c3838349079a341441b821113660d8437d865d2962336407942118db2464a0fbc6310c3a18944db89c527d6270a011d54d204e1ad42d9891d00461f8c0fb951d1f52408c1828fda83ef45dc83084fb0406531a0f1c5b32636078c1124023923a16cc091954d204e1c143668f710d6a4cec32b93291f520c1c1019413004646c4b62829324d507d6382943706e20bc4b808fa70ad61becac681a7a34202ac16281a683df042454541e9a51628a20f1d6230bb5074e1788f7e8397575c00641c98b6a177a0d9c9ff2d2626720d3c36d290d020e6fc8082834b076c0e98369173602ea0d1c6b3293d068688d9012833f00ec9a14195a5a24d0a0c8c6b71f0505864dd808d01e626dc313883d1379043e4da810f1365023631d95d1137a4a3c04689b482b70b549174155936e05544e0814107ea270a0aac9bb21ce270c4de89b70c5e139c0aa89b924ee03ca0aac62f0d6a152c59e8df9237d050672c89ba824f1c0c3fe41258d7626f208cc37b137a046428b89c926ae0c846ad4119937a023635a89c12d5a1c0c04680fb82420e02046c10f13665ab44dd888d0372265c0468347137e4bd497d814d0a925034abb80430316009417c878f01f5043e4e096ad0db2043c08c8380811b1b5c04689c082330714b5689bb132e06e436c886310f61ffc4148853021e26f48e2902501fa0f0408c811b8ab226e208cc6d910f6043c38188530db61e448ee899f023212dc36f9200823347744cf88f300e62f1c079408d90c6204c3ff94ab24a20f0407e8555218e3ed44408135088212dc232818513720234043854f0e7d043e4e48633215a2722086c6d900b60f3443187ff204a2e2a00ac03707521c4400a95210b621d041f890930a1d00be870802e81db13a48c340e38c661b1a06ec54f069a024432587c4812b1ae48d185f281272e9c72d406d8a96500a02dcb7f0d66025460f809317b61b64824805b01c632f202dc06d01262f6c02d8b1901ba32ec32b92f9041637ec65f40e380da024c5ed8095183e1c0c1a886fb0cba0b6c31080a390ae4e02049c371014632f402d8b19068a0bc435980930671028e02d8b19068a0bc404a80dd1976195c03689432a0a4ca497c83b10416028c9a7828501f2406206ec09500da307c063c62901b903166bc90528147307c03680c50146031c31b8cbb16fe037616d92cf2b621a3c4b140c785b601b46a98d5516fe4b3c65d891d0cba48e2051c06d0e061ad402d8b191286184c31486351976315c32b82210446127c1c793eb16fe45942a88af50145031603680c503ee49b2062cb7f0142028e72a8bda81430dc4542409d863e40fa04ac94300da0c7c02d903f1631024e65f824d022d02061f0928680db32fc36a8cc10c661b0c35d8caa80b732fc36a806d19821ab436d879d0c66016c60f86c30d121a346918b7f0cba0bec8858271252901b665f805b183e24a45ed873316fd016e65f805b04de3cf454886d5140606f486087b710f61acc5bf405b98c62dfa029c06d0102016c910805280db27a416d806c810726bc10989c281032bbc036c05b05c60c847a98f51087a191a02dc63300a5016624a90a880a72ff41138b3705c60c8477440419d263b6a01ccc4119ee2cd45fc8c63174900ce497801f8ace3da4165921c801f153c383834b180e003c8e982391fba58ec6408147003e07540ec80bb06d21904b4f80278a2e35a200fc707001e153cb1d801f004e3f74640834b006a153cb1d80dd005f1c1c172964522d9003e38386e50cb200bc47b86a709f2003c86e90e1244e2cfcb6582bb1ce62eb4019897a801f)) (q (ReplayFast.packedGroup 6 0x2dd43db85bb0a7a293a12cc65d22a906761868ba5033a2d5cb878313159a0b5412c419d86262b34079819d1742188453d8f410272534c4cb419d81e62b3418995d3173e0c5431a8b6727d62dd436a805b0d62555425c885d0ff647440c38b8b033a0adc812807f29a6242c12a8138862b03cc56683132ba62e7c1868ba50c6e0dec17182d50daa354c8aa431381e60c345d28acd0cba197c5d08703123a1bec5cf8351079e18a409c96c706c220ec2538b56861b18cc07986d506190c2e319830b0d810c3e09c86c12cce21a217cc7030a8e1ad432a86f111da0cdc5d08b8b05f22d5c1a58343251e487c18f8e691a46470c22a92dd16ce2b341f882d52ee23d3a17cc8ed066e2e84079865f05f20ada186c30b0d850bfe17f8b7486171aec5c542ffa462016a17cc05b0d621b5417c9557231e2b3217cc37b0c2618d45b382f90c522e7a17cc0db27d63624a698acd1f5a2e8410583b902710ade02d8a4f171604843c189c084b3048433c825790a651fc02d419d8242046c3c1805a81030dc417894d10b3a52d203bc371126a197417880f302420b6c38188ed068a0cfca6a824d04c631dc03b87b710a60e1433c86290c6a2e7c5b389970cae020203bc8450c9e1a0443d4075888a04dcb2797352142065c3cc87930f36210481d879f0ec63f04294919d02de1a5427984f504ae096403b80750c9a128483841638d66218a060c30d043a0b6414186b303fa0c040b29560806f08742d282ed04aa42749dc85c90f321e4c01b818710821e7c49896270c9e194c89280c102c611a415b849b033a420a177c6b726110ae61a183611b5e0bc4155d54115090aa668396f485470d7c0e94273a1be44da134d2d100be58f47bd41d78a0642720bac2d502e7084c28194c882732d1402d89d701c22f92094d01b0d1e4b3a070d24d0d265132061c4e727a1025e1e5805a812718bc10c82db0496390c3bc40298212016a00fc01f24be2e6c0148f711ed219ac06980ba8067097c30d8627257900a600f8f691ee2497c335964317360d5a00fca9724be159c38285450052024c0eb81730a7e007c5c6803281270454014d25f005200cc154402980520a8c7b4865d0b32164c2b38705286e3b442a284af189a14fc29d95ed0a3204d40ba86a7085a120c19086411c3a2f2c7fc8097208d01fe061842480530a8c2cc85931ed2159c7b8925f0a8a0aa401981d7091a12bc259853f02ee05d4bbe85450ace14ec34f870525ea14fc8d0930706a250dc76880291ff23b54117809300fe0c84134409383a218cc2eb8321189d01fe76893a30ace48dc026813900fe3e4c6138cb105b239aa03fc107239901364d88ad3020e2c7a014c5990a32101c2a285670a7e46842ba851f0052120c32d826f00fe18cc0498ca1009a012471b810704e501fe09480e11c823e847d28de3006e01fa070c0e1001237d472688511c91038601b82b901c23a0c743807f1b2d038607082aa85733eac6f7807f1f5d0aae28390db0f66156a094cf971f3a38f473f81291f29013631996ce805315142b3853f0a764c1c00f8f690e0a50dc768804d1fa20824014404d89ee014c104804d052d0aa62b38705286e0f12151c545003e3da42b38705286e0f1433684af0a7e05dc2a285670b321c14a1b83c50a2230fa142cac1148909a65fe8e2282734e8c2a287050ace048436d88610f5221041348bab1ff20a140a6882729864a0409c428581e62d2cb048e8084d34e8c090885d0ff621ec3db8b87236e2dbc5c9902507824c4422784d3236a2d74b2195b915a5084610c8cee83ef0d1453e4161a29a05c2092c2191449046e08d81191385046e0368211024a272208cc06d0232439c134411980da023432a86b72d5a1c1c4e2811913924fb4435811b0a8e4adc7a689b28237271408c89c927da21acb5696bd137d046608c806d111a0b540fb4119ad5a046c036811902c226cc36c89c50c4222348aa81f7933e40fc18f806c82c32714310806d011a195435b87071ada4adc57c8547133e26fc36b915482374edc036411993922714087ce2b01e501b6046806d139207dc991406d80da04644e1406d80da1c0c4da808d2aea144409082a9054501b64db89b5011a0b6c03689c1021e13145c889c7130d01b604689b5136e0b6c14289c513765ab40b087030d6a152c4de91d707e201b44d9858d05560b8c6a8406d811a046c4e1865500da152c16d86d9212a0552155c08d137a152c38186b50b1a462c4cf4285936e046c14289c28553530c08741618c6a26da08dc6270235023604689c30422272408cc11b02c24102046c21113920aa44dc808d0232094e8138703060a0c1c1858fa6811b08444e4808d050904664e29305251e26d431082db056226cc36c82ab06a2094c4db851102310aae49a865d055619e2158c37105e203d449a8e7d0639094e4da850b04a50aae38e91d1137503d6a47837105e24ccc07a8664855308444e48637138a18f44db89b9097e184c4dd841113790a9638392f685475ab470889c0850b26dc4de828513725ab44dd952d0ff6048442e42858c6e56ac31b888d066e008a093c6370d99046e10889c9024a0a1408d821113920a8c2888126854726d42a582a505b60a8a152c6d70b3226fa151c21113921abc0aac6db23961efc25b838503725a12093c2111392055410889c9137a) (q (ReplayFast.packedGroup 6 0x113c382844b03b647fc32c85bd00a60d9c7d3444d844e39e47658efd1c6a04bc04141db8896134c2a5870503b615acb4f86410dfa166c8668d5c83b7152c26986e5264e112c226844f08a602ac382969f0c823574190836703b65d741ce44538e0a02ecb4f86411aba0c8495483671a4616245b4444f8e0a15b49148bc0889b134c3828d8d089a1b943b980d30582079a226c4d30e0a36347fa864101a650ba225c01f0d6a55345d1856b08961aa49ff838888972e8caa696c5071110d616d8a6e88633db46f38f5e885f17ec894949c885b0b5416d8af0856b3bc478d82410569100e15f840288571dcc0c744259a6e34c433a8d2e88471b64431441f835212aa208cec51ce204bc71443fd87fa104220ec41d083e3af41228ec0883f090411f8ec6883b3ae475b82431d7510464c289a3038626b21feca3915da28b21fcca4713c50fce1e5939487df041c54543eba13a04e21c8d66302be4282119d2cf0b59056e26086b123a23f9438e86de81cf0b4c0e2824b2086430200ad6ad07d607941c88139003e49c44e8885d0ff6201c4158015139e54b44e94015872204e400f89d509d249c4068870302b62244447846313a64ecc81291c513b20f0432a932913b62ac41f890510d7a143c2a980e70df219742fa85f1046600521f5c0d1072204e41d289d9003e49c41f3d2cf02350e464e989d1202e0f9c4c484e707210f9e4ee96ad07ce0fac4ed43e793a603441f789d9123a19741f98657265227441e083e687e71b544d083f30e3a47444e843f382b635d41f989cf27d607921f7c6d501a2056c35783ef139e463c4d090052d8d0fce262815b05aa19fa1f7c15b1c8a27421f5c3ef13aa274c277855507e627641f58e3b139d0fce1f789d513a6155427780d11126207c71d81e5139e18f41ee8d89231e53ec8bb8da087df0fbc4e943eb81a2463c1f589a087df152436a80d10e06056c1f78ff913420fcc603915f13950fce4e884e70daa056c4e7887b10f2488c42988212cf50fbe06887030d6a27641f789a11fc2273c28689d087df27641f5c15b28ca046a0adc9d113a6405c0ad813907d60f04a7b43eb8c2603441f5954d03c90fae4e9862913b2405c4e880d10c3e4c7c4ed94bb139d056e4e889d30c52276480b86b101a218d431081e513b64fac4e784c1123a19741f383c1250e195c0ad89a087cf405ca7b43d58d5a1304ac0868723f90f1616d926e81a3277c35689d30d76034400f89d50c661b0443596bc81a3277c09c80d113b2274c35d811b13a2145c1e283211b550f4e0e883c98416234a1e2cfbd0c66510c4c4888f06f6301c58489ce81a3277c08d89d30d76274427386c510d21fe49da84851312273c31994ad13420d34048865901a225b44ea801f02710ee630a9379252255721d8d0311f7107960f289f883e31acc6b88e550db60b3410587a92c3e0a620f2c1f103ca0f120f8c3b9005907961d881e5134a0b541248613251e278408d86b30426318c9008fc9139a21741a8824d05e240c419c8301068e07c21e2c1e5134a0b541d882492aba214c41996c70b5a0f144fb863721ce27841718d532aad0f160f289a52aba214c42283b1049213b44e6892913c2046c359955683cb0ec444b809d03c90ee61d8865d0cbe0ee20f2c02d03ca184c4f082db0762092431b89f70cbe19e44299489023507964f082db078a27dc310865f0cf2214c419811b279207942d643c593c20f2432e83c50762092432b836d2652082c08d83c10e0627bc55c94ab131a2b7c4f943c9a6ba0ec21e2c5ad26b6086408d43b9923a27da1d8c9fb039718cc12481ca81af017402f963d003a02b406b8f051e2210241fe8f0a875f20cc10c85c687570ddc7d343a98a9a3fe21d2c5112ae90e8e31e927921f636221c8cf5502350e2699f92be862b1c3418a4381803e2d7a1b6c5b326750d662a38c80866706bc199435787220e2219bc4351fdd0c960ec8c46858f1a741634305860a4baa18ac0a917a10c4e08484e9026e4174a8d9734861f1444441430d8206526a011c63700450c2e3568b6285ff304c16c8b0485f30d1c19c42578d66217454590310782547c18042378d66217410993c684634ab402d419d8b4e4962087c0f3033a01dc476810f0d5a1b54a92410f813a2e9203bc0f300ee043c5cf862905fd043e5ab8231021e2e8416d87030d6a067432b93290782046c02d82370f6e14f4527834d25ea52ac5ca4237833a195c0878ba104624ca402d86b1078208da118c10f174203cc03b8b7516ae2e9431982ff173e16cc0e8830b041621bc16d877d0e3a091c33f867904624bfc32e953481db1fe440680ec80ef01dc0878ba10c6a18a45b393eb173d01de5ab9323174a0b6c12b8b5700ee0672087c621012d0436a9480f2812f043c04b8ba50d720c3a04bc19d012e2e7c0868b7501b6293c087813916ae0be45ca805b2cb2046a12bc1390db2016c358947f294a5b22086c10f027204345ab82db16ce12fc36c82570cfd025e357810f02721b64802810d16ce025c6e5410f833a0d142f180f3056e31845d2410d821a2e945ab82db021d04365ab85e3033a04345cf863d0cae016c5c586b10d7a139c09082b702720b6ca9e85d901e6168408b96c9064a3f4a086c5a30bc6067408682b78e06237a086cb5702420b6c08d86af033a04e4086887b2b62) (ReplayFast.packedGroup 6 0x1c0c35a817d02fe09f2045c70300d2018c03392351b850216034806300ce0214045814505120a2c6e1835b282658bc7f69620851753b4144808b010a1ad41458b85231e504c199911e85170a240a2808b27e65272144c14501160214032806300ce0a240d881b706b6366c9f989348513022c0a280852b121ad41ad905f23e6001401286a90ae6018c03480671b8602e425a84b121120a242974145938e022c0a283bd08be0eeca474145810a018c045806900ce370c1ad8335028a56b2144cddf047a36fa045c34d0d6a1c0c2464085869a1ad4381848d010a022c032806705160a244838cff11d10a2603280690dae0a248be428b80ca019c4818cff11c90a2640986af10c5022e042806500d2022c484896111de1f943d3881322fa2512045c0850936024421b870300ca01a403394ef05863a92042c7030936024435a806100ca01a4033808529de3a946928d270512022c1b6852f022e24e48d5896e8117018435a849b0e060214032806900ce127c4b088c712ed0216042808b069a1cdc29987eb051615bc19e83730175127e04886af00ca01a403394ef1a4e21e49ba903b129645f44b2449b8e0605fc1a686b504fb05a437841ff84fa07fa247c01f29dd09f61a6849e83ff051c0ff88dd04fa230cafe834711b6126c47241ff893e0d1c247834703fd123e24788dd1186236c24dc6d90d62126603180672b3d123e2478107232a124c00f8906891f018c0338895111622443f287a5030e242a0ffc06500ce2324b098902828f051c0ff848f11ca226c25088b10206124c24c448f8d6a123c24d827d1f3622aa24dc48f09361284444449b891e041c249849b09430d2c24fc1692bf9123e0b7875f20621fec24781092709123e08d928911cd05be03280631a5605bc11cc105023507fe0ff88bf1302253c47d86d504710d5e69588fa83ff260447d81ff091e25e48cb884d0f521f941ab448f891e051c386806500d2019c56f88c712cd123e0ff88d9130223ec03180670426123c3c38280891f01943cf96cd06af0d8448841ff91f6051c0328069003e259c0ff89110fca1e9c4098325a2fa253a0ffc1470e32358c1a58061119e0bc405081ff16ee0d5a0a3c147064a123c4528325028e123c4b388fb129e125e0839194891f123c24b88e5065e20543d487e5093324a4481449782d2465424b811b020a22ac1a5849911c6153c8e9449980d201949e283c72902238490f88ee892f01a4032917d102a1ea440887e7101e1fec8ca870b0d6a018ca9181090fca224444488f723122262247c48f12a1124e8d787e4891f2274474894125e624a4483432f80ca01a48be8fb5127d0c960a3897312ba254c277806500d214ac08788150f521f944948138861b01940338cfe8473019403191ce828f01940318493047223ec0a389110fca1e9c3b1830d117e34ac4a7430d91f6051c48887e50f4a21041868979232e2602186c34b0e0e1adc24641478e0e0d0c1b084d112b60c3445f814d234a051c19e86fb08de0c9425d430d91f60194031894f021250946954239861a1ad4383827d047222ac032806300ce046c0df816d0eb61d8c3cf892911b60cbc3428422861b125c137848f09320c3408a892900ce266c18f8e311196387a24ec5fd2c090c3624b848f0932019403187e50f4e1d8c695830d1135126624c849b925222b224cc7e505da1e8c81894c8892f05a435a870700c208e424b809d1151125e0328063093205bc24b875e8933040c084889a892f1fec818806105fa1a64280809d1191125682a8904892701844b98493013a2332249c10f091e22dc109806500c6016c0848d2b289e1d7a247c6b50e0e0d2c246c16925e910ae87d842a88fb1afc029447b8cee56f42bc44798b7e014a23bc2271c3111d6180845b9caa277c0838be08223005c08844558a8e2cf2229c11b21420052226ce6d143e0cf2225d5d9242510a6375822b22dd01b6087806d132e06fc522408181021bea200ca731f650fa636d87970f3a0bb4180821315c10ed668a86f0875718843148a22874710a49a54389910a020c0df8a3a84d3152c1d1865504d10c3e35a8ff48597395400a42ad822a1dcc85e9342808f0f941f480471be50a9e7848f0308123c3a062cc3f0dd603120edd63d080216e20c0c2a1007e1322064d377216d02f66d6955c80b3483c2d54051868a52d41b894b1286e06c458e86fa809f152c269840708c61c1400f8575089e060435086a51cde014437e86f91746166c199913506060b2cb4f86411d623d4c73c8f871f1643d4064804f0926000426582a710721fb2028c18109a61c140288d8d00b2190418780bd01560c0c63b40bd89a615ac02887051b1a016400f838922d6015a02cc77301a60b041da942e80a315ac2c481810a221c142a584d305d61a8422786a51cde5a7c32080590606014405e819b816231da02cc0591c6902f6350832106062cf401790950739016673c844d1d9604bc8d4811b140e4b3495e40518d421c1400f8575015602f487a8c770cda014419983311d560c0c73c8e351f0e00047588ecb1f1a066c097815f055a01620c0c4d303b60eac93c8ba308961bb400f818108a1112e1d5830f03b649e41c9854b09a61bb45d1844f003e077406684508757152c26981db0dd2113c2de8705003e3e9c1d5836721ea577a0edc54b09a6)))) (q (q (ReplayFast.packedGroup 6 0x40941e18712828b046c0a289ff14160f34545911b2a62086422d4145828a28a20a3c99d03c204549c441458b7e046c35986d50db61e743d481452a62005423a8453041638bc07e80dc828b046c359801f0daa1b6c3ce876514160dec4ce840122360f440b5845310ea26c2066c6b10db501a648a91d127061c74a8c406796f6295c03c8ad280cb077c8b3406387160782030c6ed08fe5adc2f3818e8013018c00480671272033443487c1036e252a004c063001218cc0308147232d0186032806900c225bc00f8705019a259443487a1101a059c4ac8145286d0186004863300c2018c07994ad11aa05b445d88f1230505b6004863300c60184a49820b0f722a0462e4067801218cc0338147a7ba211a033c6d500121ab403480670ca61a248c64063828e14bc06688690f42002403380630e2e059a031c17f0d6e051c29780cd10d21f043c4875d00120184031806712161c5c46a896b068a05b488b896f2306466c45d80db127105fe0a3852f0012019c38b897682df0bc4a5888cf06821b8c68386fc82d316cc35b80b90cd608ec84386110c7236120a3c0cd10d21e840a3837102fe0804a8284e500120ddc1bc837106a21fe43d086bf00ca019c0b7801f02d209e418382070a2609f4117961d24060f0427f832d120509f6032806900ce3d1c9aa8ea8840f16cc004863300d2019c31c8ad10c1e081c9f88f4884f3002431986bf00ce09e42898639040e3d1213cc06500d23e049aa8eae8403033443487a10012051c1b8817f0c661afc0338303066205bc7a18f45003e40020a3c0cd10d21e24030806300ce242c13c8201028e235213cc14701e5080640687a10eba019403480630fca051c4a5890d22fa34ac9718965029a22ea0ffd06108c10186004806101c506de0348063237905fe47787e5121105be40687a100ca01a40b781b70fca05fa0dbc80d0f42240c3f2816e82ff45f4483416f80ca01a40bf416d901a1f04034806302de259400f854702d905be0328069270d05b64b791891271051e36a8383001101860a3886900c221148cb80092d7e03ca0b3c16f01e50186434816700c221a40b380f280c321a40b687a10fca01820b7c7e512190186437871d121a1adc004863300c20d0c17891e120420d7c3838d232552535432e958d2aba16cc46a8b770551059e422816682db21144bb8167a76e25520a3c009123e1b549ab8918819b038c004c0cd02de051c06680090ebe1fec46e8917276a2462066c0cd02da230c0b68009019a0194031888b037a040c0b387630f7a4c0a0bfc8e922fa23920b6c00900c6019c16c890b030e1eec1c281bd02fa05b408d417d8426046a0b6c6b305b2018c033817c80130334004814700c6019c45488af11621ac4455816d042605f613c8693093105b60048147115e033416988a8828b154c29640cd82da0334004814700ca01a4031814511d22374455810f11ca13a40e18c7e828b05f40b68145019a051c0bb817f0212509c249890682ff250402d8917065e202c8c1417d82da0514066800900ca01a445a88b122fa20543d487e5115a05de381805082db0194034816d0eb640ec3cf817d028a1c0c06686b5001223a43f28907068a2de48f494b5296250dc5d88d070406112a0b6c0cd00120194031816f02da22d44748d2b128105be004814700ca018c457817711b905b6004806500c605fc0b6816f037a226a0bfc8ab1162125c444417da2fa14ac277893e819b03340a28009028e007c45588dd021e460c0e187630f7a1d840bf40cd819a051435a8009003e1c0c0be8139068a52d4a58837105e250dc0a985350552098422586650c0631da0bec1b7019a051c0be88ff1206460c084875f0ff612520bec169028a1c0c35a834502f906de06681450d6a00244568703068a05a40bec94902f752d42989436819b002436c817b11561acc066417b82f60194031801f021e05f402d417b82f60514032806723061d6c3cf832d06a205fe8c18765105a504c2a9964082f700240a3806500c605ec457417d8d561f920bdc8dd0fca1e9c3b181779a56245a0a2c981028a051c4908009117e1b540bb88630ec6460c00f897282ef1acc47d414592ce253c00488bf00ca018c1ab806500d21d6c81d832480130024034806502ee1e1c81d8145064a259a0bbc00902ee23640a391bb124105de0bb801f0012259c0bd881110822604004815d042e05dc8cb89790d6e195cb8e417b80120194034832482ef002447d8973028a259c36b86b31faa0194863895a828b00240a2953112210516004830d11f5033688e87e48013051c0ff800881971aa419d92d501f213ea042c10700b50026004808529a5022e36b816280130214381808b29da002406694132c5e48d41bc80610176032c5c240cd8012022c042806500ce05145c2817702f63a3406693bb0eb105ee03380651d46019403382e31d3e0df416a88c482ef01940338009010a022c0a28b8504023a9c37b8ead036e53b403085730a9205dcb40808701760af43398e9e82ef5b1435a806500ce1aa41818ea0828b1c0c91a40098e06021491a808b028a02140b4825129da1c0c35a806300ce504ca4e81af0cba4d546e083090606364435485a1177a4bd40bd8177001236a4097888b002a2284960811a81170214381806500d2019c04592351d49022e042808b028b) (ReplayFast.packedGroup 6 0x7420becb5102ca30820bcc17d036606dc0bc8bd8836f06cc60e817d00b6280416d93350aa652820d9d21f02cd05f6aa6863d02cf059c5be4179983a2df402d86d90d661dec5004171838a016a0b3ccb302ce05945ec4167996608643148167292632e20b3ccb31252031c60e41658db24b3a0a3d24511720d0c77240cd9ee2348c1b392a91cd21c341a191e105e2535423783151eed026e0ac81570032113204cc099133a282c51486d5028e046a04cc09b145200dca698a95002a046c0a289eb069602642208a0b14421b54359842319fe1ffc4098135019a153c0b28a1d0a42059c0dc918482cf046c01b8a290136534c00a8a95144233fc04c86b30daa11040a289eb069604d4066854f02ca2874290930a82cb150429f84f92b21033608d80371452026c4d88a2101321b5435989ff03d2152452a91570199026e0a289eb0132026c06d81e90e0e2b7a068ce5514ee490442982450cf5026e04d80910a9e02642209153195a06e420d84b7006e288451486d502361acc8fb409b944a27fc5058a290daa046c359885d0ff6121450940998136093404c8a0b14521b5408d86b301a24e9c4ce40d1823628a41268165144a036c0684165a6f64602068ca29049a00dc51089ff2dde034402481670ca2059442586290c6a1fa451289fb106a195c7134167828a4edc4f541658ca20496a008d7481a3169c32f86212799026e08d809b024a00dc510814513d6026404d820b14520d2450586d50cae0a7c03980d101b627fc8c487e723a103465058a290daa046c4ce911b2e3e473c9fb82eb026a4064068409b828a27ac08d8e5523c2034204cc9b10236084c08d82cb1452046c36a86b329a6446c992403782ca00dc0b3801f03d205c44d881b32236045404c81a1015602b404d80cf08ba006c7128e1704ce09c471041718012007c50e803713fe059c4ce8165145205144f5811b1146282c88d8179144a01d4068817120621fec17e963105d60f041af902123c2486490d8c8482f3282c0b3803713fe2674514811b043215a20b3c037028a27ac386854d03b2059c0bc8adf14aa26c4066c11b028a27ac1a58a290daa282cabb80cd026a05343d496cd002905e60b3803713fe0594514814513d6046c50e81e9141605e40be8049264248640f289b1078e12fc16a82131dd6452c780417d83b215341a5929d108e212c3fd8813265d05e650e8a0b006e07a40a289eb03b215341a589ff14520f040bc90910aa6554481441798782079481195792aee55643f0416782ce03f4512814513d607642a6803713fe28a450583cd02f201ccb4e8135003e2874b18903d2a1105e60b38037281a05e451289ff14160f3407e8165023605f452a9149043236da0bec9ff143a07a4238963082cf28a4512814513d607642a6834b006e27fcb19818900e604d4505801f143a07a41e691c12a1100de0048165028a27ac514811b1146059c0be89b103be28940db94d3006d077e0a289eb02ce0d2c386897e836f046c0a289eb02ca059c0be89b1145238bca698301002a2a543cc879305da061c3cf96271b4e0ca20bec1d90696152c3868e0b0cb23f140488d8b23ba0b7c84c845709c5059e2a58165028a27ac386811b223605f4068834324b628940db858d022a059a0dbca2902fa03440a289eb0686496c08d899d0daa38bc55c8a0a82fb446c9fb811a82cf08646884165828a27ac0be81df01fa059488d80912c650596105811b02ce20ec3ce816503be446c0b38831207627fc0ef80fd02fa05144f58a290a9a076442c92fb026a06da0efca2904161b5495c811a82cf059c5128a29041627fc74b8a0a82fb059c1134037806e00520b3c167206228a436a91610235059e105811b02ca059c35b814513d605f42e985d70b9e47840fc968a82fb05144f58f9b2235059e105811b278e05144f581670692195c0b8801524b6002408d86b7028a27ac3868f37143a28a445189ff00ea5c744ce4171828a27ac1a486b70e1a195c79b8a1d101e496c0f48a0b09d2544a0b3c80f0d6e082c514814513d626c40b380d10686496c4ff81711f3607640be80732d6e04d40a681b7943a491c509417d828a27ac3c5945f050105c64ff89b10f161d7c0a289eb133a06cc6f68171059a06e4152416793621e2c514820b05aa589a0b2d09d002905160a28167144905160a28a1d0dae046c359816502fa217481881b708a6051450e86d7023605940be80db133a06dc95c820b0d661b6c32b86b7068a0f7c8ff8a20836f036c88d417d82ca195c5148145143a1b5c08d86b3114e27fc0f496bd10f21b6c43d903110421efc429929d00920b6c85192e506a227ec90892870416088423a92b907c2446a0b2ca29023626c40b28733002905964d882d9028a287436b811b06f61acc0be86db239a4ae47e487bf0f221e741a8824d21820a0c17d8165133a05fe17582f882cf051450e86d707cd051eb8f86991ea90516505801f14420dec08d8517028e0514a9880d0828b046c50581452496284a0a2c145144a046c505911b01fe0424085816701b626c46318a2882cf007c36c8145144a288408d86b313fe28a453b882310a6059c4d88657069a07c4b77816d86a25c8c3e6837d0aa605aeadd867a82cf002436c811b0d6621743fd86db0f52395450582ed0a3e228cb669215041e0d5409f8a130ea6)) (q (ReplayFast.packedGroup 6 0xac6004872e853f0024389429b84262dba148d45100a60bc4a828dd106e220940b7428b8d5e0a420e0c56b0381034635984c101a10a2696782192a0509f638e926e84f30b548e5421187e230a20d7c1af0362504a0fed76f2a7609b20afc16703fa30da000c00101f6101cb94400182ce07f40008c3705b603ec5cb8407142e560c96892b300ba5c4400c8aa91bd206141a3838080b357c464c4013802644c2000c02303fa1c0c07d840723ae000410889e7113e283450c83f10c6a09e417190df00b20ea415b899322fe057c36581150eee39020afc9931d9e3acc0af81151c7d09e607d863505b609a2108c1fd01f6101c1088b9918720b6c31a827905c62cb41098d791b1e035a13ccb990e060ea415b8aab1a022fba134c5c31ecd084607d861f0002101c8eb81fd04222e2461482db04d22c8410981d703ea2f8a134cb890e060ea415b8a9b1a022f8a108c0fb03fa1c0c20383f12b064b448ec805f256635e4b1e805d2e5209a4055801b0032084463b8279060e2ec213cc70301f60b0c1c08297109e06145568a370e66297a108c0fb16aa0b6c1088f62800303ec20391d703fa1ad413c835106e20ddc87a800104fa0a2c5c48b9907e20a22145c0fb080e475c14d8cb518720a2c5f7429b880e0a241f88ca918522f8c145c1072066428a144cd792e523bec11f8f4e84fb07f413c837706e203ec20391d70e0628044f38a0d143249c427382db07e2551c7a789fd2172442489e96750a9611442cd41fd84fa03ec20381fc84fb439c11ac31f06ce09e20b3c5bf02ce03ec1e58627080e13646414211897e2dca09dcee702761edc6c941fda51e0c7c95483671a46190c2fe831a83c718bc20a83af0fad0506ad98484823332cca218aa881f703ec08c8141046a0f4c0f1834501b607f49f583712962486c0e941fd81f6036c10841e381f6078c06d82890421078e07d81e304fa025c25e81fd049230246368c4b05b618ccac041fd83a2082c0fe86330d8a21a443787950e3a427409c8bbb078a2f3a0fec6570d0e07f414542898cae18cc36388690f2a0a24145c68d0f5a0bec105921085135bcc5569443196d09f604b81e301f620740fb827d0502082c40e86330d8221a43ca909d1abe2fc2140c7050d6e06cc0e886a50b6a04c4a03877484fb2f1417686330d8a415c43480fd0f2a1e8417d820b03a203743934235846a0502129c0ab015a57ba11acd612d7e03ea112c6331dad084662a872727c9078e0f181459a7e395a0a0c119012e05040a281e317e507ce1788b7683c703343838050828b025c07d82ed29b21e5c65c81070131050604b8c75023203ec679814119de051461e862905b64d6c9e4865f10761efc3bf879d2606428c0cb81f2828b025c07d8c75042205066798c3d097a05040248117049a05146248bf2828b12f461e8141009233cc08b824d29b21b6c3ce865f0cae1adc72a8a770416214c0f180db028a32720f1caaf2ca632e20a2c34d2e3a0a649b18ce88283195ca6c89690c72484494394171972082c16d8ab91caa35c45578bf306a20f8208cc0fb012e04640a08c3d29b2051465c810723f5050608c81e301f605041238633042618141d8865d0f1609ec1268c5883c7046457d8aeb03c62cac3198247044a4fac129422596160f5440e8b290e3646b4382928483c7046404b84788283025c07d81e300a608d40a081d1048e4fac1128253965e38ac5964225842608920a0c141166108d6105823516622fcc61e82d90f1a33ca11ac20b044b18cc69f830a83c72bec07d809718ea09241098c52823303ec04b8119049231d40f18bc505da089453c971f18a908960168c071e7e07420f1c02d02b71adc0ad411982321adc0ad8d230cba089431981e30c0a2b6a0f1d2a906ce39a438382351d923fec86e839d0dda4aec35b863903c508d640e86c510d21e5484e820b03a206cc9ff8130844b1adc59881798282056ea698ac6823304645988cef075a09348f0814197e61ccc679411982322b2c7614119965618cc9db860481f7025c063cc731739025e0a080c700ee0a045aa407781f62e5c31482db06f62df435880770c762e6411a82b725862d0c5e98b73231e2934b8480970a22152c0aa4077972e0dec5be86b10e06553408d8077038a0a6c5a1805115960daa07dc37b16fa1ac41d2811900ee071407d40c782820a240bc80c702b61c0c4f882250bc6094c666855725e6084c5f682b71655094e38189f1074a18f412982b104fa04e2112c225074a0384665422599d65744671415b8e06056c98295752b9e184c50b8a1905b637920adc7030d6a14445008a15141a031c16d8a170c7a0a2c12982b1002a49c4925815b0eee27f44c98d8901b653ec112428b942a4fac50d89fd0daa056a144c141050205044f38289050230a2144c0e102f10a061b3928f063e18ec13c427d8e0627c49798cca82831c0c5b2814118aa27cc4f88c6d005a008c0a08b6518aa27cc38189f118da003497981f5178909e638186fd05e649b418d4141805a1c0c60490e706ce348c18f8140848f0b5416d8aea846b35bcad88b5483e7091c84e81f305660d741cf823484eb18d40ba423b898a545499c87bc845f041c493420f8d1e1a4c10c83d6840f070cab042019dc6361c13a8ee883d3145c71941df81e6086467d41b78c824b4c32241b3a5a6) (q (ReplayFast.packedGroup 6 0xdec08f415f95920ae208fc5530d7e45fc7c480e58a3618cc7c88e891d6a580c7a580e502720054157811f2191052e9548e69001e4052082cb9b06d2135cae280278ada5a92007c00f004e3efa007c34b02be4aa42b8856f004e1c1c007965d020a075405d9119041243ec07741058e0e2012007c7070296003c1b38e8a801f041454482c1001d052e1a5815f2d960d2c0af81051512003c2a4802f019e40ac0c7814b2bfd057e2a49274804f0d84b9084d10686007c35f870707321bec31991e105e219a405082ab04c61274013977e820b057c082834b0a92301c52a90b70855041600f86bf0a2e05f2046c08d149204145b8417d8b3e395a0afc01f0d7e18cc0e88c070caa04540af83dd0a3a05f498d8e4b140e1ae46b5417d82be17340e886bf020206da0afc1d10e0e19542ef86a30b660d641b386fd0df6057c86780190c0219b20afc1d10caa177c2d986a50e0e3e9a09dc6bd14b9035e1f5810e801b00340248b8f0d66038c434952919b900360af8c2f171e078c649817d19ae04ec0f9820b0442085431e800d05b64b94429885b0f2a1efc84e90a317ce0d4406b421582be30bc16d9027042a1b5466e4215827607cc1058b8f02be30bc72a8be7068a35c41a8866883e72e3c09d817d19ae195c6578215044a2a840f9815f185e2e3c35981e3192605f466b86130c7a003425f82db2be2353c1398d56844b078c6498caf171e05f466b8109044a18f400683c7151508965c7813b02fa335c32b85e1078207ba0f9ccaf171e04ec0be8cd70cae07cc10ac5e107820fbc50841f382760d340af8c2f171e1acc0f18c9302fa335c32b86b70c2618f4364800d25ea0b6c66786d72be1078e5c7817d19ae04ec06d8aa1195e078ca2187030091078e0be8cd70276036c5508caf0212510c02481e30a8e333c8b882b717cd078e0be8cd70276036c5508caf02121adc2c693f717cd05f66578b8f1422041c094413b971e05f466b8b2502be30bca57804905b204ec0be862919ad05f6592817d164a057c61782d314220b8c0f98cd3038a54543dd87bd0e3a20a40f1800d195e1ac4ab1897d2e4634bc25b8c9303c24b6c9dd81a922f235da0f9cb8f0426057c61782d3074a003431a81d703ea2f9a0bec17d0091078e31a8fb682bf08d40af417d85962e3a0afcb8f009232bc0af8cd705962c944ab80e3288621a4550879501b60744105909d03e62f9a0afc049171e038c43488330c6608649308cdc81af0d141788669244a495a04ac0a3184e085404a8c2301ae032c61040d796a2028cb5f8c268147025461180a32ba2057a051cc050c6a028c5db81e30db20baa051c17d042a0254611834506e224d40af80a101ae17f4051417d8bfe025461187030d9e05f210ac22518422b9c16a8629042a2d4477387790495089604a8c23044a0404613422595ce025461182d50c6e16cc35b902716a230949af8bb7057a03d204ac2290129028e32b954d1ef102560518c270d72028c61380950b4e3092051cb5121da089461085e30c4209d457382b7176e1b6417a805b1caa028c92084c10522082c1668e0b18290bd61d281e284eb2d44aae8213017a214c56087890f2a429cb07824d119e2eda04ac633012a46b490380e310d21e545a8823f213a2edc1a28c61184908962d18b51044a309c35c862c8453197c612422596a208a432e893506e20892114c5e3077208a415b8ae682fb05f45db41e396a22edc1768c0505ea078c13a8ae683c730145a8918f1be2305461084bf03c50bd600f8c1d176e1c0c6028b5114d20454560917f2c9e06e4968963d23b24d2c42742eb8e0643b426a805a84532d44112c21f176d078e7ab81e282bf016c60d870316a243b41488af5176e05f48a08ae7231e2b7c60a91631839035e00f815f0dae0bac1148c1b18421c0c35a86bf16a2086406b8c052ba2308c1bf82ed176e23dc11240d785d6153420380d70d9644aa06bc40716a2308410c86291af2035a175cc2116a22b0480d85a518490a462ba870300b629a45a890ed13c6045456081e1037e343c9fb927b124a2eda112cc270e0630544f18b5121da3014112811514d2371c148805b03c213040df8d0f124a4112148cb51074a57446108c0d184508966028c2715ea57440fa41b38f2e1a64806416f8dfa2bfc82c416986f20bd433241018196089415c86bf0642040208ec6b70b660bc4354837102d246640b741018d7e0a42065c5b305d60894b8386b705e2040408e83450cae06cc18691ff0195040611081008197036c1a286570d6e0bc43548371296a014406580f91f761b847ed882f090108961128c7305f20c3406d86550b66038c43487f90616082c2ef83c104262b6456b430b81c621a43ca830b18e50c361e98c7285f331cc07188690f2a0be40e8820b06170bec349868d24c50be6071886905f2599c18541918a960642185cbd70d765bcc5ef42f98caa16cc17c820b0bbe0f8c1e081b318ca31cc07188690ff218cc95685b30d6e13fc81284e51166585a17ccc7301c621a43ca909d05f60c0434696f3209d06ce63985b3079206ca179cd792c7a177a175c22327560742165c63304260c2c343869321190af61b882f125b2550441286e3068e3164a1b8d0704050ace0ab94670135044e35b811280eb195c1a486a50a120cdcb5d4009801201d2052c0090149) (ReplayFast.packedGroup 6 0x8642e2402b8196038c43487950d5a0224038802b06e20bc4b8080b90df6009463b81a71f4d02e600186bf0dc60c84a4b40898196038c434802b011202861a283d9060a0282047c345232102263ca86ad00e301c443d402b8202032c356802b005a18cc071886910e220a40448c73011e54a455b408f800602e41189443282a0252044c0e310d21ab4086802b005a022407188690ff220cc319802b005a032c9d992ad0c562a8a044c0030172025402d80e310e220a4437871d10d218cc06584c501ca29dc2bf83710386296a015c0cb028a032c00180e310d21e5472b8071005611f2038c6d90d261b54980904f05f900ae06580e310d22034356837105e25c04324833f04c200ac08c8089025a50dc370814b02a201c2044c0cb01c621a4406802b02320dc4178833f04c21924b8086590d5a4ff437d836f1a0e1b7437084cd23d6121c04790f100e100ae1b882f1067e098c1308649026a5c04203844100564ff42a985370a5203ea015c3450cb212bc0ad84cd1b9e0224a1085a902a63604015415b86ea054436e940682330dc4178833f04c21924b8080cb01c621a42038119025a50dc370814b02a20a7407d414b8cb213347eb8dce825b0dc4178833f04c21924b80865906de341c2668dcf0112121c40486e72efe074a08cc37105e20cfc13086492e0219640718869106618cc06593fd0df60dbc68386dd0dc2133454386a881df043c892813881cb4a8c02d84c508f5032e07188690ff2032ca988e570dae1a4436a94fd29d251e450d40cb81c621a431986ad10f64c8c2ca822f202d02e6001801f0e0a03bc2a680e5069a3fe40a5863301c63dc4434815b02de02e437286a10196094c096835106ee02ec2b586f9156612bc0dc927d023104b61a6854d1ee21c147fc86fb004a31dc7d382c52ee250b409640b981ca03bc3828fe1069a052c0b7854d01c621a47b886331ff2007c00185bd02fa02e4012856b06a22acc0dc8119823224dc04a417d81ca03bc1a6814b003e3dc406582530e0a000c35f80bb22320ddc16495e082df3dc4382801f25fa2e6c06595ee82b703bc072854d0e0a3fe401680ef01ca101c2a687051ff2007c065815b069a3df41f295ff01222c1a0adc0ef01ca0d340a5801f1ee2094c9a8840701de153438280e51ff21afc31f834d0296000c28c8e950aca16e42c581948297153493a40e581de1c1400f80e310d21fe440680e506e250dc1a394b50aa604d40a587050df61974071886f0e3a18ccaae414b829603ec58b8b212a5a4ecc585897f1655052e58a852682331ab443d85af19da0f3464d40ef8e0a000c077814502323b541a783710df61974071886f0e3a21a4319801f0d5a052c04a82872a6e2c5a0a5c11902b61c1400180ef028a3b541a794370aa604040718867100621a4319801f0d5a052c0b792ad050e03ec54d930d155505be07188690c66000c382801f0d5a21ec43986d716a9052e356814b17f621ea0adc705000603bc0a28ed5069e0dc4012801f050207fc098414ba55a28f451a930d145d04660718869003e1ab40a5887b0dae04645cb414b81de18cc07188690e0a007c356814b0cba1bec1b88a508297000c434886f0e3a1ab443d84eb0dae03ec1e586792a9602520a2cc730792246a077c0cb01cb007c0a240cb80061afc0fb40af8dae155421f8ff32389026e17887b080cb08d49548065251e17f46914065863e0d9c18d400f9dc608043948dc88007003c001806506921c1c1b38d23019602bc63b400f8006019400782ef0b064aa2007c003001e1c1c0808db080cb003c0a2815b000501160c592cb031d00be1a581d52056021c9659346804b1bf425a86fa8007000c1a5800f0e0e39a41b392a91a46009492e81d91ac603347b880af2cba00bc544402580060d2c01280450042005c2149274808b009400192a9008a073c69181d508de482c94d909701dd011601280031a464aa41b38e690696003c383924905ee02bcada81b11afa03bc9bb90b7008a05ba012c0e310e220a443487952552154c0018d2306ce39a41a5800f0e0e2a24a69854f004a49d403282f7015e00be2a7834b21ba00bc8ba808721861cd2032c1b90af5009644280d68007000c319800f21ad000e007834306c201940018369248a21940d882b2800701941b083430006003c4328a8901ca026c0ab8d7b004a099c02788f481cb0194432836106861c1c63340658e0e003c032811f00a101961a1800f0e0e2de484f40039a46560c001806506921c1c0578e690cd9011ea398046815f0afc531407199da21ea032d6990c664aa403880af01ca019474882271db20e24789411187661222072c09f005a5a640018e6900e21afc1ff963d0a3616e2057c071001e02bc76440718e0e2a242a593451f85000e35f870701ca052c0be80030dda038c437871d01ca052c691865d0c66008400b806b00e208b448d93fb1ff9000e383800f02961f4c8bf892d25520d9c3199699036e01ac0539227073a04448868002836f03940a586bf0e0e05f60d28a89020a14646c6414b81ca2e6c1b4834906ce3dc418a80bb0042005c2149233051e48fa08fcb9b06d20d8492296ff062a4bc2013d65d05c2009a072d699001e1afc383837b06ce4aa469185530296057c8bf811f080a0c7410280e4823f1c1c007969902be052c954836706d2))))) (q (q (q (ReplayFast.packedGroup 6 0x24d4a0985530afa20b43df8385048e04ae324833f03a60adc30182a8813b2934359809c81cb03ec42984c505b618d433f40e381f60dc40018c3d186a24d4262865d0c6a038c429867d02ee091a071c00316aa1acc095407580061ab4071886900ea0394095d529187501d635680e300ea21a2072c0fb01c621c441488690d5a1314a94857f03862ab204ed529155901d6a948ce6805b002c149400380ca000c016406b8206041c547402d973a00b45f982ed23ce2abcb8f8cb8805b002c016834905e20d7c81093e70e0e4aa46918fa71a0e026a016c00b166205e45ce402184320fca005c6b70dd21b94005803f044e45740fc92ae80170084015800b0dce1adc37486b50dca00b421c8433087a1dcc150848b00ea2cdc6848144805b00ac00586b70dd21ad43728d431de62cda010d5830056002c37386b70dd21ad43728d7925a20654150911b022a00b200bc05b132a043a005d7290016005c037802100d648f4913400b813a002c9a680e5072a3562072c6b50642356204ec6e70dd202743b99342813b002c08a86b5013a02d6015911a813b03549738d1a811700ac04c400b80561a8404580b5016e42fc0058395071a440c18b400b8116027406a800b0dce1ba415686b70d6a0a3404c91db020e1b9c3748d1b1092015c16091472686145c0d08f351a2e34642358144813b1ad404c86e70dd21b743728d3501ca34840d6812b2aee045488d89f481171ad406a86b7013a2cdc04580bb1cd20b9a04ec6b50132035437386b70dd21b74372814b01160b9c0a883951aba34f48ed828d26ee02720a8c14b02a2022e35a82bb05be0c84045415181aa02ec84b86e70d6e1b7435a8d451a865a7c28b83fb1b2a518a0a5c0d500171adc34e86b521ba4384172807500165a7a0a2c6b70d6a0c42072c6e70dd21b74372812f217627d204ed0b7020e0ed2045c6a121a501d635b86b518d500b659b8d108047022c0f2809d01ca008c0168c5b020e007c0fa8c7122e22f22016c08b00ea1c24367802c804701d418f808b03ca027438480e50046303c01681f5179231bc53f854d1ff245045804023805a01d4011808a813b01d404580e516d600b4011c01f0045022e016809d01ca05145b58c5b18e20794a9187ff011505161fa8074813b01d40168703013a1454093409d805a01d4381814515be039463c8b6b18b6027415b8a7f181e2f2408481c305b644120a2c02d00ea03940a590e7125205145b5414ba29e145403a802d0e0603941249305024e184c607959b160105165809141179104b6088829482331accaf440e5849203943108119169a1acc0a28ae3025a45520a2c0e502322d3403a802d0e06178c15b8bb3028a302c00f8df101f6299c1898c04828b039408c80750bc60adc5d981e5169a0bb40a28c03231e299c08187f4828b039408c8bb3169a0924068812d8cbe304208cc07505b61884124914f020356647f240e580ea178c11a409d8e0602741b3819a819b06f408d40cb8c52439203ac1cb16de092411980cd18a2032c541807518261acc12486b701ca0d3432b886110c61c744148101179a07c4b8e8c7d0bd205b2080c6b301962a0c12480751826218438e884101ca195c1a686b7019a31446448101242e4a7402485b302325c7463e411990fa0f141e086132d11040606595311505039603a82ff160a084c0658a8300ea304c35982490db639549008fc90f3a2f341a8824d02fe0bea066c0cb150601d460986b3126609240668bcd0db61efc3c8802d01b62c1417f920121820d440dc80e501fa08da072c3470a9e063c0c492fb00e605244858283049a082cb5a8b6c819b032c541802d01b60392065c0cb084216b2065c0cd01962c1432b9411078207bc62f40818e0a0dc4a1b8f710101032e124829b01950336124820b01972ae462f407596de01d45418c5f021209249fb83ed179a061c0658b0516de478412690a681972dbc03a8a830d66092436d879d01962f34b298c5e819701d41a4802d0e0e0bbc1b086b705e2408469192a902f6023c683977f054501d603a8bcd1592534a03ac0cb18fa0d2c5b7824901ca322406686b701b6195c62880d11caa197c105804900ea486438385b325ea408c7ed40e5a2822c12066c2ed0b5a1ebc85a40cb991203345e6854d16de00b41778733160902e62d3813a8113022400f8cb30dae00ac6628b8101722c6c065802d0a22553436886130146039495e823681cb0b5436b900901c9032e05c8b1b05aa089c99b8089003e32cc36b802b198a402431a80cb0a9a040405182e306d63ba436581548203032c0158cc5128e1c7a065c6350172089c99b8089003e00ac66280cb012a1b4408a92bd1c2a1b2c70c40cb8c6a2c6c16a8227266e40241bd80cb05c60dac3658ee88173022400f802b198a1c0c35a8b81128e402404e8a0501460b6c080802d0c6a04642a5918f0cb2252405c411999661b5caf88c8a820300ac6628947013a028c16d8089140a007c65986d717024024288954d2ba2184c15b8bdd18de2a4c072c54d02a9032e65986d72be205542a58c8a8113281402d802b198a402404480a305b6032ca8a4089805633144a39009251e027469180890c26096458d40cb8f6e54a466140b997ba31bc549408992521652038c62901e601c410c95030e5501c607986af0f321e7441b86db0d1e) (ReplayFast.packedGroup 6 0x27e01d8511013d035609e94c5204e0c0c07240d3828a2c32044c9af1646022456792f3286e2b7205bd147007501fe2fe8188809f0b2463b403b80764cfc982403f9dfe09dc6ec403b80760e8c982403ba60a00fc3688013003e1c2401d81a901a643f4ac190bd08760774203863d2b9e013c0fa815d05c6123c496807f1b8a2afc05b8b11161e087c56240b78da227a417182db086101fe01f857500fd00ee982843b007502ce00f81af2d620e04174815680771c246c696850dde15342cb80b3016e004c01d811501025cb46d240b78032004c05b8a3b074a017205bc01300764c1401f8575054e008c31e80b68167004c74796850a9a1c246c6803b1ee200fc2ba96b1161a02cc6d281c914760a9c03f40b3ad0a2c349828f712d62153400987091b1a00ec01f85750166101c31e8da5016f28ec03fcf031b723c24787849100fd02ce00f96850b2e13ec3848d8d1ee25ac42a9854d0dde004c01d8e8f007e008c9598da5016628ec15340b3803e2a34009803b007e1b440008709024e177c17186a50b6e04b41358dc5147e28c471d8a3c807f004c8bb9061007e43ec0a987dd2d0900fe7fb93048027004c00f803f031608ac1d28d78802704a406a81290806004c36882e6802704a400986eb0dde16048b7949d016602dcbbe40b38dd61bbc8b784032d4a42fc05d401383061c2405980b70ad60094009812b0b360e1c1a68c4c830714447d184030176009c85f412bac5e527490e8709017a144409580bb074e17e45e0412ba93a487438480b7226a3652094c01f0e12340c3b98297025204ac0c1824f243a5274b1781c1095206842cd9245068a0cd4626965703190706681877302520a5c09581830aca487412781b7254e2f042c284de8307007c2b681c082571dcc09487091dba02ac3b98129052e007c3848183025606820c1c01f0a22017400e87730252560c95980a91a8200640ab84fb01561bb4a5a818283973d842068f58836f02ec8fa959483630d145bc41298dd64bb2006cb53001a30b41078b53001a4b3c616400d98621b545a986b3036e305c04a8129185613040e586130c4200342d981cc825302540db8c1716a606c461886d5091e007c09483a5000229ac01184451be218d41e38ae905c639d41098f5b1ed6175477741cdab26095a0e5c1b10daa490432e865f123a00320dbcb53039629ac61886d5036d072e61880db29a62ba43998bb8836f0254094c109025106c60158c32825304a46168a8b27ee0f045dc8ab9046e1e5c1058ae90d1a486493182b7186506b600f800082231b540d9400b8016044204dc00b013502060058080834f002c22a41a1801607f20cdc00b1ee9065600582028317002c0fd4189801643d20c1c00b1c7105fe005971c82fb002c7374179801647fa0bbc00b167900f6005803c82eb002c2c6416f801647c20b6c00b2efd059e005924282b7002cb0b4155801609920a9c00b298105460058fe08297002c0c14145801657ea096c00b21d104ae005894881f7002c80840e780164ada072c00b076d038e00583b2817b002c37840a380161aa203bc99b14b6041c5214059821e295c5a596651725014600582f129a60244a98812c806f1a4c36a80f31676311456182fc805f151c0004003a5ca008a000c003006e0004385802f12520c7c1b28051006e0004001805912be1c7a02cc03700020c7c001807706961c2c017897f12522fac02c86b3006e000494786130e1601dc26a802280b3000c01b800111d61c7a028ce5f10be2bf46f88362805f000c01b8001251e184c4948167172e41fc5f686b305da00bc0dc81d919c656940ba8c991656153c1cb402f800600dc000831f0e160d94494834b07360e8416680510a9e0e5c017915080a3000401b816700ee2e5c49486b320fe4a3c30980590045000602880bd187201dc5aa8023006e188c4f38001186a028c262822f0fae084420940bd80a202f461b80770b66000c17995830dd6025a062c34d018902f603b805116aa008c01b89e704320fcc0514077880e03ea028c051017a2e640b38b97006e01dc00083f4817b014405e82db0c42197c33c8855105603ec5588b88817b014407940938126008a028c16700a1025e376819480a3000402880bd006e0dec04b80e31652091c11d89aa81c700dc04b840700060fd406d8fc70d66038c672805b192e1f6466540e3806e025c203800307ea1c0c06d84db1f8e14546b281db0c261352028c0bd006e000c595918f0e06025c64c8051199a41fc98f8088818f0bc404e40bd81f6000c00080bd01f618d410982d9000628547db88530f121e5413d960f049a233c00a40bd8c6a084c16c826f01ce075ca6981388003000401b409d84260b4c3598a60806f00ac01b406b8e460ac201bccd1173900a625f80228007000c0158029000200da001c09d018e01ac3bb809d000600ac61e8cb9037a01d2035c09d149a2abc03593e5151d0276000802880eb08bc0e6402980ea00a4001809d16aa29b45dd802b187a0a44084924b1851027603a809d00ea03ec16d823b1325027607d84c505b62e4203ac003186a00a409c8aa7021e31bc50a4029801603ec1b8807505e20274674810f154e24d4a09865d0c6a00a40958b288053084c01480bc813b01d407180e5013a070c0a284bd2a5233ca0a2c00b01f613141b882f10006)) (q (ReplayFast.packedGroup 6 0x3f248aa91590416184c98d8048845f13040d0422d8d6621ec3db856103cd08ae0c6818b107e09fc32442298c4e008a09dc13b0335067e20f819e844b186c71b8ad4843f139c0e541798cb205e210bcfe5031900ae01596d4813300ac04c40618056018202cc02b00b1019e0158066842b00ac1f4404d8056013201cc02b007101260158048842300ac59b420f80560b5a104c02b2c1108160159064840700ac81b420180564c420ffc02b254907f60158bf683f700ac2f441f98056328a0fbc02b246d07d60158bfc83e700ac10b41ef80561dba0f3c02b2e710796015948483c700acaf341df805624f20eec02b11f9076e01588f883af00ac45e41d5805623020e9c02b11ad07460158cb0839f00ac5f441cd805633520e5c02b172507260158bbe838300ac62041b18056323a0d4c02b162506860158b7a833700ac64a418d805630620c5c02b193d0626015893a830700ac55a417b805629020b6c02b16b905860158b4a82af00ac5c3414780562c7a0a2c02b1669050e0158af2827b00ac5ea412d80562b82095c02b17c104a60158912824700ac53240cf80562c9a060c02b15a502a60158a56810300ac552407180562a6201dc02b129900de08393f6804300ac0108037188a020460085ef005601c401b8c4505de0204600834300761c1c178817b028d020601580a8807700ac00f8037188a1c1c01080c10076020460040c1805600dc622802100762c0c60040818362047c84f4071805601c40304037805603cc067837105e200dc970813500422af40408cf70386332486a87630f7a158201bc02b00422af40408cf703860dec07986b31676081c8458036810300ac00f800101e6033c67084ef00422af41b8887f0cba48742a994d905e21acc0688b3b01020b6406086ed17ea018409a8341267a093479c40d186e221fc7b88705003e0bc497081b103a63eec0b68c76819f00ac60080a981e60084664908b2496338201dc02b003e000438280f300422af41898cc8804300ac01d8c4501e604f460082ed246e4a3401081de807700ac0548cf7019e329c079813d180248dc359803a819f00ac383813d180203cc603815100c22cec10e8e54815300ac094812b188a301c091801f027a02a44878b4702860e02054c02b003e04ac622834b01a21c1409e80a915fa033c01a412b804204a2068c02b025207640684129805604f460080f302462cec030821d213a40c401580f3027a48dc8b041238056007c000870501e604f460082ed246e260c09183a900c24d44670804909de4b5a068cc4500430344000813d0041034601580f32a6230040948351025600ac6009237003e33dc07986b301b6329c43184c1105204b4380865d01a104b6015801f2a4e33da010c02b028a036c653834d180248dc0108cf701e61acc43184c127ee21ec40980fd10a600fc09688630fd20d3409a818d10b201cc0dc91890a4259b20a2c02b180203cc095d1411675008601580f30d66007c38283a900022cec16c920127ee21ec01086db06a203f43db903b0f22430409581b9026a0c9ca5e8184827b00aca9894d900020d1ca5a813506e203cc010903b025633dc096d0c719c104ae015921d2e1a3382094c32301e600ac60092370d66480444380210db62cec0dc879f0f3a0d340f886eb16b5049e32a83db039101ae035807c824702a412940fb8a9e05240a684e281ab110405bc53b000102ce168966a808b2e6c0918f71003e15349a8892f2b8a011204fc3c70045026691b8ad32c12295c5bd82d523a9025e0cd8b0c81131dcc84c8b0d2c65021e0de810302c101fe1bd805280c3336c04c8bab01c23312022c0870fbe011201fc6eb0dc21b7c0f8403b81a219746ce93f880431acc43c401d826a0934463401982125cd2009c6590a9603ea007c0210ad615b401d85111f46003c201975c801f00ec28892d100260074365901d0746006402f805d001e00ce055801b04cd006601d801d0d9600ec28892d1024e00842c480b70046004c02e92b31bfa006403089a8803b00ec28892d1024e00cc01085890ad602dc0118013003e409c6bc807f007e01749598019003a02cc22c8185109e26a471b8a3080ff00ec288934a807f01fc01f840f0812378c785827704d100fe0e5803f081a377413b8f0480ff01fc044840b1eba3c0413b8dda81133dbc78882771bd501fe6f08f6304ee3c1a030c0b3030900ce01d80210b021624384803301561f240308033007602dc28880210b0215ac00f80ab059e381c23040618076144401085810b12025c030803b016e144496881e680c300ec0108033015616042c487090f9100ce01d80b70a22448401085810b1215ac2b6801f017600cc043807f00c2114203fc08709063f7c4794033807600842c0856b016e144400f906900ba45ac1674021a93a487405b803b0a22008c009870901aa027c816807f0d96049c96892b32e5235e402e95830032166c95580b3109e1bac7bc80330112261451580211465049e834803a80ff027c7b8962f293a007c81385f7058e01fc43b81290b9a049a094c09f0d4a3dc401d85110632434443b8f7d024d027e01d906900761444069921d003e027c09383030146017400c84fa824f00ec28880b700464874a4e80d525a2004c3849437204e37f480e934d024e003c4d493532555049e4658fe902a9) (q (ReplayFast.packedGroup 6 0x4dc8ba80a8817703041918031035a1abc36c8879104203cc2a98bf51cf604d422080ef0cba02ec896902f015102ee2b5856d0e0a077488c80ba81e70c8c01886af01e603be63d8020808b0304191803101de01243828ed503ba082491a8113008a0d3a089c5b30caa06b42a5832303ba04146038265089e02a40898159026e37da077c32327460084104811680d7055c9d188631052118c02c80ef28ee018403580c124022bdcaaa406b88c603bc9d1885d0ff6195c0358259273103ee133815681c701a40b640d7aa4e060a053c123021204aa01fc54d036a1b5c9d186db0f7e218438e86e101ae00fc04a805b0dbe428a01fc1b50dae00fc9d188792076029c814802081af15340da86d7274621e481d80a7007e035c07140ef845e043a071c4c100b5035e89f8465295500fe2a681b50dae4e8c36d879d10c21c7437580470a9e1bbc37081a1027a06340c58e550416035c0f8803f06a207ec37d865d261e0464030862101b3484402440d78a9e0684023813d041e3952058c09f2955029e37085530dfa0d449d1854d036a1b5c37580470dde029c0588555038204e40f8810e816306d436b86eb008e1bbc0e581cf03e20032053c6d70db61e7443c879f014e15540e080ef01ae05141388fe4814f072c00680cf05b235c2048c1a903421ccc09e4043808615340ec969d23922342028d061024d012e43188130461011ea69800b868e002c467824d296a053409a8021014e19749fe855301b1002e467826304c209341a394b502920bc4ae6928306e2012c32c80910a9e0144646800b0162011a06cc43f247606c2058d6fd0096018401080b123c61c02058c151016235f407d825a8163036437a40a780960184880802080970d1c32b801f01b609fc0bf80a701620bc4a1b88cf27fa5734126816f009248646e7921101c6012c9b4416f8cba1acc8ac802081630d1c058919f292102c6110834704fe05fc05380b10b660bc4a5a93fd029205bcb44849d1ba902c6110823d1ba9029e32b80a701623e3c92282e682ff0d1c32b819d0782154c0bf801f0d66008406d827b295606c213dc6d5088a47e443e805a833b057c00f802104f60a0432b80ad033a012490c928721fd09ee1a3865702fe036c00f86b300421b5413d818d0cbe01242d992872d1207ec309939885030d1c32b817f06de451213fc14d0c91067632f86d51202067213dc0db003e1b5413f80490c4209ea13fc0db03be195c2d9827f0c260924a0b85d906e20f8213fc0db003e1b5413dc11902be063213bc6d5004109d631480608323084417781ad0322012495485530b06079408f8e3b0041047e13981ad01121c3441f81b1023e0c4c09e421180c208440248265181a09ca108c26500c20124108822704ea3f3c06082d52176429213ac6412d3e084423b427381124e8c01a426ba59e0182133c09f2445047e08f82a506c242ca03bc07700290996044800f016909663108048848f12b4123425782ae084c0a3422984524ad2066c54b215501a603482590152033412b42598dae06b212bc0352ac20302079c1ad0dae1c1432e89230dfd01a60908035018202a4103810e806b02a412981a101e600d400f816100d25c5201ac01f02c202a401a816d245a1edc0d68561021d00d6129801f02c200d4916882303424aa402cc1ad1cba043a01ac2530342007c0b080a9026e01640ab80f306921c1c0ee84452a122044420929d0092009e5cd81a5004e00d202cc01f02c21b6443c903b00b1094e00f81610db202a443c903b04a605dc0178157026e5c649024253803e058412980a9245a1edc087856102d9094e00f81610db202a40ee854b0e0a06b4009816d039613bc8968553243a3dc44ba83512b8a1412011c4090045093e262802284970fc401142498c6a008a123c51f08b9056628f81588477147c82f40018a7e000211ac543000108ce2b78000840314d4000414d829a00020dac549000105f60da817c836f18ec217406f80de06da0f1c00f083d069e381830e824b047c58140ed801e2bd2047c0ad0629007e1a28121003e05e4087808f034e05b40ab80ed0152070cb7440ed803e023c0ab8121237203f48e281ca811f00040ab93a3068a007c0bc810f0396155405780a901da208c2bc957f096e06e420d91dd088203f49ef401f824a072c00f810f011e01840d08157040259da092c1a1003e043c047931d02420084222800102be05b419595310151007e0d08021003e0004222808f00c20b74010808f0342007c000931d23de072c2a990f6811f068401081250cba023c087801f046a47bc000903b0396154cb57408f811e0124092865d0342195c0f187f900d5078e260801102da078c2d9865703ba1edc4298233078a4b943098023282e5a24305860907c20c1c1fd841708323e1211ac121274621e2092c657068a0494087817f01a104960af81a10982023c024865703c619ec42987f9024908ce0b68561015104960d0806b8396055ca96806a811f068401086210cbe178c1a2837105e252c4047824d0e0a53ac092810e84633ed40e5406ba04a389c011406989de072a018c0690cba348c03480210cc61984137820902c21b64087846303b605b416c93a30db63f2448a87bf0062480410390c106aa071c035406984de082401081610db24e8c0ab82d5079e01a403081a10caa) (ReplayFast.packedGroup 6 0xee00586d90056000c00084c1274621e43cf9663007356941a8800b0db2000c2ba93a310c620a4430871d03860df406b816a8003000c00586d92746218c4148e5d007e000c260800b00560bb436c93a310f21e7c430871d0fce1e5c07e8001026a598c1a887010cba19ec1be95a480031b640008441231201cc8ab81848057002c36c80030aea06840b681570056087c035402b8056002c36c80032746012a015c1a1088200ac22280208057002c36c80030aea4e8c071803f02da0684431882900b201ac27280b6803f002c36c80032746218c414801f0342038c0ab80fb007e02c404f84e500b2035443e401f8042007c03081f90451007e00593a3000615d40fd8021003e00a436c82ed0f2e03f404a93a310c21c743f395a5065606e4038803f0056051c1a6865710b2063c0f8813500e60df467f8d83231100ae36c93a310ba40c484e826f04ad00a636c88790f3e21743fd88610fce02c404f95a50f9a50cc86c887d08e640949118199017e154c08584410886158c2728819046a1c8c09a96cd00f5007e36c93a3031a09249cc4009a642008405c8048800700840158003003e00a40c8800903be069408f40098322022413281ad00161c1c00483670626023c0ea9350801301c401d8008805300ac001800b003e0bb402d808b249a0732001c02b000600840148061263a002c01c81ad088a1b6443c92c52076197408b40398016032c0d040298e0a002c1d48029034203cc9fb40298e0a0ea40d6800b004200e402493a3006a16cc32b86d910c23cfc3f385df24220f040149584807306b4222800b0db2197c94e8841270221840548683201d000e005802b021e395410580030c2600e40308657263607fa01cc10f02ca002a001c10f0016395436c81c100560084967820b27021c740c586d900c2195c16d800302324844093402b80160c8c01580390016014c021804d27ed010e02981ad0e0a008400582550d661b649c08a7719fe368c36d818710821edc1a8879d00863f343288189031a11241a9890b2182086c436405382da06b401081a1088a002c191820901821c1436c93a327064a14900402b8042002c015810f0e660512021c65d0df500ae0058021035a00ac12a80430342022405481372475010e005825504ca06b419190a116821e641a8884110fe19747e68090805709940d6800b018206a40e980cd214211143cc87930012210481d817b0c9a0d2c2a681d90d2a14942958553026a010a013c07f02d9007e139810e803b0d2c0da80bc8017002c00e801f0352068401386d70d2606b4a64804703161e5441f87b70ac20ae40c64027803e06a401382b9031a0d1c06381a0804f007c0d086b30352083c013883f0572014c0c6821700563f241038351009209340c582f1243a54146839486803f0ae4023802705c60dc400f8079018205b40e581db0152019c10680a7021e038c0e18d2c814f09dc0d6887f243a13bc32e8553014e1a04b9b8020814f48048ea955517ea3f6426184b90f0101e600f8213004e050c13b817b0d661b6c3df8108803f009c17180791a7634e405392b9040a0b8c69d8d39014e218438e818706e20bc40298fc9050609340398339003e000c37680d8814f030484d80a880f30dc402982e3004e0474a238049014e030405480671a1601e2053c621003e050c0bd80a7035a21fc36b865d0231029e0a281ef1e19007e31086b300f200ac36b8693035a0bec00f8182804f057c0fa401d801604f40b0812d05aa084c00e80490c42009c015c6210d6603bc8aa40278dae1a4c0d682fb0272007e13e8798803b05840fb826b02c204b435981f70db61e74a64869705aa21841098187050621044318813004216cc00e84670982193409c865d022e06b200ec1f702c204b410982d5003a0f040b0812d04260b543598dd310c21b6c10a8279003e048c0c387bf01fa184c0e4803f050643042ec807303721bb40c7401f85aa058435988610e3a4edc33d401d83ee00840b086b310c621847e487e90e3a360c236400b80421b54005813d02c21acc00e81c9003e04e443188610ffe1c7496782db078a018400186210cae012409592871c9e073a00fc1610d661b540d6844510f22184410871d253a01243828161259e0b6c03080030cae48441d4820b02462ae4095401d801604a43838349003a009c0c8401d8042002c09e801d027213041a48707039e007c095806103fa391200fc1cf02720e3c8d381b4803b058436a812b014e06ca005cac90016007c35980210daa00740d6886310c220a438e80d1005603cc11681e70982035c9fe865d05b619ea068c34529620934324813506e2002c00f86b30daa06b436d879d10c620a43ff822b0f2e044c634869726fa19748d9846908ca1c048e780d6803b007c359800b00421b54068801d088a03cc115401d868a192400e94b0824f197c02440d18016034208bc7050df20794a884025804a4512089c071012a131c02d41098a7a022a082d321009103ce0d88109107d00c610e803081df197c010407980f20b8c0fa8d0d213503369db81ad08c6197438286b30646008422291ef10fe48d4123835105c607d4b648f3b04aa050a03fc5bf00fd02ee0ab85bf01820c8c0ee80310a9606b438281e5017605b41328211173604141b481a5089e03340e5855324a21fdc81d970b026a)))) (q (q (ReplayFast.packedGroup 6 0x2206bc01f0509000600f819f000101be037800081ab100c00040d1803e2d62067c3a5000103360b480008197040400040c7835e0002060c269000102fe0db8000817b007c0f180008177069c00040b9803e10b205bd5cf000101b600f806c816b007c21a40b3803e0ff2058c0f5000102be00f93408153007c57740a7803e437a052c01f1ce9027e00f927e8133007c5994095803e4ac2048c01f141d023e00f8ac08117007c0a7408981da0002043cd8f0001021600f93668103007c4f4407f803e279203ec883000101eeac7800080f355d40004075a6520002039d413000101c6982800080d724d400040698e060002033c01f14e1019600f8bb480c7007c04a4061803e2d3a02dc01f1489016600f81e080a7007c4c540518c6e0002026c01f05c5012e31e800080931b2c0004047803e2b92022c01f14b1010e00f82db13d100fe00f93488077000418494128073003c4c7402f805e3a12006c01f001900d61218ee0806300c4799824521760ad2018c241047e42ec7b7402f825e391a016c00f149500ae000802b204e10f4441402b9f0a00a60118514804f409c000400f803e003c04a81150046016c0f08009004e040c687856129121eda013c01f0d6602542b087b72a522822007c01f0002025416d811b0a7a009c3de8b711052003c00f80952ae6016a013c01f012a009c5c081210515009e01382490c421d12013c001003e025416d853d0f6e06f401383a50c7a0784699810c804f007c0008249012a0b6c381800f00b6070c2b0824f0f761ef438e88290cfa57042be4023801e0002010c5071e29007e0328000803b02140874013a7ee04e2008c10700e9002604a817107f1000e7668ed300463b3a000c01d0006055c06093a30026000401381610022011c32e81cb0152007c08780af005e002432a802100c2476c5a44027808a02ec030401d8006004c00081772746153c1294013803a004c00193a300d1007600981e7012a003401086d52389004e000804702ba004c0b081c9003a036c03092cf008e07da00ec12b274604b40fb82d902c2118c43d92010f6e4304109819710c2061c95c8fc90506042c15780bf00fa0d743d587208027000c0b680130db24e8c43187ff10f61edc0ab801d041627b407e90550395007606d801d078246d425b93a304ea4e6200ec06123b6401a009c027008a0182001c2770116373400140098e0e039a001c1d101161acc00080030012004c02d801d008e036c603812b028e025436c9562803b000c00980010012195428b80b5022a080c0f48e0d03c2018c1c98707255202f40d58025005d004e045810702220082004c08b00c2038400185170116016c00480b5022a080c03893f71a3a38340d1812b29c60782004c001008e04ac36c93f71caa289c07e820b00621e7c06e8146800706b436b80010a961c1404580030012134c2cd856b00260544a69801d02620144078401d8d660184070885d028e49cc0954013800206b436b86b3016a00740098215003f00042a5870501ce049432a8210803b02d40018009035a1b5c045801d003e01c404a8147010e1d8c0b1401f835a1b5c8e2401d8e0a00042a584d30b36154c0d681e502ea05e40f9905d025607240de801c801300042a587050a323f0a001d5830116000c000870501c20022001c1b9011602d4001801da5d2002e400874f0265000e0dc8002801306e426981d902a202540a390c10f6e1e540048061008e087484e812a801319540a58d76800706b436b87050d66000400193f7025600b411b8146800706b436b87050002099405a809502a21b6ca2a81468003000400593a3003a0c8c01a80988003007401480710006002c36c8009003e4e8c43c879f10ba40c400087070f9a56942a986fd06a20e42014c00300161b642ba8009003a007c26082ed274621ec411885d0ff6000438384e7090a3d5403080d70df21bf432e8351004200e490a817a803f06c407991c4803b4e8c00586d910f6208c00e801f03410076045800b003a00dc12b8e54803b000c00493a300021c1c005808b005206840ab802b22c60072015c65700c2476c7228020805300dc72a81b10432458c03081b51ff10026000802b2746000c383800b0db207440e5819b09822174818802100524e0442087e705da1b6484e971f04160204004801d0cae0a2403040398006130432b800100161b649d18a7710a60d243838323248219ec30982cd282e0b0c79f82988057002c0e59141019d007e00180012e3245ea000c00b0db24e8c42e87fb0002007c0d890250335007e010800b0db24e8c191885d206200ac000909d041606c400f88790782024496780612642142402485a1027500060008003274600e48b181d08073002c36c93a300062174818802b213a082c00084c1003e218442087e700420026ac2844507820f3494e810500c10006005802b003e1b649d1887910ba1fec8188001012a4274105800d090a409403083c10011000600586d900064e8c36d87bf000200e42b0807080730004005802b05da1b649d180030db61efc43c879f10ba40c443087e7007600e4892824d007e070c0e381bb03ae1e5c84e80b31ae2480408580ff1752082c0f682cd040a1d4c3ab8755052e0a7c3c280a500e609742239188807f002c36c93a3110e00e600080030982002c36c93a30071) (ReplayFast.packedGroup 5 0x19d478580211cc9005e7758e131b663bb47318ef520fa11ac283857720b63242002c027009200a40118009009a001c8a380bd006617840448427004a10743b9815d0aa6001435185a10d4a033400b8031005603a483e8b0d063a02b406f80eb02aa1bdc8a2803d04be351c9048098807b00f40c9813f0ea61f3c33a8eeb1dda07ac77c403d9d32090c74d4031804e01244798185026a4684128831d06a205546dd8031044900ce3b986eb0dda4d0a018c41d1b7600cc03a4005804e154c0248029228e002402680bd0046001c0448427004a10743b997030c1a05f42ee801701a623cc0c280c704a200140188dbb077e08ec1d5815b046601540378225006704bc73182431cc1009601380bd0ee65c0c01983070d4601cc0028185224e503401e40178046020c040858f1109001e02c8115001602cc4d48e0f1c0a001c1228e00801301a400480a106e250dc1b7834525c601ac012820101350026011805d002e082c01f800900fe01b4061806d1caa01da01fc027002e01740118059228e012401f9689044616cc02b807d015602b43368670807f005c02e901f004e082c08a802300b2451c0248007257a10943148040800f383c70280070486380a00bc02700ba04540118059228e01249778773015e010c00b807d007e381470082451c1d00fe011806d007e4ea4045407d81aa021200bc023002e01dc95e86d92b424b3c411808d00da5c8a03ac11b1086005202ec34d0ee602f49a186eb015e425c95780ab20e900960118069004900ce0138307032a01aa016c24b1e61002e08a826f005a002c03a807d009a0b6468980330122023c007403384de033c968805d00be35e4019861a8123089c51d8e12811f06f4a3f956480fb002c016811505b209bc02680591a26381411b806c80eb046c137802d00160b4c08a804d1a2608da005c02d00c6002c08d821301860032005c063005a002c10983010f361ffc974800c8017008c036800d00164152016c08f005a024485886d500fa046c1098c63002a0bc4011928d10c221ec04e8699106e1edc37690c1001201d495e803f2d8d01d6a9e807480fb42c436a802d004601f2048ca0705a600b431080cb0daa42c203ed5630039009e03e8027087a0242049c0a72ee1009601280728123008c0514047808e024c562407f801a024403f8a9c819316fc0688df88147145403e408f811e035c11c8062808719642454035838a018a018c0f901ee028a00dc01b00b900b635886b3005900ae01590bb019200d485e80d901b600c4068804300923b1206dc02b1e22012478740358c260ad4018803481b302540418ef0803f03440414009803e)) (q (ReplayFast.packedGroup 4 0x4038843b000201c499f80050ee6008c08780170002061447991a11da60024000807d002e0b6c2084005804e005c000802300b2002c184800700fa1044002806d001a0b6c02d400d8e9a003a002c0010046016400b8007003e00140818013037e3832002c02700160c24000802300b2005c003807d00e20c0c00f80050176104400c82ed05b6019c00692cd016a012c6bc802c80330b6c02240078072009c03e800100e21dcc00583030176046c00f801505da1b6435983510046016400b80050c2600644c8899900a6001c27386bd05b61efc34d80c10bd63c7200cc019026a3692005c06900d6002c1628c7680170004038800b009601a463b80ab00bd002e0348c77015601ac049800b0ee6425c14b400b8016008c02c8017000a013411389a901663814701823f1c01007e002800100e20bc41b880b100f601ac18e86a302ce4db41fb401780024acc03c8069016e025a004c4c100c1001e8518052800b009c183800100e201ac2fe8069009d000683480270092008c004804d000e001411380170dd61bb432a8000802f089c2ec86a302a500160138023009200a4004804d000e02248a380bd084e009420e80330bc2001401d801f002e036c77082431de1005e01180bd009a10742f0801f0ee600847758db31cc65bc400b4021814a) (q (ReplayFast.packedGroup 3 0x4bf400f80070ee601f46bc801b209900260138001000a01c405f85fb01ca0c0c0354007800200140388051009a02541138083010d001600f8017000201c43098023000a001c08d80150d661b64176933f0ee610ec05e800b11e602540b989a72b0226b2003c0bd000a001c004807d00161acc00080710c260044031809f1a5e032a004c007000a005c0008071267e1dcc21d818511e64684004400b800200cc03e8773069a367c062807903010026000801700e210ec00f8023001204e40e28065098200ba004d3f7006e00d400e4007800a001c011810f038a005c0008071267e1dcc21d818511e64684004802e800f) (ReplayFast.packedGroup 2 0x1c0028009000201a405b807100a24bf400f801700464cfc3b9843b017a01f46bc801b04da0a5c6e2800b11e606148d084110152000c064809f017202940a08046801701f40008069000a02dc01180bd1af21dcc97e801f003609b46e28297002e26a40598e0c800f00140008069016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33428 : (runProg 6 (evenMask 217) (s33428,get4 s33428 0) p33428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R (R Z4860 u76 76) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5582 u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2651,Z7068,Z2651,Z2651⟩⟩,⟨⟨Z271,Z3877,Z271,Z271⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4998 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1971,(R Z5694 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2935 57),Z7276,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z451,Z4379,Z451,Z451⟩,⟨(R (R Z1314 u28 28) u30 30),Z5253,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6029,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7541,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z692,(R Z4715 u117 117),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5376 u90 90) u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z6894,Z2481,Z2481⟩,⟨Z3519,(R (R Z7755 u28 28) u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z4887 u76 76),Z897,Z897⟩,⟨Z1850,(R Z5611 u106 106),Z1850,Z1850⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7112,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4035 u76 76) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1128,(R Z5024 u107 107),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5738,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z7333 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z500,Z4463,Z500,Z500⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5277 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z6226,Z2310,Z2310⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R Z4770 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1658,(R Z5398 u90 90),Z1658,Z1658⟩,⟨Z2507,Z6926,Z2507,Z2507⟩,⟨Z3591,Z7821,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u20 Z974 20),Z4935,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R (R Z2714 u84 84) u120 120),Z7156,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4116,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5195 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),(R Z5772 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7421,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z625,(R Z4559 u106 106),Z625,Z625⟩,⟨(R Z1499 u125 125),(R (R Z5331 u90 90) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),Z6382,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3424,Z7641,Z3424,Z3424⟩⟩,⟨⟨Z773,(R (R Z4792 u76 76) u90 90),Z773,Z773⟩,⟨Z1712,(R Z5522 u106 106),Z1712,Z1712⟩,⟨Z2576,(R Z6972 u28 28),Z2576,Z2576⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z3840,Z194,Z194⟩,⟨Z1051,Z4973,Z1051,Z1051⟩,⟨(R Z1923 u117 117),(R Z5672 u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2828 56),Z7202,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4267 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5233,Z1222,Z1222⟩,⟨(R Z2081 u120 120),(R (R Z5812 u107 107) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3202 126),Z7496,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z654,Z4627,Z654,Z654⟩,⟨(R u127 Z1583 127),(R (R Z5353 u90 90) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2426 u63 63),(R Z6639 u44 44),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3455,Z7710,Z3455,Z3455⟩⟩,⟨⟨(R Z807 u76 76),(R Z4826 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1754,(R Z5549 u106 106),Z1754,Z1754⟩,⟨Z2612,Z7017,Z2612,Z2612⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R (R Z4864 u76 76) u106 106) u117 117),Z859,Z859⟩,⟨Z1819,Z5590,Z1819,Z1819⟩,⟨(R Z2660 u123 123),Z7075,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z289,(R Z3975 u76 76),Z289,Z289⟩,⟨Z1108,(R Z5008 u117 117),Z1108,Z1108⟩,⟨Z1975,(R Z5703 u117 117),Z1975,Z1975⟩,⟨(R u57 Z2939 57),(R Z7288 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,Z4399,Z459,Z459⟩,⟨(R u91 Z1373 91),(R Z5259 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨(R u126 Z3302 126),(R Z7548 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z701,(R Z4737 u76 76),Z701,Z701⟩,⟨Z1637,(R (R Z5382 u90 90) u107 107),Z1637,Z1637⟩,⟨Z2487,Z6898,Z2487,Z2487⟩,⟨Z3528,(R (R Z7764 u28 28) u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R Z4899 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u68 Z1854 68),(R Z5617 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z7124 u44 44),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z5030,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R Z5753 u106 106) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7339 u44 44),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),Z4489,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1469 u30 30),Z5285,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2319 u46 46),Z6275,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3378,(R (R Z7593 u28 28) u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4774 u76 76) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1669 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2521 57),Z6934,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3596,(R Z7838 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z4941 u90 90),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1885,(R Z5654 u107 107),Z1885,Z1885⟩,⟨Z2732,Z7165,Z2732,Z2732⟩⟩,⟨⟨(R u7 Z344 7),(R Z4215 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2050 56),(R (R Z5784 u106 106) u117 117),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3115,Z7443,Z3115,Z3115⟩⟩,⟨⟨Z631,(R Z4571 u106 106),Z631,Z631⟩,⟨(R u126 Z1541 126),(R (R Z5336 u90 90) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),(R Z6409 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7676,Z3430,Z3430⟩⟩,⟨⟨Z779,(R (R Z4797 u76 76) u90 90),Z779,Z779⟩,⟨Z1724,Z5527,Z1724,Z1724⟩,⟨(R Z2585 u54 54),(R Z6982 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1073 u117 117),(R Z4981 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1931,(R (R Z5676 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u127 Z2868 127),Z7225,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4283 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5238 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7512 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4644,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u127 Z1588 127),(R Z5357 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2431,(R Z6694 u44 44),Z2431,Z2431⟩,⟨Z3470,(R Z7719 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z811,(R Z4832 u76 76),Z811,Z811⟩,⟨(R Z1762 u106 106),(R Z5557 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2623,Z7026,Z2623,Z2623⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R (R Z4871 u76 76) u107 107),Z873,Z873⟩,⟨(R Z1839 u44 44),(R Z5594 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2665 u123 123),Z7083,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z293,(R Z3995 u76 76),Z293,Z293⟩,⟨Z1118,(R Z5014 u106 106),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R Z5718 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2943 57),Z7299,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4415,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1381 91),Z5263,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2285,Z6114,Z2285,Z2285⟩,⟨Z3319,Z7559,Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R Z4742 u76 76) u107 107),Z705,Z705⟩,⟨Z1643,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1643,Z1643⟩,⟨Z2495,Z6905,Z2495,Z2495⟩,⟨Z3534,(R Z7792 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z4926,Z917,Z917⟩,⟨Z1858,(R (R Z5621 u107 107) u117 117),Z1858,Z1858⟩,⟨(R u56 Z2683 56),(R Z7132 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4083 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R Z4499 u117 117),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1484,Z5290,Z1484,Z1484⟩,⟨Z2325,Z6331,Z2325,Z2325⟩,⟨Z3385,(R Z7614 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2530,(R Z6942 u44 44),Z2530,Z2530⟩,⟨Z3611,(R Z7849 u44 44),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z4946 u90 90),Z1025,Z1025⟩,⟨Z1898,Z5661,Z1898,Z1898⟩,⟨(R Z2743 u54 54),Z7177,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u71 Z364 71),Z4231,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1191 56),(R (R Z5204 u90 90) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2061,(R Z5794 u107 107),Z2061,Z2061⟩,⟨(R Z3120 u123 123),Z7473,(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨Z641,(R Z4591 u107 107),Z641,Z641⟩,⟨Z1553,(R (R Z5342 u90 90) u106 106),Z1553,Z1553⟩,⟨(R Z2396 u106 106),Z6507,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3443,(R (R Z7693 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨Z788,(R (R Z4816 u76 76) u106 106),Z788,Z788⟩,⟨Z1731,Z5536,Z1731,Z1731⟩,⟨Z2596,(R Z6995 u28 28),Z2596,Z2596⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z4986,Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z5682,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u56 Z2885 56),(R Z7244 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4295 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5243 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2097 57),Z5830,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7517,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4665,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u91 Z1592 91) 127),(R (R Z5363 u90 90) u106 106),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u127 Z2443 127),Z6886,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3501,(R Z7727 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4840 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z5562 u117 117),Z1773,Z1773⟩,⟨Z2634,Z7038,Z2634,Z2634⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z879 20),(R Z4878 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1846,Z5606,Z1846,Z1846⟩,⟨Z2669,Z7093,Z2669,Z2669⟩⟩,⟨⟨Z297,(R Z4007 u76 76),Z297,Z297⟩,⟨Z1124,(R Z5019 u106 106),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z5726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z7307,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4435 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5270 u106 106),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6150,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4746 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1654,(R Z5392 u90 90),Z1654,Z1654⟩,⟨Z2503,Z6919,Z2503,Z2503⟩,⟨Z3568,(R Z7808 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z958 91),Z4930,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1862 68),Z5627,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,Z7147,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z332 71),Z4103,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5045,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2033 56),(R Z5766 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z3020 57),Z7400,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R Z4539 u117 117),Z615,Z615⟩,⟨(R Z1495 u125 125),Z5305,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z6357,Z2339,Z2339⟩,⟨Z3412,Z7636,Z3412,Z3412⟩⟩,⟨⟨Z758,(R (R Z4788 u76 76) u90 90),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5512 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6955 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3830,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1041,Z4966,Z1041,Z1041⟩,⟨Z1919,(R Z5666 u106 106),Z1919,Z1919⟩,⟨(R u126 Z2818 126),Z7190,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4247,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R Z5226 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2074,(R (R Z5803 u107 107) u117 117),Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7484 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z649,(R (R Z4607 u107 107) u117 117),Z649,Z649⟩,⟨(R Z1577 u63 63),(R Z5346 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2406,(R (R Z6554 u28 28) u44 44),Z2406,Z2406⟩,⟨Z3449,Z7705,Z3449,Z3449⟩⟩,⟨⟨Z800,(R Z4820 u76 76),Z800,Z800⟩,⟨Z1741,(R Z5543 u106 106),Z1741,Z1741⟩,⟨Z2607,Z7009,Z2607,Z2607⟩,Z3656⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R Z1097 u30 30),Z4994,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1957,Z5688,Z1957,Z1957⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),(R Z7255 u28 28),(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4305 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5249 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7521,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z683,Z4687,Z683,Z683⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R Z5369 u90 90) u117 117),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6890,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3509,(R Z7746 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4845 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5570,Z1791,Z1791⟩,⟨Z2643,Z7060,Z2643,Z2643⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R Z4861 u76 76) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5587,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2652,Z7069,Z2652,Z2652⟩⟩,⟨⟨Z272,Z3878,Z272,Z272⟩,⟨(R (R Z1102 u30 30) u54 54),Z5000,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1972,Z5696,Z1972,Z1972⟩,⟨(R u57 Z2936 57),Z7281,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z452,(R Z4383 u106 106),Z452,Z452⟩,⟨(R u91 Z1368 91),(R Z5254 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2161 u46 46),Z6030,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7542 u44 44),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z693,(R Z4716 u117 117),Z693,Z693⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5377 u90 90) u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2484,Z6895,Z2484,Z2484⟩,⟨Z3522,(R Z7757 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z4889 u76 76),Z909,Z909⟩,⟨(R u68 Z1851 68),(R Z5612 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u20 Z2676 20),(R Z7118 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4041 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5025 u107 107) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7334,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4473 u106 106),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨Z2313,Z6247,Z2313,Z2313⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4771 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R Z5399 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6927,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7823 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z977 20),(R Z4938 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1874,Z5645,Z1874,Z1874⟩,⟨(R (R Z2715 u84 84) u120 120),Z7157,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4191 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5196 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2046 56),(R (R Z5775 u106 106) u117 117),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7439,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z626,(R Z4564 u106 106),Z626,Z626⟩,⟨(R u126 Z1530 126),(R Z5332 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2347 u125 125),(R Z6386 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,(R (R Z7648 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨Z774,(R (R Z4793 u76 76) u90 90),Z774,Z774⟩,⟨Z1717,(R Z5523 u107 107),Z1717,Z1717⟩,⟨(R Z2581 u54 54),Z6976,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3841,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R Z4975 u117 117),Z1054,Z1054⟩,⟨Z1924,(R Z5673 u107 107),Z1924,Z1924⟩,⟨(R u56 Z2829 56),Z7204,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4271 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5235,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),Z5817,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3203 126),(R Z7502 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z657,Z4631,Z657,Z657⟩,⟨(R u91 Z1584 91),(R (R Z5354 u90 90) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2427 u63 63),(R Z6659 u44 44),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3456,Z7713,Z3456,Z3456⟩⟩,⟨⟨Z808,(R (R Z4828 u76 76) u106 106),Z808,Z808⟩,⟨Z1757,(R Z5551 u107 107),Z1757,Z1757⟩,⟨Z2613,Z7020,Z2613,Z2613⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z4866 u76 76) u106 106),Z864,Z864⟩,⟨Z1821,Z5591,Z1821,Z1821⟩,⟨(R Z2661 u123 123),Z7077,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z290,(R Z3983 u76 76),Z290,Z290⟩,⟨Z1112,Z5010,Z1112,Z1112⟩,⟨Z1976,(R Z5711 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z7290,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z460,Z4403,Z460,Z460⟩,⟨(R u91 Z1375 91),Z5260,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2210 u44 44),Z6057,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3303 126),Z7550,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z702,(R Z4738 u76 76),Z702,Z702⟩,⟨Z1638,(R (R Z5383 u90 90) u107 107),Z1638,Z1638⟩,⟨Z2489,Z6899,Z2489,Z2489⟩,⟨Z3530,(R Z7766 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3763,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4921 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,(R Z5618 u107 107),Z1855,Z1855⟩,⟨Z2680,Z7127,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R Z4059 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R Z5754 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2965,Z7341,Z2965,Z2965⟩⟩,⟨⟨(R u91 Z531 91),Z4491,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1470 u30 30),Z5286,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2320 u46 46),(R Z6278 u44 44),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z740 71),(R Z4776 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5406 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),Z6938,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3606,Z7840,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3808,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z4942 u90 90) u106 106),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1893,Z5655,Z1893,Z1893⟩,⟨Z2735,(R Z7168 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4223,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1175 71),(R Z5200 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z5789 u107 107),Z2052,Z2052⟩,⟨Z3117,(R Z7451 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z632,(R (R Z4575 u106 106) u117 117),Z632,Z632⟩,⟨(R u126 Z1542 126),(R Z5338 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),(R Z6410 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3433,(R Z7683 u44 44),Z3433,Z3433⟩⟩,⟨⟨Z780,(R Z4813 u76 76),Z780,Z780⟩,⟨Z1726,(R Z5528 u117 117),Z1726,Z1726⟩,⟨(R Z2586 u54 54),(R Z6988 u44 44),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4982 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1937,(R Z5678 u107 107),Z1937,Z1937⟩,⟨(R u127 Z2869 127),Z7227,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4284 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5239,Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z5823,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3207 126),Z7514,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4651,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1589 127),(R Z5358 u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2435 127),(R Z6695 u44 44),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3471,Z7721,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z4836 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z5559,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2629,Z7029,Z2629,Z2629⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z875 20),(R (R Z4874 u76 76) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5596,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2666,Z7084,Z2666,Z2666⟩⟩,⟨⟨Z294,(R Z3996 u76 76),Z294,Z294⟩,⟨Z1119,(R Z5015 u106 106),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z5720 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2944 57),Z7300,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4416,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1384 91),Z5266,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6127,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3321,(R Z7562 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),(R Z4743 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1644,(R (R Z5388 u90 90) u107 107),Z1644,Z1644⟩,⟨Z2498,Z6906,Z2498,Z2498⟩,⟨Z3563,(R Z7799 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z921 20),(R Z4927 u106 106),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u68 Z1859 68),(R Z5623 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z7133 u28 28) u44 44),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4088 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5038 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5762 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7379 u44 44),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z4508,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1485,Z5292,Z1485,Z1485⟩,⟨Z2332,Z6341,Z2332,Z2332⟩,⟨Z3386,Z7625,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4785 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z5509,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6948,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R Z4947 u90 90),Z1030,Z1030⟩,⟨Z1899,(R (R Z5663 u106 106) u107 107),Z1899,Z1899⟩,⟨(R Z2744 u54 54),(R Z7178 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4235,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u20 Z1193 20),(R Z5206 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2067,(R Z5797 u107 107),Z2067,Z2067⟩,⟨(R Z3121 u123 123),(R Z7479 u44 44),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z644,(R Z4595 u107 107),Z644,Z644⟩,⟨Z1555,(R (R Z5343 u90 90) u107 107),Z1555,Z1555⟩,⟨Z2401,Z6525,Z2401,Z2401⟩,⟨Z3445,(R Z7695 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z794,(R (R Z4817 u76 76) u107 107),Z794,Z794⟩,⟨Z1734,(R Z5538 u117 117),Z1734,Z1734⟩,⟨Z2599,(R Z6996 u28 28),Z2599,Z2599⟩,Z3649⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1079,Z4989,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5683 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 Z2888 56),Z7246,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4297 u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5245,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2100 57),(R Z5833 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3246 127),(R Z7518 u44 44),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z679,Z4667,Z679,Z679⟩,⟨(R u127 Z1594 127),(R Z5365 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2449 u107 107),Z6887,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,(R Z7728 u44 44),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z825 1),(R Z4841 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z5564,Z1787,Z1787⟩,⟨Z2635,Z7042,Z2635,Z2635⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R (R Z4879 u76 76) u117 117),Z881,Z881⟩,⟨Z1847,(R (R Z5608 u106 106) u107 107),Z1847,Z1847⟩,⟨(R u20 Z2670 20),(R Z7097 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z298,(R (R Z4011 u76 76) u106 106),Z298,Z298⟩,⟨Z1125,(R Z5021 u107 107),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z5728 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),Z7309,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4447,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5271 u106 106),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6154 u44 44),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3333,Z7583,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4747 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1655,(R (R Z5393 u90 90) u117 117),Z1655,Z1655⟩,⟨Z2504,Z6920,Z2504,Z2504⟩,⟨Z3569,(R Z7813 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3783,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z961 91),Z4931,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1863 68),(R Z5628 u117 117),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R Z7148 u44 44),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4107 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1161 71),Z5049,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2036 56),(R Z5768 u106 106),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3021 57),Z7409,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z618,Z4545,Z618,Z618⟩,⟨(R Z1496 u125 125),(R Z5308 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),Z6359,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3413,Z7637,Z3413,Z3413⟩⟩,⟨⟨Z768,(R (R (R Z4789 u76 76) u90 90) u106 106),Z768,Z768⟩,⟨(R u65 Z1703 65),Z5513,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z6957,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3832,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1044,(R Z4969 u106 106),Z1044,Z1044⟩,⟨(R Z1920 u117 117),(R Z5667 u106 106),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7192 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4259 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5227,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2077 u120 120),(R Z5805 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7485 u44 44),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z651,(R Z4615 u107 107),Z651,Z651⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R Z5348 u90 90) u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2422 u63 63),(R (R Z6555 u28 28) u44 44),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3451,Z7706,Z3451,Z3451⟩⟩,⟨⟨Z804,(R Z4821 u76 76),Z804,Z804⟩,⟨Z1744,(R Z5544 u106 106),Z1744,Z1744⟩,⟨Z2608,Z7011,Z2608,Z2608⟩,Z3663⟩⟩,⟨⟨⟨Z268,Z3874,Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),Z4995,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1959,(R Z5689 u117 117),Z1959,Z1959⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7261 u44 44),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z436,(R Z4307 u90 90),Z436,Z436⟩,⟨(R (R Z1310 u28 28) u30 30),Z5250,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5858 u117 117),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7524 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z684,(R Z4695 u117 117),Z684,Z684⟩,⟨Z1606,(R Z5371 u90 90),Z1606,Z1606⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6891 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3510,(R Z7752 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u65 Z845 65),(R Z4847 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5573 u117 117),Z1797,Z1797⟩,⟨Z2645,Z7061,Z2645,Z2645⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z4862 u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5588 u106 106),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2655,Z7071,Z2655,Z2655⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨Z1103,(R Z5003 u107 107),Z1103,Z1103⟩,⟨Z1973,(R Z5698 u117 117),Z1973,Z1973⟩,⟨(R u57 Z2937 57),(R Z7283 u44 44),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z453,(R Z4387 u107 107),Z453,Z453⟩,⟨(R u91 Z1369 91),Z5256,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6031,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7544,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z699,(R Z4734 u76 76),Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5378 u90 90) u106 106) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6896,Z2485,Z2485⟩,⟨Z3524,(R (R Z7759 u28 28) u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4892 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,(R (R Z5613 u106 106) u117 117),Z1852,Z1852⟩,⟨(R u56 Z2677 56),Z7122,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4043 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5027 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5745,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),Z7337,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R Z4475 u106 106),Z515,Z515⟩,⟨Z1458,(R Z5280 u107 107),Z1458,Z1458⟩,⟨(R Z2316 u46 46),Z6269,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),(R Z4772 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5401 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6928 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7825,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z983 20),(R Z4939 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1879,(R Z5648 u117 117),Z1879,Z1879⟩,⟨(R (R Z2717 u84 84) u120 120),Z7158,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4203,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5197 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2047 56),(R Z5777 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7440 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z628,(R Z4567 u106 106),Z628,Z628⟩,⟨(R u126 Z1535 126),(R Z5333 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z6394,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z7650 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z777,(R (R Z4794 u76 76) u90 90),Z777,Z777⟩,⟨Z1718,Z5524,Z1718,Z1718⟩,⟨(R Z2582 u54 54),(R Z6978 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z4977,Z1070,Z1070⟩,⟨Z1925,(R Z5674 u107 107),Z1925,Z1925⟩,⟨(R u56 Z2832 56),Z7213,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4275 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5236,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R Z7508 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R Z4635 u117 117),Z663,Z663⟩,⟨(R u91 Z1585 91),(R Z5355 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,(R Z6675 u44 44),Z2429,Z2429⟩,⟨Z3458,(R Z7714 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4829 u76 76) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5552 u107 107),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2619,Z7021,Z2619,Z2619⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z865 20),(R (R Z4868 u76 76) u107 107),(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1824,Z5592,Z1824,Z1824⟩,⟨(R Z2663 u123 123),(R Z7078 u44 44),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z291,(R (R Z3988 u76 76) u90 90),Z291,Z291⟩,⟨Z1114,(R (R Z5012 u106 106) u107 107),Z1114,Z1114⟩,⟨Z1977,(R (R Z5713 u106 106) u117 117),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z7295,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z461,(R Z4407 u117 117),Z461,Z461⟩,⟨(R u91 Z1378 91),Z5261,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2212 u44 44),Z6059,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3306 126),Z7555,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z703,(R Z4739 u76 76),Z703,Z703⟩,⟨Z1640,(R (R Z5384 u90 90) u107 107),Z1640,Z1640⟩,⟨Z2491,Z6900,Z2491,Z2491⟩,⟨Z3531,(R Z7768 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨(R Z915 u90 90),Z4924,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1856,(R Z5619 u107 107),Z1856,Z1856⟩,⟨(R u20 Z2681 20),(R Z7129 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4067,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5032 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R (R Z5755 u106 106) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7342,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z4492,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1471 u30 30),Z5287,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2321,Z6305,Z2321,Z2321⟩,⟨Z3382,(R Z7595 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R Z4777 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R (R Z5408 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),Z6939,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,(R Z7844 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3809,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z4944 u90 90),Z1023,Z1023⟩,⟨Z1894,Z5657,Z1894,Z1894⟩,⟨(R Z2740 u54 54),Z7170,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z4227,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5201 u90 90),Z1182,Z1182⟩,⟨Z2057,(R Z5790 u107 107),Z2057,Z2057⟩,⟨(R Z3118 u123 123),(R Z7464 u44 44),(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨Z635,(R Z4581 u106 106),Z635,Z635⟩,⟨(R u126 Z1546 126),(R Z5340 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),(R Z6411 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3434,Z7687,Z3434,Z3434⟩⟩,⟨⟨Z782,(R Z4814 u76 76),Z782,Z782⟩,⟨Z1729,Z5530,Z1729,Z1729⟩,⟨Z2589,Z6990,Z2589,Z2589⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1075 u117 117),Z4983,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5680,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7236,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4288 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5240,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z5824 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3208 126),Z7515,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4655,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u91 Z1590 91),(R (R Z5359 u90 90) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u127 Z2437 127),Z6884,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3472,(R Z7723 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),(R Z4838 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),Z5560,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2630,(R Z7032 u44 44),Z2630,Z2630⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R Z4876 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5598 u106 106),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u56 Z2667 56),(R Z7085 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z295,(R Z3999 u76 76),Z295,Z295⟩,⟨Z1121,(R Z5016 u106 106),Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z5723 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7302,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4427,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5268 u106 106) u107 107),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6130 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3323,Z7564,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),(R Z4744 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,(R Z5390 u90 90),Z1649,Z1649⟩,⟨Z2501,(R Z6907 u28 28),Z2501,Z2501⟩,⟨Z3564,Z7801,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z943 u27 27),(R Z4928 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1860 68),Z5625,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7135 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4091,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z5763 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7393 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4531,Z599,Z599⟩,⟨Z1487,Z5296,Z1487,Z1487⟩,⟨Z2334,Z6342,Z2334,Z2334⟩,⟨Z3388,(R Z7628 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4786 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5510,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R Z6949 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3828,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1032,(R (R Z4948 u90 90) u117 117),Z1032,Z1032⟩,⟨Z1902,(R Z5664 u106 106),Z1902,Z1902⟩,⟨(R u126 Z2815 126),Z7179,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4239 u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5224,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2069,(R Z5800 u107 107),Z2069,Z2069⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7481,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z646,(R Z4603 u107 107),Z646,Z646⟩,⟨Z1556,(R Z5344 u90 90),Z1556,Z1556⟩,⟨Z2402,Z6527,Z2402,Z2402⟩,⟨Z3446,(R Z7701 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z798,(R Z4818 u76 76),Z798,Z798⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨Z2602,(R Z6999 u28 28),Z2602,Z2602⟩,Z3651⟩⟩,⟨⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1082,(R Z4992 u106 106),Z1082,Z1082⟩,⟨Z1951,Z5685,Z1951,Z1951⟩,⟨(R u56 Z2897 56),(R Z7251 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4299 u90 90) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5247,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),Z5845,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3247 127),Z7519,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z680,Z4675,Z680,Z680⟩,⟨(R u127 Z1595 127),(R Z5366 u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3505,(R Z7742 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z827 1),(R Z4843 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨Z2638,Z7051,Z2638,Z2638⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z4881 u76 76),Z882,Z882⟩,⟨(R u68 Z1848 68),(R Z5609 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2671 56),Z7107,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4019 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R Z5022 u107 107),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z5730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z7322 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,Z4451,Z493,Z493⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5273 u106 106) u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6155 u44 44),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3335,(R Z7584 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R Z4749 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5395 u90 90),Z1656,Z1656⟩,⟨Z2505,Z6924,Z2505,Z2505⟩,⟨Z3570,Z7815,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3784,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z966 u67 67) u84 84),Z4932,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1864 68),Z5630,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2706,Z7150,Z2706,Z2706⟩⟩,⟨⟨Z334,Z4113,Z334,Z334⟩,⟨(R u71 Z1163 71),(R Z5052 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2038 56),(R Z5769 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3032 57),Z7412,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,Z4548,Z620,Z620⟩,⟨(R Z1497 u125 125),(R Z5328 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),(R Z6362 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3415,(R Z7639 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z770,(R (R (R Z4790 u76 76) u90 90) u107 107),Z770,Z770⟩,⟨(R u65 Z1704 65),(R Z5517 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),(R Z6961 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3618⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3833,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1046,(R Z4970 u107 107),Z1046,Z1046⟩,⟨(R Z1921 u117 117),(R (R Z5668 u106 106) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,Z7193,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R Z4263 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1202 56),Z5229,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2078,(R (R Z5807 u107 107) u117 117),Z2078,Z2078⟩,⟨(R u126 Z3200 126),Z7488,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5350 u90 90),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2423,(R Z6562 u28 28),Z2423,Z2423⟩,⟨Z3452,Z7707,Z3452,Z3452⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4822 u76 76) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1750,(R Z5545 u106 106),Z1750,Z1750⟩,⟨Z2610,Z7014,Z2610,Z2610⟩,Z3666⟩⟩,⟨⟨⟨Z269,Z3875,Z269,Z269⟩,⟨(R Z1099 u54 54),Z4996,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1960,Z5691,Z1960,Z1960⟩,⟨(R (R u56 Z2903 56) u64 64),Z7263,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z440,(R Z4308 u90 90),Z440,Z440⟩,⟨(R (R Z1311 u28 28) u30 30),Z5251,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2145,(R Z5864 u117 117),Z2145,Z2145⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7529 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z686,Z4703,Z686,Z686⟩,⟨Z1614,(R (R Z5374 u90 90) u106 106),Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),Z6892,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3512,(R Z7753 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z847 65),(R Z4851 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5575,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2646,Z7063,Z2646,Z2646⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4863 u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z5589 u107 107),Z1818,Z1818⟩,⟨Z2658,Z7074,Z2658,Z2658⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1105,Z5006,Z1105,Z1105⟩,⟨Z1974,Z5700,Z1974,Z1974⟩,⟨(R u57 Z2938 57),Z7285,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z456,Z4391,Z456,Z456⟩,⟨(R u91 Z1372 91),(R Z5258 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2207,Z6039,Z2207,Z2207⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7547,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z700,(R (R Z4735 u76 76) u90 90),Z700,Z700⟩,⟨Z1635,(R (R Z5380 u90 90) u106 106),Z1635,Z1635⟩,⟨Z2486,(R Z6897 u44 44),Z2486,Z2486⟩,⟨Z3527,(R Z7761 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4896 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u68 Z1853 68),(R Z5615 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2678 56),Z7123,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4044 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5748 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z7338,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4480 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1461,(R Z5283 u107 107),Z1461,Z1461⟩,⟨(R Z2318 u46 46),Z6271,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3376,(R Z7592 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z736 71),(R Z4773 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5403 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6930,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7828 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4940 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1883,(R Z5653 u106 106),Z1883,Z1883⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7163 u44 44),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4211,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R (R Z5198 u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2049 56),(R Z5781 u106 106),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7442,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z629,(R Z4568 u106 106),Z629,Z629⟩,⟨(R u126 Z1536 126),(R Z5334 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),Z6395,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R Z7674 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z778,(R (R (R Z4795 u76 76) u90 90) u117 117),Z778,Z778⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨Z2584,Z6980,Z2584,Z2584⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),Z4979,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1928,(R Z5675 u107 107),Z1928,Z1928⟩,⟨Z2838,(R Z7217 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4279 u90 90) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5237 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5819 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),Z7510,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4643,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5356 u90 90),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u127 Z2430 127),(R Z6691 u44 44),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3469,Z7716,Z3469,Z3469⟩⟩,⟨⟨(R Z810 u76 76),(R Z4830 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1760 u106 106),(R Z5554 u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2620,(R Z7023 u44 44),Z2620,Z2620⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z869,(R (R Z4869 u76 76) u107 107),Z869,Z869⟩,⟨Z1830,Z5593,Z1830,Z1830⟩,⟨(R Z2664 u123 123),Z7080,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z292,(R Z3993 u76 76),Z292,Z292⟩,⟨Z1115,(R Z5013 u106 106),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z5715 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2942 57),Z7298,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z462,(R Z4408 u117 117),Z462,Z462⟩,⟨(R u91 Z1379 91),Z5262,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2213 u44 44),Z6111,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,(R Z7557 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z704,(R (R Z4741 u76 76) u106 106),Z704,Z704⟩,⟨Z1642,(R (R Z5385 u90 90) u107 107),Z1642,Z1642⟩,⟨Z2493,Z6902,Z2493,Z2493⟩,⟨Z3533,(R Z7787 u44 44),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4925,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1857 68),(R Z5620 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u20 Z2682 20),(R Z7130 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4071,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5034,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z5756 u106 106) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7358 u28 28) u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z547,Z4495,Z547,Z547⟩,⟨(R Z1472 u30 30),(R Z5288 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2323,Z6307,Z2323,Z2323⟩,⟨Z3384,(R Z7596 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5410 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),Z6941,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,Z7846,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1024,(R Z4945 u90 90),Z1024,Z1024⟩,⟨Z1897,(R Z5659 u117 117),Z1897,Z1897⟩,⟨(R Z2741 u54 54),Z7173,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4228,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R Z5202 u90 90),Z1184,Z1184⟩,⟨Z2058,(R Z5791 u107 107),Z2058,Z2058⟩,⟨(R Z3119 u123 123),(R Z7470 u44 44),(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨Z637,(R Z4583 u106 106),Z637,Z637⟩,⟨(R Z1547 u90 90),(R Z5341 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2394 126),(R Z6495 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3439,(R Z7690 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z787,(R Z4815 u76 76),Z787,Z787⟩,⟨Z1730,Z5534,Z1730,Z1730⟩,⟨Z2593,(R Z6993 u28 28),Z2593,Z2593⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z4985,Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),Z5681,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 Z2884 56),Z7241,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4291 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5241,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z5826,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),Z7516,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4659 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u91 Z1591 91),(R Z5361 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u127 Z2441 127),Z6885,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3500,Z7725,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4839 u76 76) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,Z5561,Z1765,Z1765⟩,⟨Z2632,Z7034,Z2632,Z2632⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3750,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z878 20),(R Z4877 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1845,(R Z5599 u107 107),Z1845,Z1845⟩,⟨Z2668,Z7089,Z2668,Z2668⟩⟩,⟨⟨Z296,(R Z4004 u76 76),Z296,Z296⟩,⟨Z1123,(R (R Z5017 u106 106) u117 117),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z7303 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4431 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5269 u106 106),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6138,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1653,(R Z5391 u90 90),Z1653,Z1653⟩,⟨Z2502,Z6915,Z2502,Z2502⟩,⟨Z3566,Z7806,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z954 91),Z4929,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1861,Z5626,Z1861,Z1861⟩,⟨Z2694,Z7146,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z331 71),Z4095,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R Z5043 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R Z5764 u106 106) u117 117),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7398,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z609,Z4535,Z609,Z609⟩,⟨Z1490,Z5301,Z1490,Z1490⟩,⟨Z2336,Z6343,Z2336,Z2336⟩,⟨Z3390,(R Z7633 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4787 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5511 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6951,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3829,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1038,(R Z4950 u90 90),Z1038,Z1038⟩,⟨Z1908,(R Z5665 u106 106),Z1908,Z1908⟩,⟨(R u126 Z2816 126),Z7186,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4245,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1196,(R Z5225 u106 106),Z1196,Z1196⟩,⟨Z2071,(R Z5802 u107 107),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7482,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z647,(R Z4604 u107 107),Z647,Z647⟩,⟨(R Z1574 u27 27),(R Z5345 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2403,(R Z6551 u28 28),Z2403,Z2403⟩,⟨Z3447,Z7703,Z3447,Z3447⟩⟩,⟨⟨Z799,(R Z4819 u76 76),Z799,Z799⟩,⟨Z1739,(R (R Z5542 u106 106) u107 107),Z1739,Z1739⟩,⟨Z2605,Z7007,Z2605,Z2605⟩,Z3653⟩⟩,⟨⟨⟨Z265,Z3868,Z265,Z265⟩,⟨Z1088,(R Z4993 u107 107),Z1088,Z1088⟩,⟨Z1954,Z5687,Z1954,Z1954⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7254 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4300 u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5248 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z5848 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3257 127),Z7520,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z681,(R Z4679 u117 117),Z681,Z681⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5367 u90 90),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨Z2463,Z6889,Z2463,Z2463⟩,⟨Z3508,(R Z7743 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u65 Z840 65),(R Z4844 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z5568 u117 117),Z1790,Z1790⟩,⟨Z2640,Z7056,Z2640,Z2640⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R Z4883 u76 76),Z884,Z884⟩,⟨Z1849,(R Z5610 u106 106),Z1849,Z1849⟩,⟨(R u56 Z2672 56),(R Z7108 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4020 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z5023 u107 107),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5736,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7332,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z497,(R Z4455 u117 117),Z497,Z497⟩,⟨(R u91 Z1427 91),(R Z5275 u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4768 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,(R Z5397 u90 90),Z1657,Z1657⟩,⟨Z2506,Z6925,Z2506,Z2506⟩,⟨Z3589,(R Z7819 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z971 20),(R Z4933 u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1865,Z5632,Z1865,Z1865⟩,⟨(R Z2713 u120 120),(R Z7154 u44 44),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4115,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5194 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2042 56),(R (R Z5770 u106 106) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3071,(R Z7413 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z621,(R (R Z4555 u106 106) u107 107),Z621,Z621⟩,⟨(R Z1498 u125 125),(R (R Z5330 u90 90) u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),Z6370,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3422,Z7640,Z3422,Z3422⟩⟩,⟨⟨Z771,(R (R Z4791 u76 76) u90 90),Z771,Z771⟩,⟨Z1706,Z5519,Z1706,Z1706⟩,⟨Z2560,Z6965,Z2560,Z2560⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3835,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1049,Z4971,Z1049,Z1049⟩,⟨(R Z1922 u117 117),(R Z5670 u106 106),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2826 56),Z7195,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z387,(R Z4265 u90 90),Z387,Z387⟩,⟨Z1210,(R Z5231 u117 117),Z1210,Z1210⟩,⟨(R Z2079 u120 120),(R Z5809 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7491 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z653,Z4624,Z653,Z653⟩,⟨(R u91 Z1580 91),(R Z5352 u90 90),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2425 u63 63),Z6611,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,(R Z7708 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R Z806 u76 76),(R Z4824 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1751,(R (R Z5547 u106 106) u117 117),Z1751,Z1751⟩,⟨Z2611,Z7016,Z2611,Z2611⟩,Z3670⟩⟩,⟨⟨⟨Z270,Z3876,Z270,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),Z4997,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7270,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z450,Z4371,Z450,Z450⟩,⟨(R Z1312 u28 28),Z5252,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5931,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7539,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5375 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6893,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3515,(R Z7754 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z849 65),(R Z4857 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1814 u67 67),Z5579,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2649,(R Z7064 u44 44),Z2649,Z2649⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33428 ok33428)
