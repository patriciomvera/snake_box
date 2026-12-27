import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36582 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630838312) (lf 127555161374762) (lf 90117)) (node (lf 1335331) (lf 1116994970222805032) (lf 1335331) (lf 1335331)) (node (lf 47833655337027) (lf 1026926274868215872) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 79174032212100) (lf 123158188318784) (lf 8191246185913173721150) (lf 79174032212100)) (node (lf 12550774955) (lf 8412553061706957799468) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 125359359623268) (lf 7449731143) (lf 7449731143)) (node (lf 3318163) (lf 792724803814735892) (lf 3318163) (lf 3318163))) (node (node (lf 5570207763) (lf 105563585773608) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 112163071459380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312102153994270) (lf 134705745051690) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3391797) (lf 936849887629803542) (lf 3391797) (lf 3391797))) (node (node (lf 120409073885339) (lf 126454307012680) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 119860459126838) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777095) (lf 7231844327605877866504) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375473) (lf 7969930276531855818784) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1138823) (lf 119858310512651) (lf 891820490170613828) (lf 1138823)) (node (lf 1351717) (lf 126450682888232) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 123159933616192) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798647) (lf 1044925282898968588) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479126669) (lf 125353654517832) (lf 1044949476047454278) (lf 112710479126669)) (node (lf 130303739125925) (lf 123156845625388) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252492816) (lf 1035953265466703958) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3293453) (lf 127555698065428) (lf 3293453) (lf 3293453))) (node (node (lf 10537312389) (lf 119858311430188) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 125358016593972) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345441489) (lf 134705745363024) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440961) (lf 7969930271034297679894) (lf 3440961) (lf 3440961))) (node (node (lf 103914386137229) (lf 126458870857830) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028256) (lf 1117015865104990262) (lf 175926223028256) (lf 175926223028256)) (node (lf 136904835916005) (lf 891809492369981448) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 127555161325604) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 15033491508) (lf 882809992917844030) (lf 1409392645)) (node (lf 1026915284114751620) (lf 125359358771240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 14631403592) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956185305) (lf 936849886958714892) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187979) (lf 15033491542) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 119858311184428) (lf 4228243499) (lf 4228243499)) (node (lf 729157) (lf 126458870612070) (lf 729157) (lf 729157)) (node (lf 3326231) (lf 1044946174157078548) (lf 3326231) (lf 3326231))) (node (node (lf 12416376981) (lf 10470015028) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814563866) (lf 15033417780) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 5903624711100845686792) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 792723705108398112) (lf 3244363) (lf 3244363))) (node (node (lf 6375858207) (lf 123156845396008) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 102260353335354) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941733) (lf 7305766411889671651336) (lf 1941733) (lf 1941733)) (node (lf 136348502523915) (lf 1044953871812329508) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 73735) (lf 864793387331960843) (lf 936859785516154954) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1026915279751774252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323533) (lf 125359358771272) (lf 130306155323533) (lf 130306155323533)) (node (lf 1720444884563640414) (lf 792716007721582612) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5436088337) (lf 126458870685798) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 119858981683252) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 134705744805900) (lf 5973401673) (lf 5973401673)) (node (lf 3260711) (lf 792723704437309462) (lf 3260711) (lf 3260711))) (node (node (lf 14564139169) (lf 1026922980091658298) (lf 14564139169) (lf 14564139169)) (node (lf 12685107357) (lf 918839889314185270) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041039229124) (lf 792716006916276232) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211615) (lf 882806692772347936) (lf 3211615) (lf 3211615))) (node (node (lf 158333969637392) (lf 837769590141796392) (lf 158333969637392) (lf 158333969637392)) (node (lf 14161600707) (lf 1026940574290968634) (lf 14161600707) (lf 14161600707)) (node (lf 3014766) (lf 8191327221019652587528) (lf 3014766) (lf 3014766)) (node (lf 14631010315) (lf 1071957877524906022) (lf 14631010315) (lf 14631010315))))) (node (node (node (node (lf 155659) (lf 136348770959400) (lf 104465954111550) (lf 155659)) (node (lf 3422871587) (lf 105558888153128) (lf 3422871587) (lf 3422871587)) (node (lf 47834057990211) (lf 112163071639616) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108019663920054450) (lf 8781316788803793485836) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 352267) (lf 1116998268757737483) (lf 1044953873557159998) (lf 352267)) (node (lf 24741897609229) (lf 864785691287486508) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1117018065604640868) (lf 14966989007) (lf 14966989007)) (node (lf 3514795) (lf 8191102047635353419796) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 14631010344) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 1035933474257109044) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373646) (lf 134703463465030) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359031) (lf 7305766419586253045782) (lf 3359031) (lf 3359031))) (node (node (lf 6862900449933387776138) (lf 15034056860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 1117004869988712502) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 128108608413863) (lf 828752500516749320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3482023) (lf 1044953871543894048) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 1116987273641295883) (lf 127556503601220) (lf 1204363)) (node (lf 24741763391493) (lf 15034056744) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933166964745) (lf 119859653361728) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781943) (lf 7674593209172499939340) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552835717) (lf 136348770959432) (lf 1044949476315889738) (lf 112711552835717)) (node (lf 130304007577765) (lf 119860459044908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 126458871365734) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 7674728321559367811092) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 94568470003756) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 15033090100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564909264) (lf 5460866824533992112136) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178821) (lf 1044953870872805398) (lf 3178821) (lf 3178821))) (node (node (lf 846763051944411276) (lf 1117018062383415396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 9150620988537844842550) (lf 106115691389105) (lf 106115691389105)) (node (lf 16644907238) (lf 999895883427069960) (lf 16644907238) (lf 16644907238)) (node (lf 3359103) (lf 936849888569327652) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630814725) (lf 8456142859) (lf 127556101013566) (lf 4630814725)) (node (lf 1368103) (lf 1035953265466703912) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 136353133035592) (lf 14698520779) (lf 14698520779)) (node (lf 9445854497302812360888) (lf 7453340366678639755276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302667) (lf 126452897726550) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 123156846067756) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257321074708) (lf 1117019159881777254) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3277083) (lf 8781587009179482718228) (lf 3277083) (lf 3277083))) (node (node (lf 14563942551) (lf 112162401124406) (lf 14563942551) (lf 14563942551)) (node (lf 105016045559963) (lf 1117019159478976564) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859779) (lf 828743704423596040) (lf 1859779) (lf 1859779)) (node (lf 3211601) (lf 792724804620042272) (lf 3211601) (lf 3211601))) (node (node (lf 14966595743) (lf 100059182432296) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1116994970222919738) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 1044939576281907208) (lf 15906676909) (lf 15906676909)) (node (lf 10469408779) (lf 891809494383247398) (lf 10469408779) (lf 10469408779)))) (node (node (node (lf 1122439) (lf 112162669420602) (lf 999913478834339920) (lf 1122439)) (node (lf 1035927981061849222) (lf 6863008545114027376684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062963875027697804) (lf 1117018059967332424) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249018081) (lf 1044917586854330388) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940557) (lf 1035953265466703883) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1116992771199516724) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486510664) (lf 1103489670912180246) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3457321) (lf 828753600967917590) (lf 3457321) (lf 3457321))) (node (node (lf 972878685320429716) (lf 112163072213056) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 864795044787617948) (lf 8412580088802280210486) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074085041038983332) (lf 7453160220494521352200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375461) (lf 127555698163744) (lf 3375461) (lf 3375461))) (node (node (lf 12953329823) (lf 119858981683240) (lf 12953329823) (lf 12953329823)) (node (lf 1613893) (lf 1035951072080609338) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 5534689831825006821388) (lf 974947) (lf 974947)) (node (lf 126454307012619) (lf 7674728331454972461094) (lf 126454307012619) (lf 126454307012619))))) (node (node (node (node (lf 548883) (lf 837764092583575563) (lf 118759605272664) (lf 548883)) (node (lf 12013838499) (lf 1035933474257109032) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1035940077366984768) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523817079) (lf 6272586616372495335436) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400971) (lf 13690798091) (lf 1044946177378304068) (lf 1400971)) (node (lf 1351104630041640972) (lf 1008911881190506540) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 136353133084792) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 891809493175287828) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 136349911810088) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 5771952180) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269275294) (lf 1103490773510832196) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 7674728322658879438870) (lf 3440955) (lf 3440955))) (node (node (lf 8043618172539877081226) (lf 13691486334) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309471) (lf 1116992771199778870) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726941383) (lf 7305658325498614562824) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506547) (lf 828753601907441700) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 102258474123275) (lf 127556637818950) (lf 1597587)) (node (lf 55528088969221) (lf 15033090088) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933703852041) (lf 123158188245056) (lf 48933703852041) (lf 48933703852041)) (node (lf 25233924214) (lf 855780695619387404) (lf 25233924214) (lf 25233924214))) (node (node (lf 7527046280383705464964) (lf 13691314262) (lf 8781623070961850581072) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 1117004869317623852) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329734800) (lf 1117018066544164964) (lf 123159329734800) (lf 123159329734800)) (node (lf 3178773) (lf 8781532965983954173972) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044239291965446) (lf 10469572660) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 15034171444) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214162190496) (lf 792710509358055432) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227975) (lf 891809493577941018) (lf 3227975) (lf 3227975))) (node (node (lf 2214846487) (lf 136349911859320) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 918839889582620730) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040878251) (lf 891813890416492552) (lf 16040878251) (lf 16040878251)) (node (lf 3473791) (lf 1044942876695887908) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221568645) (lf 100064618528822) (lf 999906881764573252) (lf 13221568645)) (node (lf 30239724216359) (lf 819749693805723692) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724082885) (lf 125351037157448) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105589) (lf 7674737324360576057356) (lf 2105589) (lf 2105589))) (node (node (lf 1695903) (lf 8456421387) (lf 1695903) (lf 1695903)) (node (lf 11879678096) (lf 9150620983040286703660) (lf 11879678096) (lf 11879678096)) (node (lf 52232641470487) (lf 134701986676744) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244321) (lf 7010456384819777716246) (lf 3244321) (lf 3244321))) (node (node (lf 10805747849) (lf 1035927980323160118) (lf 10805747849) (lf 10805747849)) (node (lf 102816351084699) (lf 918836590779252790) (lf 102816351084699) (lf 102816351084699)) (node (lf 195719848542244) (lf 7453151213295266594824) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375445) (lf 7674593220167616217120) (lf 3375445) (lf 3375445))) (node (node (lf 12819095703) (lf 13690634280) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1026932877709574202) (lf 5033746499) (lf 5033746499)) (node (lf 7449927759) (lf 7674737322161552801800) (lf 7449927759) (lf 7449927759)) (node (lf 102265051504698) (lf 855785095410728998) (lf 102265051504698) (lf 102265051504698)))) (node (node (node (lf 1122313) (lf 1035930175722176523) (lf 127557845844056) (lf 1122313)) (node (lf 162730472685576) (lf 981884785868062764) (lf 162730472685576) (lf 162730472685576)) (node (lf 5436465227) (lf 136347898544200) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 8191075026037589147668) (lf 3162371) (lf 3162371))) (node (node (lf 11879587985) (lf 1117019159478976523) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 112162668757044) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 1103490771094913056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260715) (lf 891809493309505558) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 1026926278626541632) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 112162400436278) (lf 35738356244511) (lf 35738356244511)) (node (lf 13208400242012121219142) (lf 1044917586049024008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 7674728328156437577760) (lf 3539301) (lf 3539301))) (node (node (lf 15100813469) (lf 100064014286888) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 679987) (lf 6124985642184786214924) (lf 679987) (lf 679987)) (node (lf 10470014987) (lf 1044943976341749798) (lf 10470014987) (lf 10470014987))))) (node (node (node (node (lf 1138821) (lf 94567328710700) (lf 882809992380973118) (lf 1138821)) (node (lf 15235080355) (lf 5771952168) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 1026926274868330560) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800679) (lf 7305631306099873546252) (lf 8523800679) (lf 8523800679))) (node (node (lf 1206973497100812292) (lf 9328836680) (lf 8191327254005001420868) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 864785694911365164) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 125359358771286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178765) (lf 127555161194516) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 837764099160358956) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 136347495497780) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025179297) (lf 1103496271203270726) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 7969885235038023893014) (lf 3277119) (lf 3277119))) (node (node (lf 86322065875085) (lf 125358956576868) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550622) (lf 1035947773277290550) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870068535266394310) (lf 828755799051681800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424633) (lf 882802294994272292) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 9060286516) (lf 127557308907600) (lf 872488965)) (node (lf 125905692565667) (lf 125358956118056) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101460473106039078920) (lf 9150620994035402981440) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 141303956299993) (lf 999895883695505420) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 647185) (lf 125358016593931) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 1116987273641639980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 136354072608888) (lf 5839151123) (lf 5839151123)) (node (lf 3211543) (lf 8191246162823429537812) (lf 3211543) (lf 3211543))) (node (node (lf 100615985488019) (lf 15033663540) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 14630764596) (lf 1531963) (lf 1531963)) (node (lf 6913024067) (lf 7453115184498247565320) (lf 6913024067) (lf 6913024067)) (node (lf 3424585) (lf 127555698114586) (lf 3424585) (lf 3424585))) (node (node (lf 4228112411) (lf 94562832187432) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695649) (lf 8412580091001303466042) (lf 141300197695649) (lf 141300197695649)) (node (lf 130857723248810) (lf 999900281473581064) (lf 130857723248810) (lf 130857723248810)) (node (lf 9060286475) (lf 1044946175230820388) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 11074183301) (lf 1026920777309929483) (lf 972886383511928902) (lf 11074183301)) (node (lf 56628540203047) (lf 112161729183788) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713566560397) (lf 125358956118088) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007229) (lf 1044949472155140108) (lf 2007229) (lf 2007229))) (node (node (lf 2214731789) (lf 136354072715384) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 864791188308672564) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103492968507588616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309861) (lf 792721505414021142) (lf 3309861) (lf 3309861))) (node (node (lf 14563844233) (lf 102265050955834) (lf 14563844233) (lf 14563844233)) (node (lf 846779546229620890) (lf 8412553067204515938358) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 128108474425541) (lf 1044916486537379848) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359063) (lf 891809493980594208) (lf 3359063) (lf 3359063))) (node (node (lf 1318945) (lf 125351036878888) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 123157785264186) (lf 13624713411) (lf 13624713411)) (node (lf 13503584176538181550126) (lf 8191264170624869285896) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 13691486219) (lf 936849888703545382) (lf 13691486219) (lf 13691486219)))) (node (node (node (lf 9740205138888510980100) (lf 112163071459339) (lf 7969876249829001691198) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 837764093523214380) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 15034171596) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 7305649324896429572116) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 94568469332008) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1035930175722176564) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 1103490771363348516) (lf 122060489244826) (lf 122060489244826)) (node (lf 3440941) (lf 127555161210902) (lf 3440941) (lf 3440941))) (node (node (lf 102815008792731) (lf 13691486280) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 1035927976699035702) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777123) (lf 7453178234893030866952) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457383) (lf 7969885240535582031904) (lf 3457383) (lf 3457383))) (node (node (lf 12953329809) (lf 119859250151464) (lf 12953329809) (lf 12953329809)) (node (lf 125357547602052) (lf 1116994970625966138) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251)) (node (lf 105562444922920) (lf 8781623047872106397734) (lf 105562444922920) (lf 105562444922920)))))) (node (node (node (node (node (lf 155653) (lf 15033491496) (lf 855785095679164458) (lf 155653)) (node (lf 2617548835) (lf 102263037575208) (lf 2617548835) (lf 2617548835)) (node (lf 56629748359235) (lf 1035933474257174592) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859795) (lf 7969660049559096819724) (lf 1859795) (lf 1859795))) (node (node (lf 1138699) (lf 1026926274868150283) (lf 1044943977952362558) (lf 1138699)) (node (lf 12550758563) (lf 8486340038001930223660) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 126458871251046) (lf 7449862223) (lf 7449862223)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 10469572648) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 105558888153140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913288357382309134366) (lf 16443179184) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3424565) (lf 972878684648833046) (lf 3424565) (lf 3424565))) (node (node (lf 120407194820755) (lf 136349911810120) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216705567) (lf 123158994010166) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777063) (lf 7305631303900850290696) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408241) (lf 8191291205416773091360) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204359) (lf 1026915279751708683) (lf 936856486444400708) (lf 1204359)) (node (lf 29139809902627) (lf 136347495497768) (lf 29139809902627) (lf 29139809902627)) (node (lf 40136939708425) (lf 1026940574693621824) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986667575) (lf 828753600296828940) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 126452897726536) (lf 8781587036667273412678) (lf 112711552868493)) (node (lf 103915460059277) (lf 1026915279751938092) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573325) (lf 1117018059967332438) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326221) (lf 7305766418486741418004) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 123156846313516) (lf 85771907383428) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 126457528238132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622460577) (lf 134705745428568) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473729) (lf 8191291199919214952470) (lf 3473729) (lf 3473729))) (node (node (lf 720662262378037388) (lf 136354475507832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 21475368992) (lf 123157517156406) (lf 21475368992) (lf 21475368992)) (node (lf 136355080093924) (lf 909823890879496200) (lf 136355080093924) (lf 136355080093924)) (node (lf 3187075) (lf 855785095276511268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 125351036878859) (lf 891817192172601406) (lf 4630618117)) (node (lf 125355399856260) (lf 126458870415400) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893214411) (lf 15034056776) (lf 13893214411) (lf 13893214411)) (node (lf 141303956185273) (lf 972878683977744396) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187975) (lf 15033090059) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1026943871886327852) (lf 7449468971) (lf 7449468971)) (node (lf 729109) (lf 136354475262072) (lf 729109) (lf 729109)) (node (lf 3162395) (lf 7969930269934786052116) (lf 3162395) (lf 3162395))) (node (node (lf 14563860629) (lf 837769596718497846) (lf 14563860629) (lf 14563860629)) (node (lf 1414162721943142426) (lf 1035953265466703924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892579) (lf 6051198663690790535176) (lf 1892579) (lf 1892579)) (node (lf 3260747) (lf 7305649331493499338784) (lf 3260747) (lf 3260747))) (node (node (lf 10805829787) (lf 1035922479140667432) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 119859250266170) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941709) (lf 7674701293364533772296) (lf 1941709) (lf 1941709)) (node (lf 10469310475) (lf 8781623046772594769956) (lf 10469310475) (lf 10469310475)))) (node (node (node (lf 188423) (lf 102263641669690) (lf 999910180299456586) (lf 188423)) (node (lf 127005875298467) (lf 1035922479140732972) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 136354475212872) (lf 130305886822541) (lf 130305886822541)) (node (lf 1720444884563640382) (lf 7231799298206673846292) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9731940489) (lf 126458870415371) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 123157516566580) (lf 12550856883) (lf 12550856883)) (node (lf 8120901719) (lf 1103489670777962516) (lf 8120901719) (lf 8120901719)) (node (lf 3309863) (lf 828752501456273430) (lf 3309863) (lf 3309863))) (node (node (lf 14564139145) (lf 1116994972639232058) (lf 14564139145) (lf 14564139145)) (node (lf 12953559213) (lf 864791189785149494) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229092) (lf 828744803935240200) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 891813892027105312) (lf 3318163) (lf 3318163))) (node (node (lf 10805829789) (lf 864791188308672552) (lf 10805829789) (lf 10805829789)) (node (lf 15235342531) (lf 1117012566838542394) (lf 15235342531) (lf 15235342531)) (node (lf 24696963152) (lf 1044953869933281288) (lf 24696963152) (lf 24696963152)) (node (lf 14631010443) (lf 7969849215037097885734) (lf 14631010443) (lf 14631010443))))) (node (node (node (node (lf 286731) (lf 8456044555) (lf 107764488994884) (lf 286731)) (node (lf 6644097059) (lf 119859652853800) (lf 6644097059) (lf 6644097059)) (node (lf 98530627489893313900199942) (lf 119860459208768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040053) (lf 792716007184711692) (lf 2040053) (lf 2040053))) (node (node (lf 614411) (lf 105561572507659) (lf 7674737355146901635140) (lf 614411)) (node (lf 1351104630041640972) (lf 918839888643096620) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040730831) (lf 125358016807012) (lf 16040730831) (lf 16040730831)) (node (lf 3383707) (lf 1044926382947483668) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 15033663528) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 1116998268757737524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 134704134553680) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 7674701301061115166742) (lf 3424567) (lf 3424567))) (node (node (lf 8043492070650799079562) (lf 125358017052772) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 112162400878646) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526599) (lf 1044925282630533128) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539313) (lf 8781623044573571514400) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335435) (lf 1116987274916986924) (lf 936857585956028486) (lf 1335435)) (node (lf 55528357437477) (lf 125358016593960) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 1026943873228505152) (lf 48933703852101) (lf 48933703852101)) (node (lf 136356019617974) (lf 8191102043237306908684) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 112711552966797) (lf 8456306695) (lf 1044953874362466378) (lf 112711552966797)) (node (lf 103915728511117) (lf 123158993928236) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912791199888) (lf 136354476015736) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 7969876226739257507860) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 100066027552820) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 126450683002932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1013431976446263456) (lf 5534653800828964536328) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227973) (lf 1044957169407737878) (lf 3227973) (lf 3227973))) (node (node (lf 846764701413179532) (lf 125354795581540) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197744825) (lf 1035927978309894198) (lf 141300197744825) (lf 141300197744825)) (node (lf 16644907236) (lf 127555161096200) (lf 16644907236) (lf 16644907236)) (node (lf 3383707) (lf 127555698196516) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 9329164340) (lf 891820490707484740) (lf 9463472261)) (node (lf 25841275035683) (lf 1117018059967332392) (lf 25841275035683) (lf 25841275035683)) (node (lf 14698537163) (lf 13691240520) (lf 14698537163) (lf 14698537163)) (node (lf 9445854497302812229816) (lf 8191210129628363997196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1695883) (lf 126450683002891) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 8486529189186280128556) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 1103458883646619656) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326235) (lf 8191327227616722354196) (lf 3326235) (lf 3326235))) (node (node (lf 12416376969) (lf 119858982518838) (lf 12416376969) (lf 12416376969)) (node (lf 103916399648939) (lf 126452293746740) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859747) (lf 7010429355525432049672) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 828753601639006240) (lf 3244369) (lf 3244369))) (node (node (lf 10671579287) (lf 102258474123304) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 102263037689914) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 7305793433487435923464) (lf 15906480301) (lf 15906480301)) (node (lf 100066027552779) (lf 936845490657034278) (lf 100066027552779) (lf 100066027552779)))) (node (node (node (lf 1237127) (lf 102260353220619) (lf 127557308973136) (lf 1237127)) (node (lf 126456052375686) (lf 7084369473998944649260) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062962225558880396) (lf 125352782102600) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018049) (lf 1044919785877618708) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805715081) (lf 1117018059967332363) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 100064014286900) (lf 12550824083) (lf 12550824083)) (node (lf 16711950553) (lf 1103490770423824406) (lf 16711950553) (lf 16711950553)) (node (lf 3522857) (lf 7305658333195195957270) (lf 3522857) (lf 3522857))) (node (node (lf 972878684649324680) (lf 105563585953856) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 8486367065097252634678) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 7305766425083811184672) (lf 3391845) (lf 3391845))) (node (node (lf 15100813471) (lf 123157516566568) (lf 15100813471) (lf 15100813471)) (node (lf 4899512387) (lf 1117015865373425722) (lf 4899512387) (lf 4899512387)) (node (lf 974899) (lf 5682263784414951669772) (lf 974899) (lf 974899)) (node (lf 136349911933048) (lf 8191237165519779430438) (lf 136349911933048) (lf 136349911933048))))) (node (node (node (node (lf 548899) (lf 864785690750451723) (lf 122058140155998) (lf 548899)) (node (lf 15235063971) (lf 1116998268757737512) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1117004870659801152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 1663115) (lf 5771952135) (lf 7969930296323065118788) (lf 1663115)) (node (lf 164929764360204) (lf 8412580083304722071596) (lf 164929764360204) (lf 164929764360204)) (node (lf 14966972615) (lf 126458467762262) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 909823891684802580) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 10470015016) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 14630322228) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177917086) (lf 1103496271069052996) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473723) (lf 7969876227838769135638) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397525) (lf 14631010390) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299327646) (lf 100064014549046) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805726941351) (lf 7674593206973476683784) (lf 135805726941351) (lf 135805726941351)) (node (lf 3252619) (lf 1044926384021225508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 102263909990452) (lf 1071965574777389126) (lf 1597603)) (node (lf 29140078338053) (lf 125351037157416) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101460473106039095364) (lf 8486529200181396406336) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 206716307161176) (lf 882802293383659532) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7527046286980775231620) (lf 14631403531) (lf 8781650092559614853200) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 112161729789996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 125358956331108) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 7453376399873705295892) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 13691486260) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 125358956118068) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 828739306377019400) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 891813891624452122) (lf 3260743) (lf 3260743))) (node (node (lf 4228128799) (lf 819749693805658152) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 864793388808405050) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040681643) (lf 909828288926007304) (lf 16040681643) (lf 16040681643)) (node (lf 3539327) (lf 7674737337554715590692) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10000375941) (lf 100061329932299) (lf 127556503666756) (lf 10000375941)) (node (lf 56628003282983) (lf 837764092583641132) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306155323595) (lf 126450683002952) (lf 130306155323595) (lf 130306155323595)) (node (lf 2105581) (lf 7969885229540465754124) (lf 2105581) (lf 2105581))) (node (node (lf 927828394321723526) (lf 125358956118027) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105564995944592) (lf 1035922480751755308) (lf 105564995944592) (lf 105564995944592)) (node (lf 47834326425623) (lf 134702523547656) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 7674539171474529533974) (lf 3277089) (lf 3277089))) (node (node (lf 12416458901) (lf 1116992773615976502) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844221098) (lf 837769592020877366) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1603336999258325028) (lf 7674512142180183867400) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 101166882226208) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 5771788328) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 1035940076964331578) (lf 5570617411) (lf 5570617411)) (node (lf 7449927727) (lf 7969885227341442498568) (lf 7449927727) (lf 7449927727)) (node (lf 105563585773579) (lf 882806693175001126) (lf 105563585773579) (lf 105563585773579)))) (node (node (node (lf 40134925950981) (lf 1116994970222805003) (lf 1071975470918910040) (lf 40134925950981)) (node (lf 162730472669192) (lf 8412535047308448284716) (lf 162730472669192) (lf 162730472669192)) (node (lf 5436465223) (lf 15034056790) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 1044923084412551188) (lf 3187075) (lf 3187075))) (node (node (lf 14027071633) (lf 126452897923174) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 119859250151476) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 1103496268653133856) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 936845489583292438) (lf 3309867) (lf 3309867))) (node (node (lf 10404224882845061103626) (lf 1035933477881299008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 69823350956091) (lf 100061330079798) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219110) (lf 5903651732698609958920) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 1044942876427452448) (lf 3359079) (lf 3359079))) (node (node (lf 106113677893777) (lf 864793387331960872) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311429) (lf 1026922978078392378) (lf 125907840311429) (lf 125907840311429)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 10470121598) (lf 7969930279830390702118) (lf 10470121598) (lf 10470121598))))) (node (node (node (node (lf 1204357) (lf 112161729118215) (lf 891817191635730494) (lf 1204357)) (node (lf 12013887651) (lf 14630322216) (lf 12013887651) (lf 12013887651)) (node (lf 126457663250566) (lf 1035933474257289280) (lf 126457663250566) (lf 126457663250566)) (node (lf 8523800663) (lf 7674566187574735667212) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887652990688889487364) (lf 14630838344) (lf 1044953873959813188) (lf 9887652990688889487364)) (node (lf 130304007577771) (lf 112161729347628) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 126458870415446) (lf 1712209) (lf 1712209)) (node (lf 3195149) (lf 855785094202769428) (lf 3195149) (lf 3195149))) (node (node (lf 3556941843) (lf 864785696924631084) (lf 3556941843) (lf 3556941843)) (node (lf 100617327796375) (lf 8456306740) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345490641) (lf 1103500669249847366) (lf 141302345490641) (lf 141302345490641)) (node (lf 3350935) (lf 8191246163922941165590) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186389) (lf 136354072854648) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015844192414) (lf 1117012566570106934) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076870068535266394278) (lf 101166882029576) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3449251) (lf 891809494249029668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 13690634251) (lf 999917876343980120) (lf 1409359877)) (node (lf 125905692565637) (lf 126458467762216) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1035933475868033088) (lf 1663051) (lf 1663051)) (node (lf 141303956299961) (lf 127555161128972) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 385055) (lf 126457528238091) (lf 385055) (lf 385055)) (node (lf 8707709974640019669132) (lf 123159933452332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1117018066946818148) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 1044943975133790228) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 125354795368500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 125359358771252) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 8191210137324945391642) (lf 3457353) (lf 3457353))) (node (node (lf 6375596059) (lf 112161729118248) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 8486367067296275890234) (lf 141300197630113) (lf 141300197630113)) (node (lf 130857723052202) (lf 127555697967112) (lf 130857723052202) (lf 130857723052202)) (node (lf 13691314187) (lf 7969930278730879074340) (lf 13691314187) (lf 13691314187)))) (node (node (node (lf 13221666949) (lf 1035927976698888203) (lf 999907981276201030) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 94563771777068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871693) (lf 126458467762248) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941693) (lf 8781587004781436207116) (lf 1941693) (lf 1941693))) (node (node (lf 5435957261) (lf 14630764551) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 100060390408244) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1103500665089097736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407))) (node (node (lf 14564139157) (lf 112162669559866) (lf 14564139157) (lf 14564139157)) (node (lf 855786745484361882) (lf 8486340043499488362550) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 130307766132933) (lf 8781316786604770230280) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408215) (lf 936845490254381088) (lf 3408215) (lf 3408215))) (node (node (lf 1297071879269629968) (lf 126450682724392) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14161584323) (lf 1035930175722405946) (lf 14161584323) (lf 14161584323)) (node (lf 16040911055) (lf 7969930263337716285448) (lf 16040911055) (lf 16040911055)) (node (lf 13691486347) (lf 972878685722574886) (lf 13691486347) (lf 13691486347)))) (node (node (node (lf 79791760605864921497911300) (lf 105562176667712) (lf 8191237178713918963774) (lf 79791760605864921497911300)) (node (lf 10994520702000933650442) (lf 918836590108164140) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989323) (lf 125358956970084) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 7674584206371291693076) (lf 3260675) (lf 3260675))) (node (node (lf 1543675923) (lf 10469408808) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1116994970222805044) (lf 30239992635415) (lf 30239992635415)) (node (lf 122060489179290) (lf 134705745002532) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457325) (lf 1071953478404653078) (lf 3457325) (lf 3457325))) (node (node (lf 120407194837147) (lf 10469687368) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956079) (lf 1116992771199664182) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108608643271) (lf 6125039683181291503624) (lf 128108608643271) (lf 128108608643271)) (node (lf 3260783) (lf 8191246169420499304480) (lf 3260783) (lf 3260783))) (node (node (lf 15100813457) (lf 123157785034792) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878448541828) (lf 112163071524928) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007219) (lf 7231790286609372577804) (lf 2007219) (lf 2007219)) (node (lf 9060286504) (lf 101166882308138) (lf 9060286504) (lf 9060286504)))))) (node (node (node (node (node (lf 286725) (lf 126453166161960) (lf 127555698245674) (lf 286725)) (node (lf 2885984291) (lf 105557948629032) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 1116998268757803072) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859763) (lf 8191020978444014092300) (lf 1859763) (lf 1859763))) (node (node (lf 106507) (lf 1035933476472012864) (lf 7969930293024530235454) (lf 106507)) (node (lf 837764100167843978) (lf 9150422824656682041388) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 136354475901048) (lf 14027448523) (lf 14027448523)) (node (lf 3449251) (lf 7305658332095684329492) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 13691486248) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 119859652853812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195727) (lf 16443572400) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473717) (lf 999900282413105174) (lf 3473717) (lf 3473717))) (node (node (lf 120409073901723) (lf 10470015048) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216672815) (lf 1026932877441138742) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805324288199) (lf 7674566185375712411656) (lf 135805324288199) (lf 135805324288199)) (node (lf 3441009) (lf 1044949473497317408) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335431) (lf 1035922479140667403) (lf 972885283463430212) (lf 1335431)) (node (lf 55528088969251) (lf 8456306728) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852103) (lf 1035947773948379200) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712130791) (lf 7305658327697637818380) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293049477) (lf 126450682888203) (lf 1044953874094030918) (lf 95118293049477)) (node (lf 103915728511141) (lf 1116987273641525292) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 126452293746774) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 1044939577087213588) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1026915283510263852) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 136353133035572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345441441) (lf 134705745477726) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522881) (lf 1044949472826228758) (lf 3522881) (lf 3522881))) (node (node (lf 846764701413228692) (lf 15033663614) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421881) (lf 8486529194683838267446) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638249700) (lf 936845488643768328) (lf 15638249700) (lf 15638249700)) (node (lf 3219847) (lf 882806693040783396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 126450682724363) (lf 972881985465417790) (lf 2483200005)) (node (lf 1026915284114751620) (lf 136354475212840) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 125358016593992) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835801273) (lf 999900281742016524) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302673) (lf 125353386082390) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1035951071141085228) (lf 4228243495) (lf 4228243495)) (node (lf 5973254165) (lf 9150621013826612281444) (lf 5973254165) (lf 5973254165)) (node (lf 3195163) (lf 8191291198819703324692) (lf 3195163) (lf 3195163))) (node (node (lf 10805764233) (lf 864791194482769974) (lf 10805764233) (lf 10805764233)) (node (lf 11584834533905444192282) (lf 1117018059967332404) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15504007363) (lf 6124985639985762959368) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 7674584212968361459744) (lf 3342667) (lf 3342667))) (node (node (lf 10805829783) (lf 1116987273641295912) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 123157785149498) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941677) (lf 7969849198544423469064) (lf 1941677) (lf 1941677)) (node (lf 10470121512) (lf 828755801064947750) (lf 10470121512) (lf 10470121512)))) (node (node (node (lf 319495) (lf 102259413696523) (lf 127556906319946) (lf 319495)) (node (lf 100066766635142) (lf 1116987273641361452) (lf 100066766635142) (lf 100066766635142)) (node (lf 1062963875027697860) (lf 15033417800) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1720444884563509310) (lf 7305586274501646270484) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805715085) (lf 136354475335800) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1026920777309929524) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 1103490770289606676) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408169) (lf 1044925283570057238) (lf 3408169) (lf 3408169))) (node (node (lf 828750302433935496) (lf 102265051398202) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559197) (lf 981890284097372214) (lf 12953559197) (lf 12953559197)) (node (lf 9003056068993060733092) (lf 7231799291609604079624) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342687) (lf 936849888300892192) (lf 3342687) (lf 3342687))) (node (node (lf 106113677910173) (lf 100060390408232) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161633475) (lf 119859250708538) (lf 14161633475) (lf 14161633475)) (node (lf 24696963152) (lf 8781623031379431981064) (lf 24696963152) (lf 24696963152)) (node (lf 15033663623) (lf 8191210143922015158310) (lf 15033663623) (lf 15033663623))))) (node (node (node (node (lf 548875) (lf 94561490010123) (lf 108864000622662) (lf 548875)) (node (lf 11208532131) (lf 123158187737128) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 123158994092096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 7674521151578461880332) (lf 2007269) (lf 2007269))) (node (node (lf 1155211) (lf 13690798087) (lf 7969885260326791331908) (lf 1155211)) (node (lf 164929764409380) (lf 864785692227010604) (lf 164929764409380) (lf 164929764409380)) (node (lf 13893198023) (lf 1117019165116268646) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 855780696156258324) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 125354795368488) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 105561572507700) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373598) (lf 16443572408) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359035) (lf 7969849206241004863510) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539944263818) (lf 126457528680550) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 123157516828726) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526567) (lf 792724803009429512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359091) (lf 1044957170078826528) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597579) (lf 94566456066059) (lf 972886382975057990) (lf 1597579)) (node (lf 29139809902597) (lf 136353133035560) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535120437257) (lf 1035951072483262528) (lf 44535120437257) (lf 44535120437257)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 6346382602072256233604) (lf 9060728904) (lf 8191327260602071187536) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 1026932876770050092) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 15034171518) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 8191237155624174780436) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 102265050841140) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 136347495612468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564909216) (lf 5682227753418909384712) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162439) (lf 7674566195271317061658) (lf 3162439) (lf 3162439))) (node (node (lf 1302559) (lf 1117019161895043174) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1116992771602710582) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040960227) (lf 855785093397463048) (lf 16040960227) (lf 16040960227)) (node (lf 3408255) (lf 7305766427282834440228) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10000343173) (lf 864791188308672523) (lf 936856486981271620) (lf 10000343173)) (node (lf 30239321546787) (lf 125352782102568) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698504387) (lf 14630436936) (lf 14698504387) (lf 14698504387)) (node (lf 9187586568371679461560) (lf 7674728317161321299980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1302663) (lf 136348502523990) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 9150611975841031946284) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775720983) (lf 1103463281693196296) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178785) (lf 1044953870738587668) (lf 3178785) (lf 3178785))) (node (node (lf 14563860617) (lf 123157517402166) (lf 14563860617) (lf 14563860617)) (node (lf 103916399583387) (lf 136347898544180) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 7231871362397781671968) (lf 3260753) (lf 3260753))) (node (node (lf 12819095707) (lf 105557411659816) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 119860459159610) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999)) (node (lf 100066028249142) (lf 972874287676063782) (lf 100066028249142) (lf 100066028249142)))) (node (node (node (lf 1368199) (lf 119859250151435) (lf 1071971072872398928) (lf 1368199)) (node (lf 22542605918217) (lf 819749695013699628) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027648652) (lf 1117019159478976584) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248821441) (lf 7305631310497920057364) (lf 17248821441) (lf 17248821441))) (node (node (lf 11879456905) (lf 125352782102539) (lf 11879456905) (lf 11879456905)) (node (lf 837769598262853778) (lf 864793387331960884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644833497) (lf 134705744887830) (lf 16644833497) (lf 16644833497)) (node (lf 3162411) (lf 855780696290476054) (lf 3162411) (lf 3162411))) (node (node (lf 972878685320429704) (lf 119859653607488) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356244535) (lf 9150449851752004452406) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365639) (lf 7969669054559328321544) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424613) (lf 7674701306558673305632) (lf 3424613) (lf 3424613))) (node (node (lf 10805813393) (lf 1026920777309929512) (lf 10805813393) (lf 10805813393)) (node (lf 6778593349) (lf 123157785591866) (lf 6778593349) (lf 6778593349)) (node (lf 811091) (lf 5903624713299868942348) (lf 811091) (lf 811091)) (node (lf 136349911810059) (lf 7674737338654227218470) (lf 136349911810059) (lf 136349911810059))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94562832187399) (lf 15570763952) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 105561572507688) (lf 11476983971) (lf 11476983971)) (node (lf 113263053914246) (lf 112163071967296) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121147479) (lf 792721504742932492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1155085) (lf 9060401224) (lf 1044949475913236548) (lf 1155085)) (node (lf 97318390292645) (lf 8486367059599694495788) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 136354072559702) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 936845489449074708) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 94568469397548) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669463) (lf 125351037042740) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025179345) (lf 1103500669115629636) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522875) (lf 1044942875756363798) (lf 3522875) (lf 3522875))) (node (node (lf 88521223397517) (lf 126454307012694) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583414) (lf 123159933534262) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407143297191) (lf 1044926382142177288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375481) (lf 101166882258980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7158066364012550996100) (lf 105557411659787) (lf 936859784979284042) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 126450683002920) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101460469257547055112) (lf 9150611986836148224064) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 25233924184) (lf 891809492638416908) (lf 25233924184) (lf 25233924184))) (node (node (lf 253969) (lf 15034056715) (lf 1044957173836922968) (lf 253969)) (node (lf 8707709976289488486564) (lf 1026915279752052780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 712787) (lf 1117019166055792742) (lf 712787) (lf 712787)) (node (lf 3227925) (lf 7674737328758622568468) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 10469687348) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 126458467762228) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 936849887898239002) (lf 3293511) (lf 3293511))) (node (node (lf 6375612447) (lf 837764092583575592) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 981890284365807674) (lf 106115288670369) (lf 106115288670369)) (node (lf 15235375275) (lf 936849886690279432) (lf 15235375275) (lf 15235375275)) (node (lf 10470088715) (lf 7969885242734605287460) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 11074117765) (lf 123157517230134) (lf 909835988728627270) (lf 11074117765)) (node (lf 56628540153895) (lf 864785690750517292) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 136347495612488) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105533) (lf 7969930265536739541004) (lf 2105533) (lf 2105533))) (node (node (lf 1187857) (lf 126458467762187) (lf 1187857) (lf 1187857)) (node (lf 12886352016) (lf 1116987274044571692) (lf 12886352016) (lf 12886352016)) (node (lf 52232641372183) (lf 1103489669972656136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326241) (lf 8191048005539336503318) (lf 3326241) (lf 3326241))) (node (node (lf 14563942549) (lf 100066028142646) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844221082) (lf 981886985562439734) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1603336999258325028) (lf 7969660047360073564168) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473749) (lf 855780696961564704) (lf 3473749) (lf 3473749))) (node (node (lf 14966841503) (lf 14630158376) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 1117004870257147962) (lf 6644359235) (lf 6644359235)) (node (lf 8523735119) (lf 8191246156226359771144) (lf 8523735119) (lf 8523735119)) (node (lf 10470088776) (lf 891813892429758502) (lf 10470088776) (lf 10470088776)))) (node (node (node (lf 40134926016521) (lf 102263037575179) (lf 127558248497246) (lf 40134926016521)) (node (lf 1400875) (lf 819749698637578284) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 126457528238166) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 8781370836397368541204) (lf 3195139) (lf 3195139))) (node (node (lf 14027202705) (lf 126452293746699) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 123157785034804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 134705744969760) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 972874286602321942) (lf 3375405) (lf 3375405))) (node (node (lf 1270031589404983306) (lf 1116998271174115392) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 35738356211759) (lf 119858981830710) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400238163494748198) (lf 792718205939564552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 8781532972581023940640) (lf 3408231) (lf 3408231))) (node (node (lf 123705863938193) (lf 102259413696552) (lf 123705863938193) (lf 123705863938193)) (node (lf 125358017388738) (lf 9150620990736868098106) (lf 125358017388738) (lf 125358017388738)) (node (lf 2023669) (lf 792714907673067532) (lf 2023669) (lf 2023669)) (node (lf 100064618266664) (lf 1044949473899970598) (lf 100064618266664) (lf 100064618266664))))) (node (node (node (node (lf 1335429) (lf 112161729118219) (lf 972881984928546878) (lf 1335429)) (node (lf 15235113123) (lf 15032975400) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 1116998268757917760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523800631) (lf 792723703766220812) (lf 8523800631) (lf 8523800631))) (node (node (lf 112709673787525) (lf 15033491528) (lf 7969930297422576746566) (lf 112709673787525)) (node (lf 103915460059301) (lf 94563771940908) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 136354475212886) (lf 5436465225) (lf 5436465225)) (node (lf 3244301) (lf 891813891221798932) (lf 3244301) (lf 3244301))) (node (node (lf 1243022085866012676) (lf 94568469561388) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105015642742935) (lf 14631403572) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 134705745281094) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 1044943975268007958) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186381) (lf 14631010430) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 119858982273078) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 855780695350951944) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473785) (lf 936845490522816548) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 9060401204) (lf 127557845778520) (lf 2483101701)) (node (lf 94569074278532) (lf 136354072559656) (lf 94569074278532) (lf 94569074278532)) (node (lf 181424653688842) (lf 1116998269160849472) (lf 181424653688842) (lf 181424653688842)) (node (lf 136905775456441) (lf 855785093665898508) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 647215) (lf 136353133035531) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 1026940573351444524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 125359358984292) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 8781541973183208931348) (lf 3277079) (lf 3277079))) (node (node (lf 10805764245) (lf 126454307012660) (lf 10805764245) (lf 10805764245)) (node (lf 1414164371814629418) (lf 126458870415412) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876195) (lf 8190984947447971807240) (lf 1876195) (lf 1876195)) (node (lf 3162443) (lf 7674737332057157451802) (lf 3162443) (lf 3162443))) (node (node (lf 4228112407) (lf 94563771711528) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 9150449853951027707962) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 129757540335786) (lf 1071957875511640072) (lf 129757540335786) (lf 129757540335786)) (node (lf 9060401163) (lf 1044949473765752868) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 127556637884486) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 119858310578220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323589) (lf 136354072559688) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753864851644) (lf 1044953870201716748) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2214731785) (lf 125359359058020) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 112162400288820) (lf 3557187619) (lf 3557187619)) (node (lf 103367511405016791359471638) (lf 134705744773128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211559) (lf 7674566193072293806102) (lf 3211559) (lf 3211559))) (node (node (lf 12416458889) (lf 119859250954298) (lf 12416458889) (lf 12416458889)) (node (lf 12953559227) (lf 9150422830154240180278) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132901) (lf 5682272789415183171592) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490135) (lf 972874287273410592) (lf 3490135) (lf 3490135))) (node (node (lf 158331889238032) (lf 136347495333928) (lf 158331889238032) (lf 158331889238032)) (node (lf 15235326147) (lf 102263037804602) (lf 15235326147) (lf 15235326147)) (node (lf 16040902862) (lf 8191291192222633558024) (lf 16040902862) (lf 16040902862)) (node (lf 10470088790) (lf 999900283486847014) (lf 10470088790) (lf 10470088790)))) (node (node (node (lf 9740205152082650513412) (lf 105558888153099) (lf 7674737351848366751806) (lf 9740205152082650513412)) (node (lf 102815948431523) (lf 981886984891351084) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 136354073247864) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 8191093040436098662420) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 100066027552808) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 102263037575220) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 134702523793446) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522861) (lf 882806692101259286) (lf 3522861) (lf 3522861))) (node (node (lf 102814874558611) (lf 14631010376) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956063) (lf 100064014434358) (lf 69823350956063) (lf 69823350956063)) (node (lf 128108608643239) (lf 792721504474497032) (lf 128108608643239) (lf 128108608643239)) (node (lf 3285391) (lf 1044943975939096608) (lf 3285391) (lf 3285391))) (node (node (lf 15101075617) (lf 1026922976333217832) (lf 15101075617) (lf 15101075617)) (node (lf 125358017388676) (lf 105558888218688) (lf 125358017388676) (lf 125358017388676)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651)) (node (lf 9328721960) (lf 891809494651682858) (lf 9328721960) (lf 9328721960)))))) (node (node (node (node (node (lf 548869) (lf 136347495235595) (lf 7674737340853250474026) (lf 548869)) (node (lf 2886000675) (lf 112163071459368) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 105561572573248) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 1044916486805815308) (lf 1728691) (lf 1728691))) (node (node (lf 221195) (lf 1035933474257109003) (lf 8191327250706466537534) (lf 221195)) (node (lf 1417261) (lf 837764097147093036) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 15034056830) (lf 14027448519) (lf 14027448519)) (node (lf 3482023) (lf 7674593213570546450452) (lf 3482023) (lf 3482023))) (node (node (lf 10403094675) (lf 10469687336) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 1026926274868150324) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195679) (lf 134703329247300) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 127555698081814) (lf 3522869) (lf 3522869))) (node (node (lf 120409073868947) (lf 14631403676) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 1035940076695896118) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805324288167) (lf 792723703497785352) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457393) (lf 8781587015776552484896) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597575) (lf 1116987274648551468) (lf 999906881227702340) (lf 1597575)) (node (lf 29140078370853) (lf 14631403560) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 1117012567241195584) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712130743) (lf 7453232280287582666764) (lf 16712130743) (lf 16712130743))) (node (node (lf 112710479093893) (lf 136348502523976) (lf 8781650087062056714310) (lf 112710479093893)) (node (lf 97318390243469) (lf 94566456295468) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751244) (lf 125359359737956) (lf 123159329751244) (lf 123159329751244)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 47830836371475) (lf 1116987276057837612) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 13691240500) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 134706148212846) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 8781587010278994346006) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 1035953269090599012) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421873) (lf 1026920779055136822) (lf 106115691421873) (lf 106115691421873)) (node (lf 136355080093924) (lf 972874285662797832) (lf 136355080093924) (lf 136355080093924)) (node (lf 3416479) (lf 891813892295540772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 136347495333899) (lf 999903583229689918) (lf 4630683653)) (node (lf 125355869642884) (lf 15033417768) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758980291) (lf 126457528238152) (lf 13758980291) (lf 13758980291)) (node (lf 9445854497302812360920) (lf 127555697999884) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1695889) (lf 125351037157387) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1117015864433901612) (lf 7449468967) (lf 7449468967)) (node (lf 565269) (lf 1117018060370149476) (lf 565269) (lf 565269)) (node (lf 3244315) (lf 1044949472692011028) (lf 3244315) (lf 3244315))) (node (node (lf 12416458903) (lf 100066027700278) (lf 12416458903) (lf 12416458903)) (node (lf 105016045559979) (lf 125352782102580) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007331) (lf 792714907404632072) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 1044925284241145888) (lf 3178833) (lf 3178833))) (node (node (lf 12819112095) (lf 94566456066088) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 1026922976333332538) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906676941) (lf 8191210127429340741640) (lf 15906676941) (lf 15906676941)) (node (lf 94568469331979) (lf 101166882275366) (lf 94568469331979) (lf 94568469331979)))) (node (node (node (lf 581639) (lf 112162668757003) (lf 972891881070067792) (lf 581639)) (node (lf 126455045701766) (lf 94566456131628) (lf 126455045701766) (lf 126455045701766)) (node (lf 936861435992506508) (lf 1035953265466703944) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1720444884026638398) (lf 7674521155976508391444) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11879456909) (lf 15033491582) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1035927976698888244) (lf 12282388627) (lf 12282388627)) (node (lf 8120901705) (lf 134705744871444) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 792724803948953622) (lf 3424553) (lf 3424553))) (node (node (lf 972865490509791368) (lf 105563585839168) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12684992669) (lf 1008911881861595190) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 7305586267904576503816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 999900283084193824) (lf 3514795) (lf 3514795))) (node (node (lf 123705863954589) (lf 112162400288808) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235375299) (lf 1026943872825851962) (lf 15235375299) (lf 15235375299)) (node (lf 3014736) (lf 1044957168468213768) (lf 3014736) (lf 3014736)) (node (lf 125354795368459) (lf 1044939578295173158) (lf 125354795368459) (lf 125354795368459))))) (node (node (node (node (lf 286739) (lf 819749693805658123) (lf 114361558761552) (lf 286739)) (node (lf 11476967587) (lf 1026926274868150312) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1026932878112227392) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023543) (lf 1044917586317459468) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 13691314248) (lf 1044943978355015748) (lf 1269899)) (node (lf 164929764409356) (lf 981890283426283564) (lf 164929764409356) (lf 164929764409356)) (node (lf 14966972619) (lf 126457528434790) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 882802293920530452) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 126454307012648) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 13690798132) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 1103490773108179006) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391803) (lf 8191210135125922136086) (lf 3391803) (lf 3391803))) (node (node (lf 8043618171440365453450) (lf 136353133330552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372703) (lf 1035927976699150390) (lf 106115691372703) (lf 106115691372703)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391859) (lf 792724804888477732) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335443) (lf 100059182432267) (lf 999907980739330118) (lf 1335443)) (node (lf 55528894308389) (lf 13691240488) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166948361) (lf 1117015865776078912) (lf 48933166948361) (lf 48933166948361)) (node (lf 206716307161176) (lf 101166882062348) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7526974222789667537028) (lf 8456306699) (lf 1044953874765119568) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 1035940076024807468) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751184) (lf 1035953273251348580) (lf 123159329751184) (lf 123159329751184)) (node (lf 3326223) (lf 1044942875622146068) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044238822162438) (lf 105563585773620) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 8456421428) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564843680) (lf 6272523563778688778248) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211591) (lf 828753601236353050) (lf 3211591) (lf 3211591))) (node (node (lf 2214846491) (lf 126454307209318) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 864793387868880954) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906463915) (lf 882806691161735176) (lf 15906463915) (lf 15906463915)) (node (lf 3441023) (lf 1044939578160955428) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074084997) (lf 100064618414134) (lf 972885284000301124) (lf 11074084997)) (node (lf 56627600613411) (lf 1117019159478976552) (lf 56627600613411) (lf 56627600613411)) (node (lf 8043708269824413548682) (lf 15033090120) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445854496202495295672) (lf 8781532961585907662860) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1695879) (lf 9060728918) (lf 1695879) (lf 1695879)) (node (lf 12886352044) (lf 1026915281496997932) (lf 12886352044) (lf 12886352044)) (node (lf 48934106488855) (lf 1103464381204840456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211553) (lf 1044957169273520148) (lf 3211553) (lf 3211553))) (node (node (lf 14564139159) (lf 1026920781068402742) (lf 14564139159) (lf 14564139159)) (node (lf 105015911211163) (lf 837769591081353270) (lf 105015911211163) (lf 105015911211163)) (node (lf 195719848542276) (lf 7305577260705321746440) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 7305658338692754096160) (lf 3342673) (lf 3342673))) (node (node (lf 14966579355) (lf 4832264232) (lf 14966579355) (lf 14966579355)) (node (lf 6644342851) (lf 123158994042938) (lf 6644342851) (lf 6644342851)) (node (lf 8523735143) (lf 1044942874816839688) (lf 8523735143) (lf 8523735143)) (node (lf 102265050841099) (lf 127555161341990) (lf 102265050841099) (lf 102265050841099)))) (node (node (node (lf 1630343) (lf 1026922976333217803) (lf 999917876880851032) (lf 1630343)) (node (lf 162730472685604) (lf 918834391084875820) (lf 162730472685604) (lf 162730472685604)) (node (lf 1695823) (lf 126452293746760) (lf 1695823) (lf 1695823)) (node (lf 141303889002688) (lf 7674566191972782178324) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14026940553) (lf 1117019160485757030) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 102259413696564) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 1103489671583268896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 882802294054748182) (lf 3195179) (lf 3195179))) (node (node (lf 972878685320413320) (lf 123158188490816) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244527) (lf 864791192469504054) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 8191029983444245594120) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 7305793446681575456800) (lf 3457381) (lf 3457381))) (node (node (lf 12953329821) (lf 1035927976698888232) (lf 12953329821) (lf 12953329821)) (node (lf 11953940559313576148996) (lf 8486529196882861523002) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059)) (node (lf 10470014983) (lf 7969885243834116915238) (lf 10470014983) (lf 10470014983))))) (node (node (node (node (lf 1106053) (lf 94567060275244) (lf 130854233178222) (lf 1106053)) (node (lf 12013854883) (lf 13690798120) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 123158187917376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 828750301761896460) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652990688889487364) (lf 5771952139) (lf 8781587035567761784900) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 9150449846254446313516) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040845519) (lf 14630764630) (lf 16040845519) (lf 16040845519)) (node (lf 3326217) (lf 972874286468104212) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 819749700650844204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 126450682888244) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490649) (lf 134705745264708) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244351) (lf 7674737329858134196246) (lf 3244351) (lf 3244351))) (node (node (lf 103914654638235) (lf 15034171548) (lf 103914654638235) (lf 103914654638235)) (node (lf 105565935583390) (lf 1026940574022533174) (lf 105565935583390) (lf 105565935583390)) (node (lf 135805189808295) (lf 792727002032717832) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408249) (lf 855780697230000164) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1089541) (lf 105562444922932) (lf 972891880533196880) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 15034171432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101460473106039095304) (lf 1026926276613275712) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 141303956300009) (lf 972874285931233292) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 385041) (lf 125358016880740) (lf 1071984269159415896) (lf 385041)) (node (lf 8707655931444491223180) (lf 1035922479141011500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 680003) (lf 126458467958886) (lf 680003) (lf 680003)) (node (lf 3162391) (lf 7969885233938512265236) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 14631010356) (lf 12282224791) (lf 12282224791)) (node (lf 136352328261814) (lf 136354072559668) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806307) (lf 7305541231908302716936) (lf 6778806307) (lf 6778806307)) (node (lf 3342663) (lf 999900282681540634) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 864785690750451752) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 1008911882130030650) (lf 141300197695665) (lf 141300197695665)) (node (lf 130857723248842) (lf 972878683709308936) (lf 130857723248842) (lf 130857723248842)) (node (lf 100064618266635) (lf 1044943976207532068) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 13221601413) (lf 1026920777309929479) (lf 936857586492899398) (lf 13221601413)) (node (lf 30239724199971) (lf 94562832252972) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886871749) (lf 8456421448) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007277) (lf 8191291194421656813580) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 136354072559627) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 837769590141796404) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 1103490769484300296) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195173) (lf 1044919786011836438) (lf 3195173) (lf 3195173))) (node (node (lf 12416360585) (lf 864793393506025530) (lf 12416360585) (lf 12416360585)) (node (lf 855787295844155546) (lf 1008908583326662710) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 195719848296484) (lf 8191020976244990836744) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490133) (lf 882802294725836832) (lf 3490133) (lf 3490133))) (node (node (lf 8191210140627843104918) (lf 15032811560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 112162669314106) (lf 13356277955) (lf 13356277955)) (node (lf 8523735087) (lf 1044943974328483848) (lf 8523735087) (lf 8523735087)) (node (lf 13691486343) (lf 909828290939273254) (lf 13691486343) (lf 13691486343)))) (node (node (node (lf 9740061023700435124228) (lf 105562176553024) (lf 7305793463174249873470) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 7084387488397454164012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 13691240534) (lf 7449747535) (lf 7449747535)) (node (lf 3227907) (lf 792723704303091732) (lf 3227907) (lf 3227907))) (node (node (lf 7674638256168252833928) (lf 136347898544139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347742228) (lf 1026922976333217844) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489244874) (lf 1103489671851704356) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391789) (lf 999895884366594070) (lf 3391789) (lf 3391789))) (node (node (lf 10404224882845061103626) (lf 105563586281536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211743) (lf 1026920777310076982) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012120989734) (lf 7305604282303086018568) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3424615) (lf 7674737335355692335136) (lf 3424615) (lf 3424615))) (node (node (lf 123708011454621) (lf 112162668757032) (lf 123708011454621) (lf 123708011454621)) (node (lf 112163408068740) (lf 1035930177333149754) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267)) (node (lf 105557411561483) (lf 8191327237512327004198) (lf 105557411561483) (lf 105557411561483))))) (node (node (node (node (lf 1597573) (lf 94563771711499) (lf 127556100948030) (lf 1597573)) (node (lf 8338730055520019054755) (lf 125351037042728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 105561572687936) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798679) (lf 7674584201973245181964) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 125353386082376) (lf 8191291226307494019142) (lf 95118293082253)) (node (lf 95119232770189) (lf 119858310742060) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416017) (lf 15033417814) (lf 5436416017) (lf 5436416017)) (node (lf 3260685) (lf 936849887495585812) (lf 3260685) (lf 3260685))) (node (node (lf 10537312403) (lf 112161730035756) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 15034056756) (lf 135802505322663) (lf 135802505322663)) (node (lf 141302345490593) (lf 134705745313866) (lf 141302345490593) (lf 141302345490593)) (node (lf 3408193) (lf 8781541974282720559126) (lf 3408193) (lf 3408193))) (node (node (lf 88521223348365) (lf 125359359230052) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475369022) (lf 1026943872557416502) (lf 21475369022) (lf 21475369022)) (node (lf 9076870067985174806694) (lf 882802293115224072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 972874287541846052) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 14630158347) (lf 1071975470382039128) (lf 4630585349)) (node (lf 125355869642914) (lf 14630764584) (lf 125355869642914) (lf 125355869642914)) (node (lf 1486230763019452426) (lf 13690912840) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 136905775325369) (lf 891813890684928012) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81605370723245044590002182) (lf 14630838358) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1117012565899018284) (lf 3154468903) (lf 3154468903)) (node (lf 119860928987282) (lf 1117019166458445926) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293463) (lf 8191264177221939052564) (lf 3293463) (lf 3293463))) (node (node (lf 10134659209) (lf 136349911810100) (lf 10134659209) (lf 10134659209)) (node (lf 1414164371814629402) (lf 136354475212852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 7969885237237047148570) (lf 3195211) (lf 3195211))) (node (node (lf 6375596055) (lf 119858310512680) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 112162668871738) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857051963562) (lf 7231979435594699227144) (lf 130857051963562) (lf 130857051963562)) (node (lf 126452897726475) (lf 8191327236412815376420) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1071965575314260038) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 123156845461548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 14630764616) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438225983) (lf 1044957168736649228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5435957257) (lf 125359358771211) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 100061329932340) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 1103463281961631756) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 1044923084546768918) (lf 3227943) (lf 3227943))) (node (node (lf 14563942537) (lf 123157785837626) (lf 14563942537) (lf 14563942537)) (node (lf 12685107373) (lf 864791188845625398) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 5903633718300100444168) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277145) (lf 127555161292832) (lf 3277145) (lf 3277145))) (node (node (lf 1297071879269629968) (lf 8456142888) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624729795) (lf 123159933567034) (lf 13624729795) (lf 13624729795)) (node (lf 24696963152) (lf 1044949471886704648) (lf 24696963152) (lf 24696963152)) (node (lf 10469687307) (lf 127555698212902) (lf 10469687307) (lf 10469687307)))) (node (node (node (lf 9740205152083120300038) (lf 119859652853771) (lf 7969885257028256448574) (lf 9740205152083120300038)) (node (lf 11611234467) (lf 1008908582655574060) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 14631403646) (lf 6375989319) (lf 6375989319)) (node (lf 3293443) (lf 1044925283435839508) (lf 3293443) (lf 3293443))) (node (node (lf 3422724115) (lf 102265050841128) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 105557948629044) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 1103490771497566246) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 891813891356016662) (lf 3375413) (lf 3375413))) (node (node (lf 120407060603027) (lf 125354795368520) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148527) (lf 112162400550966) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726957799) (lf 828750301493461000) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309935) (lf 8781541979780278698016) (lf 3309935) (lf 3309935))) (node (node (lf 123708011454609) (lf 1035930175722176552) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 119859652919360) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635)) (node (lf 9060401192) (lf 972874287944499242) (lf 9060401192) (lf 9060401192)))))))
set_option maxRecDepth 524288 in
private def p36582 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee07682d4a47303c41685237841a090a91ac20d04811aae06280c70a2502fe35580be8677019419d523381ea121c069523181ea1a0624480d281371a0404d522f92860de44ab46a983de0f1a33cc061017e018413286a905f219e2916c0d301ce03c40d5522b8e5a1a32339c061011619cc90552298f161c9c39283a2a44f1b143975225a38e077a911c3d1087d4886397873f8f4a1cfa90fc09101a5480e03092028e63018490f46b7817e1adc09646a5817e1a9435487a30f261a34398921f80f2001c205521d81ce486e03680d2a43310b425052118372021c9085217818e0b4290ac4890a2a143a909c2fd0dc5484608182fd2349483e06382d4a41711c403083d124154836030920b884e1032904c09301a5481e07280d2a40b148c2575203800e01e2357c6af017d4806030812ca3ff031416851fd8d221d2a8fdc6a5017d47e6123825c8f1f1e9c3c785f2a3ef0dcc4f051f587ae0fda8c4c06104da00f403b516b873a0b52371c06123121d8c371825b001e00148b5518980c21a5435f9188870f197c1c347198efa1c628f9c39d23e30a1c166433b820606dc044833b05fa05cc8ec917f0d8d45c600a80bf22e219d2379c7630de51cae3c9872aa3df090c8f6c20f05711cde38d8736a3d70ea416a51e9a366450c8d746818d0202fa8f3c055053e4796107823c8d4f1a9c05f50ed817e128487686a4a3c746e41d151e18d76076a8efc20d22f1477602c91a8a3b71a4434e51d9820604aa13bc33b04ed475e0e68396a3ab022413b51d3a366474613786e90f391c063d38700a39f0dcc1cf51cd81ce0b528e5c7ad0e1f1e9c38751c980c203740d881db0256471e8bf86d08de31df437851c5818a0b528e1d1b323830b6c8a251b581ce46d28dfc74f0e361a8a20ac06f090e0f5c20a46a18de61d8c35051bd81e20b528cbc08d01ce0a9c8cb51bb83fa14c28dcc7990e4146de3d091b2a36b0a9c16847578e0a1ba63c486e88d131a243ab51b38c2218c23ccc79b0f311ab635680bea3630cbc1e047538f4e1d4a89cc2db05e51c361cf91390e1946be16d82f0a35b07341cd514785c20e0419f47a98f561ea48a351ab8916034a8d4c20d04791bbe13c80bf22e21bba376c7a30dd9469e3c986de8d771b44348c7930d2119e633c86baa34b018c05f86b70265468e3d5870ca34303441cd519f85e246768a186308e031c04178469b8f4a1a6a8cdd0c10ed146662a891658be645943b4519780aa02b28c6c08900ca081c8c682790dba46563d286ee8db707dc1e3468380ca4632340c6a50f461a62339c737017e1a0c35742318db61b8c33986810d1a1cd411851938d5202fa118c23100f5464605f840d0d52463e3c98730a31b081c12e518b87a2135420946bb8d7604aa8c4c077000604aa8c3c04f21e546160499183890a034a8c0c6b7017d19f633e80bea2ff1e4c35d46b78d761e4c354467d8cfa1aaa118c007081908b63d186b6845308a4118822d14c145f6031803d01ba45ee03b9161817e4584346517980da0c2c13246bd8efa1b2233ec67d0d7a04aa8b3d1670db545de0db812aa2eb1e8c36d46c58f4a1b128b9c48f0a251cb63d1872ca2e31e94353516f875a0e5a3a1c6c90efa1d0a8b6c6cd03b90636047818c8dc31af43be86e0a2d704ac03b91698d6e459e3d1868c8d671e9435951658f561e328b1c6810dc5091e37180bf0d021ab211fc23f003a091a0c8c08f021a06428b0c7a30d49457e036820d04c9457630c86630f621e1e2f086878d0e1e1a8adc62f0d0b1e6434287850bc14566308868b0cc5455e03783d70831455600f80330479454e02890e2a2a3023c0c850c38c22430a8a7c4930a5144c6898870ca29b085c10c8608a2430d9489046898d121e7a8a5d1370d171a2c3d45149814211b28a3c6110cc944b6896870ca28b0bcc8a1c79722831e9c380513f8f321a14390839e8eb31d64345c68b0f2a18ca89ec61f080e136289dc6270c1619ac198864aa20b441401a51398d161c7289bc61d0cc944d638e87098f561c22381c70307421a1439051338f5244c63d586fea25f0b6412a8300a25b1eac3ca512b83ee14c2894c751224f1eac3ac51258f361c0a891c0a103ea069a890c1f30142069a88fc5f721ad44762e1844908c912c633085df0f521eac3c044a7894e031c258511b8c3a0de41805119803600c41fb51178422083c1ac5115841e0a7414250eb87be43aa327c6690c9d444e1af8358a2230d8c32e510f80de1052886c73322171df435e4417882e44262bd85850c11441e06580cf0069441610882130c11440e037848d0829440624b80d2a1ff072428550fd8c4a193287dc031024543e628e90f7891212ba87ac06901da0202879c069010143c607890ef876a0b52876c7a30e8d43ae049848d089d149e293865ca1d3146c32e50e78cda1972870c09307b24382872c4870a1b01bc1eb84168a1314340688508a1c701a40778080a1c31144242844ea1bf121c20a50dd8b9617e486dc3670cb943662fc90d786ca197286ac2150509434e31885510f2e1dae3d3876aa1a317e4867c5cb0cb9433630385ff0396073419350cb814e195432984a503ea11b4864c05b0355431e085811503494316308859f0b9a430e31886630f2a43063d587a8a17f04540c550bd8c2e18ca85dc2e106da0cf285cc25504dd) (ReplayFast.packedGroup 6 0x221a984c08701124c22998c1f707814cbe22484f6a65b060427c532b8a8200d2994c8f5264f184431953258c1a495a708c53d0156195432982810b7a0aec7088447047608e40be8034a647150429f8034a64317f42b3531f86be197298ec6150c664c6e8dc83a0a63307d40f380d2a62f02140448367051e209298ac28f0df61c4a989c36b07414c4614085b8a61f056c0d2530d86c221c2985c28106a54c26422930785b60d0a1a2c2e107020d128d6c34f2359481e0469206a60b006c11e530383b64a5c04b4f3b80ae02ba76ac05904853b4676881b726053b4676a8ed1037e3cea76ac1bd0372070476a5303837606e478753018d361cba97fc40d245601ea97ec2c91c611a060e480f30d0104ce03184d50f22443409952fb8082018c06c80970f1a4be61168698a5ef183412152f58a8616da979c03f08461034978d22b00f14bbe976902d085e4082976c42308524092965c04525954bae02580aea5d3072c0868188a5cf172c23552e589e242fa971c097252e0772970c0ed25bf014487952dd837a0bf409552db81b6010c04b528f8b824a3a0c6c189031a045427b52d981ea0b42929c54b24a5164624485108b1700c4084810b083a162c2c88608a5af0f8c1f08608a5ab0ea496452d387ba0fda968c2d5259f0eec1d9865ca59b121c20e525f855a497a8b3c3a705a5096e101918922ce096a965c22702394b2607a82d4a58f0a1c16752c580d6074406952c387621972960c039085a4afe03c91dba3b6026295ec5c30b794aee89a839ea2db08b48b652b98a7a1582957c39707320d8495752b7875a46f295ac2c323254ace1d682d4a5630ab432e52af85c60d62956c38d01a54aae0ea9230a553075488052a78bba4a962a185bca5470f2c20552a18b8a0aea94fc10502754a76018910ea537077494cc099252f1a6c367529587ba0fe2949c4970bb94a46249841ca51f14f42de528da3fa128235dc6bb03b94a2e1eb92898926443a943c6c302e947e6348917f23f201e28fdc03901ae47ea942c2db06794a0e01c8076a5030fe42e384688d631ac4366811d03b649fe178927da28249ee38f839ea4f3160420e52778abe483293ac12d0dc20982195c0e5065549ce2af92718c8a16aa937c4fd0a250ac615882af0cb949b62b585a887570eac32e526b87ae443a8e3c4cd03ba471c096526989aa04ca933c73d22d9499628a84aea22f445c11e526387961032930c3390725497e23080b0a4bb171415a42b7892a034a159c2b70cb60aca925d1a70e95490e2e1865ca467157c1fc45f38eba17ca911c103035e1a7434c869f22fe1b0c369812b02ee076c17c8339073a0e4a90cc55f047d4846074845f016148361eb83f8a403171415c51fb812e1a8413c51f989c204b28c6c72507410f761ee83db0c11462e02a82b108c602c28bec1bb0e7943ee03b916922ed0cae257924b09550c8e1918601065519e603686788f57007c87d409b810a026a3d3c06523f1105e03784168ce711e4339423180ce08c23d2c1b122f909de04482768f47037c90c479b8116488a3c9c2c524211e4623d918a8f1b06c4921408180de02023c4c06f24651dfe0d892008efb11cc9064779857e46323bbc059047901ee030807a80ef018403b407d80c201f203cc06100f101fe030807e84b7019412d4279811209e20bac08702e905de0438176881f019c207440d80ce103204bc085012d102e033840a8827019c209441180ce104212fc06504bd0986032826084bb019412e413380c604ca096c063025904be031812e8263018c098412b80c604aa21ec08b08790266042809884f7022413d443f811610fa3b6c79b0eed1ce63cd87388e171e6c38546e78f361b9a3b3c79b0ed91bde3d386f68cef1e4c33b46b58f261ad239ec7a323f519c63d186708e4f1e8c39e47258e4e1c9238ac7270e291c1e39387068dfb1c9c37e46eb8e4e1baa3aec7670eb91dce3c487788e771e2439d476f8f121dba33fc7ab0cfd1d963d587728e371c6c3b2474f8e361d3a3b1c7630efd1b663b186d88ebf1df43af46d38efa1b4a33ac7a50ce91b5e3d286d68be71e442f9467f8f1a17ca00ac67f002919ee33d80148cef19dc00a46758cea0052338c6710029478606e806123c145de081806322ed05ce0d781728c9f182c32750fd8c1643f288ac0912229437e03790dea1f303cc87c444f8126113a059c08d016502c604680b08ac718342b1426580da0992134c06d04d1099e036826684d701b4135428581220a1286ac09121a9191e3058646827701ac09d40af811a02ba056c08d0159158630685608ad318342b445658c1a15922b3c60d0acd192630586488c9b182c326464b8c16192a85fc08f217d062e047818a8313023c0c4418f811e063a20cc06f0831106e037841aa2070f7c881525b809e43d292cc0ef230d495e2e3865ca3c3478403b5255850e08f20b9c08701fa05ca929c5490069494622f84aaa49f19bc32e524d8e0a1bee3c486faa497118429351d98cda0d8c86746f18372489437847178b961192378c1b900ca0bf48ec441d80de107236fc51903921442364c6f10d910f1636f87930e2d0ef61e2865507791d1638d8744a4931a64361c7a30d85091e1238260a48b008c9225247891611a2922c02f04c9490e07d812aa48303b491fc32f05a948f604781cf2461)) (q (ReplayFast.packedGroup 6 0x2302a18c26d1b4d503e3b490ada7560bc2809c36b065923ce42a825511c122168098335110a23cc84fd0ad259240ea479c06b11e63c8c84f806b25923bda84fc3352025411e42a88e104aa200a479d013066a01bc47984cf213e01bc7f2d2c9205d23ce80980cd1fca411c19a8333073223cc4285047a0260cd403588cf2026033443d904706660e6442883791e1d411e43d90131fca20f619987ff10a220f413682fd05f649fa7f2c8cf019a01b419a833310f60e6442883791fc9404e4428dc700d601bc036906f20d2416c7828fdd099e404c31286271192214412a87fea027192c33592c92025371e06780cd0a2123ce03580691ade0bf46e348859082191406780cd0a22503a420c0cd110a0cd41998803073221544738069110221041bc9430910b50d442a943b286a03340678511286e50e41cc9047110a23cc20388c091e722b41bc8876910b22141bc88f2a87701bc03686250a861672a1cc0cd019e1444a1b86490c4a230444e840711c150de037905aa86b0334036806b0646189c194864905c60e5aa19c5cf0cc150c616c861d226e1eb43d791410e160bc41808dc984da3722a17c39d284550b61bc913728570e7ca14c7250f65509e00b80250b8e172c12248f186ce23c2a12c1810349508e06182d4a84301b40348ddf1fea09b47de541f80da3f1aa0ec26d1f29506e037806d080e3fc2a0cc06f00da505e29d859ca82b01bc0348db104da3e9aa09c06f2019504600b80250485503e834940d819e030c257539b8cb24e6aa05c01d04c91cc63498733084e1cc2118c23104b95026089810903494fde1af8354a493036c0dd809924924fdaa03c3cb0842102aa02c203058e0972a01d1070839500624a841ca7ff16249c453fd85360b429fdc45927f30f6422753f781fa05d2278c4f122a14fd68a68264a7e702b49f8c3610cb94fbe03181bf0d590396072819501590f9e1f38608a7db030c06083d900b600d29f5c2bf04c14fa607190f2a6374c6c31a47e983361fa20ffc1ff094a14ba9f3c367034e06ac0839150a2970d748a553e580d601a40fe8166a7c701b4133802b01a54f863cb876b0a9d4f7e1ae865ca22319b488842f5a7be1dbc2a885e90bde18c48a182f4a7bf1c143ce82f527bb17ac31853db8f06179a9ecd115251d4f5e224846a90b7158c2b0805d10b54f56329844308d14f4e1b385cb01560ae29e8c22b05254f3e1bc83a0a79b015c05952a58126024495253cb8ed64f263c185e0a78f363c7e984231fa94f163b886eb04dd4f0e1108550a5031d9c3c246498cd61922233d28108cd4f061158556a77f024c04784faa77b13ac32553bba182198a9dac09301224a3c046802d0032170c9da53b98bba16fa9dbc5cd0cc54ed61fc846aa7670bcc9d8c7070f4218ca9d7c60d0b9219729d6c08d01220ae415985c927314eae3b78704a7530b6417953a386ca023404793a2a33f0b648cf539f8702430a718c2891c611f6e9cf80930122032c3ed85c3274f4a9c2dd53a581960324049808f0a2213ea9d1c1f7034d4e862d08242a73f0d94046808f03de069a9cec019005608f22bcc5790c114e6e97b82baa73300640158242a72f12bc234539583de0f029c9c1f1034d4e4606082d0a71f0854133538da2d204aa9c5c057016117b62f485ed09b1087610d821d0c114e261068266a70f22941b380aea70b01941018670a707040c35b5381811611ec39e537f81ce0a64058537d839a0d3c0c4537b8c32198a9bcc3b5059d4dde07893758392034a9b9c49508354dc624384aaa6df0a549b6c20f05094dae7b1900d2086071c1d683928f531ea43ca48b7911e0fb445b53698d0e1e72978d2f108154d9e07980e51c014d9601c80988d43081c04b86a123a94d8e0db810302ed4d8606f84710d6d4d7e06f9188a6bb170c2dc535b81f6040c6f5535987ae015c23180b126af17241fd53558cea1a3a35bc0630d6d4d4e02e93518abe090a9a7c05d00694d362a2934b8c5218229a4c2cb06c6172c05182b8a68f031c1339345803a43ca994c1cb021a04ea2aac48d0aa946060d8918102614c5e0e6834f07254c361a78284a613039c0585199a24a1c828a5c38b05c60d4a47ac381229523c605581aa91ab23541e348e98b9e178246ad2ab0a611da629a85508ecb15cc3b28768917714d48cc487189d614b2422c66b0cb91fa608381888f7f1fa43df88f1108a182c43888d50cb921c62e188ba908b021c0448361108a21c416d83430e261bec98b48e3866a192a46ac66911c515561ef841c87fb17bc2aa43f587ea007c1fe48cb8d0e179a452c0e90161221e02b845910b70f641fb48258c8e17f42b147bf8f7e1e5c99447bf91c622ec3df88e90b862354224882507da2292412c7bf11d223d4308808711aa232c271862f0f2a4304387876b0112153c29985ef0fd216dc1a185cd10e2216c33147bfa6521e5c37b870f11c622ec2e0860d0f7e19743f4930926191efe47a8087011219b44439343104a1efc4388e1186e60d023dfc7bf0106021c04280891c221fa29a1c08501120a3a9a0c0ab030206a299fc6110a7a112427b85b70b9a4cf627f8660a6770b641bc8302a673180c2b1856100ba0f6c1fb5329a652138c46553378e22449489c53358502444a999c53d0b6d216e1b588f506c206041aa85fb05c6197442d866d06f2) (q (ReplayFast.packedGroup 6 0x134c12380690d12366428a8dda9b331a2412380691b32376e0ad8db89b33091c26986891bb6030c03680690a32145c765841f02b6363c6698daf1afe3c1432e8fbf057e0b146cc8dad1b360a5c8b34fbf883e01a46d7884101c201ac6b181b108e6030c02f873d0d9a077c1ce941a9ecf030c1684ecb8d1201a476582469e6b060417183549d97056c6da4ddb8d12091c037806902b636c2344c4d3048e376c3444453819e030c22984aa9bb7108c21683e900de3b2c28a8dda9d9701bc0ad945a8d13134c123806f00da01ac02f8027002e1a2428a85190a2e3b2c06e815b1ece0fe4782860d0cba51547dd90571e023cd47ec8087020641aca088fa9007a080c8c4868d045a19c4200877e9f770374037806d00d6109c77f905d1faa06c4a088e891f4d3d9e7fb904c9e6f4ec489c4f05804e005c1fc85c707ed3b2e037815b1d8b3d942138f629d733dbc2138f708d131a240ad81551ecd1a2603786891bb7056c82d4689884e376c29086889d0f41ec96a90268d131a240ad90509c8b12ac2e385aa8d130374036806b00be009c00b83f907ee18342e3845108be19740ad94551e6e3f7478290631c8a040c0db86889bb7056c8344dcda09a145482844d3a886134a401c26d1f51134e40185ed11ca033c061806909ce3a1c2698dcd083e376a269c5ed11ca139c0348e8700d635b440183e90c6a1e5c3a984c909a62302743c5ed11ca139c40180cf0186109c7439465019e030c0369411095e3fcc738ce711f753a1e2118427019e030c2579092900717b447280cf018601bc034880309ce510c6e9908d085a519a401c2471d0e126c2f688e500de01a401284e710063ae4756480380de01b40ad8fd520ba5044a0a88029d0f091c06780c3095e01bc0368069004a415c7f68dd102b63a1a75fc2fd20f93ae66e98e8791de51a47388e869d5b01bc0368fef28723fb2743cfb508623eca477d0a108624292123c24700de23bc75a8e8700de01a46a78ebb216a01b474294111ce239e2743c24700de01a46a788ef1d6a3aec2188eb701be42d475c806b1cca01b474285191cda06c4a088e891cf139ee85a8d57804e005c1fb48ef80d201bc1238eb900d6355ca064247819e030c1238427085223bc7668ec724ca3b3a477c24711de503421184271d523a1ca088e7a9d0f01b47438e7184da200a477c247084610a4213806d00d623bc7388e671d0e3aa476185191cde03740d894111cf63a2635d91889cfb1b4c0ee4e7180d601a46abc5150a3a059a477c06d1d963b147448ead0a4639c406e88c908a23afc23c83d1087e1d04a088691231239f2464c0cf018612aa344c47928a11566034806d1a8a030c1628d4b23d6351a1eac20b041219fa1e9c56f058e464c8c7841300220f541e991a505fe0bec317867f0f290a8e6aa84251aa5091e0348d5700d634fc6a482471a8205846aa8425099e354c28e88c0848f01a40368d451aae01ac69f8ccd1a9201bc02f8027002e07640d8816709be510c28a851709d6354c85a88e108e6107c07083f928223efc2ac8d430cba080c1518d5b0ade0b1c344859f0c5250d46a582fd0f6e091a151c069199a01ac0ec81670a2e14546a990b511c23efc32e8027002e0fe42ac83f701c2107c23984eb09be34fc6a480cf0186008c01288c9080e1a24a1f84bf09de11a495382a327e60a12464c5cd00d201b46a2806b1a7e017c3de88cd288e430c467468991de232426984d709921a24317543f80d23334061857f0c1250fc19782d51a8d51d6399918f2216464c004812c9bb712bc6ed54738a76158aa38c5ab0b5214ec2b3546f818616ac2e482d0a8db14d42a7546b858a484aa34c55f1da9519e257909ca8cb12bc8575463895e3b1aa30d14105ed338e01380170c1a0fe4671545fa0e210a482e545da0a6108c82e545ba0ae5166211904ca83f5074a0f5457801a104aa2ac023002e066c09154118abe5042a29c55f054e0902a28c0850072026434e86990d2245fc39e807704a204aaa27c22d025551363088660a89711242db544985560b32a23c2fd058a4602a22c5cb015611b2a21c5ed09d951060db9382a87f008c01282ed06ba0cdaa1ac0cd074a0e62a12c7010f2d470611791ae91e7470431a4885846a155a420c069010a022c3dd8d3308b236ca2f6c88511e617b442092ff1139506e16a8d9aa5ff1914061806f00d20b546cd8427201944a67fb8db0a08f01a46dd48e180d23562002c013000a4bfa46ec06b00d235c23aac8e1208e506a3a8c361284917b619a85ed1b8e41d22f6c89d0bda1684a1f81190eaa23cc26f87508eab221421694348ea3230447084b5227a44a426445ed804e005c44288f3287e0fe408c84df00d2227446e83ed118212d426487550ea21dbc893854f0bda109c6d7543fa87e01a4035816503de22140378dc720b6109c3ea543f819e033403485111b7150d6442806f00d2107c6d850b580de42d4213842d1d4d42d603780691a9e107c6a64ff7884e10b48254fbf804e005c2ad83f88c93189c198864891e7371c4794259a3121a3412c873c91e750d40368069002e00946f08ff7100609b48378fbf216a0ccc4798242a4ff0b6493f543da2821c7c1d148f38b4223ca979c3cb25e550ee037806d1f9150e6037806d00d210942188d90910b371c442543780da3f2aa1ac89d09c2) (ReplayFast.packedGroup 6 0x17ca2388cd1aaa233a477c06900d623bc6b14d4d854601bc74e905702aa01a40378db11f763d8a68ccd191b6210bc8254d19885210846d746898c2a18ca1d8c10328a10a8e123806907621a2466d82a31a32369c6ba84ff099635326bac06f00d213fc0358dd31ace13346a6cd4d118134660378d191aea10c48154d7580de40b26a6c1530a5534662148427206d1a261d8806b0d1237842148ef507621a246f08429207a091c6f083b10d1235d4a0684291d2e135427f8d191a9a4bb26f0c3b100de01ac778824707621a246ba940d09fe01bc74892ef205a34642668d4d2061376e8a286309b53033433683989aeb1a241d890110852504a344c3b100d2366ca0683b100d21a246d34d5587a64562344c2470d120ec46f0806f00d2368427f8d1900d2132c2108d9f1a9b126c6ee8d990cba190c46688cf0bce4da48d94d198caa376a344c3b100d2351a1d8c0cf018601bc03483b105461a246a78ccd1aaa10846a692c91b32345668a84ae8d130ec415180c30d12108c2148ce31d5650349648d991a2b44441684689854601bc03580691d3a059c1da92c8854701bc15186891d6e10c475a46898852109c76142a380de01a41518d4e8763091c3448d1519b60ec4a114d158cb2195432d84ff019e030c257852d259e4b22344c0cf018601bc03580690d12336c68a8db11b6e334c2108daf1a3212ba68accdb019e030c037806b00d212bc68a90591a1210bc68c904a9a2b336c0358069084610a468a904f1a333664293816c99b701bc6d48cdb08523446213906699b7416428dc43120ad134e03484d30a3610946ef4689848e1a241db94228eef423c21790a48d1313fc06780c300de1a246ee815319b614b425787768fd3108c214909a8eef1ddc21384230852424a3bbcd19085a3442344c4ff0cba054c29686892845134e21484d28d13503403483a90eee1fa46ba8425066a51bc3444d7580d601a46b688ef89aa23023f4c47f00da01ac02f842708523e047f98f21210a037426a87bd288d1ddea06806f0eee23bc19a946e8eef01bc03580691ba6359c26688c08d1310a46ef451b80d2378a269c427215d091e12384d30d1235d428d8777084e10a43f48e8920ce3de687885309d13108c2148d150a3601ac0348e891b3219747bc906902d93a2668a80cf0186413c96490cf09551fa66ba87770852109c12384d30d12146c3f486891aea1ddc74492ec9f6b081c3d34e898d1235d43bb8429207a1a246ba8777085201ac77a824709a61a246ba877708523de403680251f9a3d74a3480dd03623a247cf4f798a3a054c8374d1ba756155a68acddd1a291fa683190668eef091c26986891aea146c03787770fd210c483190568fd301bc83190588eef1a2403787e90eee4292341c2bf0d051dde6ba868900de1fa426982471fca14747bc80dd1a3601b47f790590a3600948f5902723123ed43bb8ed525de1724834865ca04f01ac0378f190a3a3de40d880dd204d47ae344806b00de1fa478c84d3048e35d47f2851d1ef206c406e806d1fde0094a348fb52312409e34986d303be0e74964902c8fd3134c12386891aea3f9428e806b00d205b46ba842f09a6091c3448fe50a3a146c037806b0fd23df478e908f1a3a03740d891eb1b321974035806f1e3a01b47f8943521060b14909826d204e3eda6ccc0cf018636628f5c06f2062030c91f425b84da096a3f4cd75085e134c344851b019e030c03784ab0fd2344497792c9219f0ec486782d08fd3030c06784ab09a6091c3448d751fca147428d80251bba51a422e845f0fd13cc6011801702451fa632e80cd00de01b403591eb27be0e941d887e920363f247788f591c6a3e6c79882fd01ba00e413690faa3d701bc03694231f923d6471a8f9b01ba00e48ed9188a33b1a6c04c4fe58a3601bc6ed905a8a3701bc336919d23d6146c7f251eb80de508c81584312059467633684270852427c28d9167a84640da6bac68909a6091c03780691aea36a48b390630cda508c6d051679b52459c83180690cda508c6d351679b5201a421290630cda508c6d2507b8f5246ca831c1530a6136a603780691b6236dc2128db49aeb091c26986891b5201ac034851d02da033c0618d75095541461af81889d97375c2108dce9aeb134c12386891b5235d47658cdb80de01a466d8cd708423352765c51b018601a476590510cba172c1688da6a0a301a48348da69d973b2c28d806f00d2414483190e91b4241a61d892c8a0c701a403780c30b960b446d05051818601a42108dcf20a219742e582d11b3d414632d947100d2030c19a82d51b3d3b2e0118017004a509c3bb92f71d9643a2813c023002e00943bb8ecb86ce048a6f0c0691b5535d66ee845d08be114426982470d1236a428e851b019a01bc036806b00d237849ef90e9074a0ec43f48d9d1b4236346d38d7d1ac2368c6988d75099e11e406c87929bc3091c6ee845d08be114426986891b52147496490e91d9637827dfd19d27513b2e037806d00d601a402f8da11b1a369c6be8d611b4634c40d884cf011611e406c94471b3a0d241a38d751b2e0afc9c14de1848e377422e84d30d1236a422890e9004e008c00b802507f2048c1b38285251d377601380170c1a0fe26d4c06f00d237846dc8dd5084a37746ed866d259236a26edc1530a59366622e84aa8d13)))) (q (q (ReplayFast.packedGroup 6 0x1b448bf878d096a0fac17d82ff09b21d6c3ae878f0f3e082c31a87c10ced18fe034806f00d6359c0d880fb00da3644066805f03ba1b44367917f0d8a1e3496e82f91b820e941c98339069205cc6bb43d387a601bc0348dd6886f01a4035816687a7091c034806b04b20f4c08c816700d201bc24d8db109be10dc39d879d0c6a18fc19792c91b4118fe034806f0c8a01ac6b3806d1b22217417e8dc125aa36821e9c06900de01ac6b3851d0a4637542668dd284b3033c06184af00d201bc6d8806b1ace09646e98027002e0f4c322863f066623841fc94190ea90f4e034806f00d6359c12c84ed1ba5096626684e50bda2392123c0cf0186091c25783d304b201bc03486a31b6236bc20f8db48d4709641e986a2999b01bc0348d811b0a107c6c148e180de01a46eb8dcf083e377a351cd4d1a85156669d841f1a690a8e6cf841f1b49091e1e982590546091c2ac80691a8e148c0ad8d408ab3091c1e98259054601bc0348db11b5e35fc20f85231b69091e47083d304b20a8c123806f00d215646698d491b6236bc20f83cb1b6a33343518d33118a068479846a38d4603640218098999b01a40378db100d6358c26a847f019e1cdc209856b0ade17746de455987a60a8c03780690ab2056c6a748c58a421974458c0cf018611842554559848e13fc0ec82a304b20f4c666855900d601a46a68d3f09aa356445888c49ab701ac0348d65083e35aa666c25907a60a8c66682470ab219742908d4782b6350e03490b51aa53336034815b199923163298d430a5d22c6034860b0c8a19a46e783ed118a495c4584ce580d601a46678d65083e35ac6b885210c8a33922acc06b00d215640ad8d3e8ab3135423f81b500d2356c7318d470cb2196c034805f002e0094322815b1a52156411e808501b2444405f833722160be40984e63802e0094157823c9ab7196c6ad80691a8f056c6ac4d459a964b22470c3d3054601b40348d8f02b635121e9c2a300de01b41e988e11faa056c7424ce59a861972470c8e1007e0f4c151824700de351c7318e650a46148473381b519ca3a74684865d1e62037400b802506ce391411e941499cb01bc0ad8e6b19ca352c7484e6ba5923a42733c06f1cda056c7b14e65a81a398e470842d07a60a8c037905702b63ad2722c6bb00ed356e32294709a8f238421683d30546351c6a6806f1d6a3aec3228d429a8f238421683d304b2033c061806f28b612ac2e582d12019350e06780c31c89338e291940c91c301bc12c83d320960a8c0ad8ea68bcb14ec2b043d3884e108c12382590546033c061806f11c2338ca2d84af00da3f4c26a81bf08fe137c02f85231ec213ac06e87bd119a0f4c31a93690bc9338e15182590846056c6718eaf0c8a355474748e180d63bf40ad8e628763148c7b04259804e005c1fb82590546056c1d8480180d601a40da81bf1abd10e6392839e8763091c400847f04b2377415184ff019a030c036805f1a86351c6ad81bf09aa10e44708ec71d163664228845f0a4614847608e071ce6197404580d70762511c7358e991d4a0d246a582d311e206326f0c73f087d10e61238801054609646a18d471ab613541f484df0c8a378421c873b0f3a18d44664de18546096432282471002350c6a38ddd1aaa37846fa845f1d2937866ee8d5b0c8a355474a845101ae16ac2d4855f0ad601b402f8e811d2639dc3c8922b2311356e6ee806b1cce3664290865d20d239826a3cd4304b20a8c6a38ddd281a191474a8d55a8de3546a118d4b876e4b0a6a3c0cf0186518a6a1c247100211fc12c806b00d2109c69f8d5909aa35540348d4b0abe350c24f8d469a9702140458d2908b235426a3c06900da3514101855900d634fc0df805f23261abc8d3871b0a06356c13082fd1a8e35d46a54d5b819e01a42b585cf0bba356a6aac801084e09640348d5924e20a8a400c2590546091c03788011aaa3ad40378ebb02c239b473d806f00d639940348d4f1bc206fc06f806d1d0a017c7448dfd08b23acc9c0868d2822462473c4e8980de01ac73280691a9e37840df847501be017c04280bf0da6077ca178e909bc301b40378e85058a3a447518d758752508a6aac2591a9b056c15148ef8b9e15c2467c5cf06f24dea400c2590546091ca06815b00de148c01380171cda20041fb48bf819a008c8a8836103152006034806f1a9e01ac73280dd037e117c6fe803925350ec606e83b084b337741518247019e030c037806b004e005c12c8d9907ee114422f88011d3a3bfc82a8e3f037e11ec257806900de36c406b806d1faa01ac77f805f0a421974a2a83b11e65200612c8027002e0fdc2288d9900d23774151824709fe01ac4008d491ac6135445f940c9003091c12c82a309fe033c061806b119e200478384d511de12ba400c8cf04b2009c00b83f708a236646ee82a3048e13fc036806b2822503429088ef0cba1354a2a8ee91dc613ec136880091df009c00b83f708a236646ee88bf8a421974a2a84fb117d233e12c80690546033c061806b095e148c0b2425980d20a8c123806d00d6017c6a6847f119e3a7c6da8f011fb206fc26a906b282205547d48f65007a09b406e80770d1a1cb411681310efe002400882590825233e1238d4d08fe01a415184ff00da01ac21390471a92363c6b1884102aa06fc26a8d7f01c223bc297864109be) (ReplayFast.packedGroup 6 0x517c01d807700be022c23c83d104961ae46718f690f1a06c439d82512325092e0358f0700da3f7c061805f0cea1a8c126824b200a19f414a81b1037a0b347b483ad209109661058427019e030c037868d0e4e0964a2e945f20d6335c29184a908a2419435ac4790f350966347825909ba1ad4123820b084e1a6c01d8027002e0fdc22c80991c811ad6123820b084e01ac78080fb00da3f64346803b20c2022c1e893850d4350447d444dd99ae033c061920500d2091c08c806b02d50fae0df82fb89aa04b212cc68d045a082c21384230852091c035904f209a3bf407d82590a4637347b084d50efd09661058423084e5034826420b819e030c037820b05f60fac26e82591fee1a8212cc06f07d6096482e46a1a40a415a12cc4dd00de0fac105806d1faa0bec00b802519c6415c06f82590d1a46249a88fa684b30fac105824700d601bc77f80fb05f61374671905701be1ad428c905b037e11d4363836b0a4a34240ec822d0d8604ac17c900d26d60eb419c86a10cba09649b18f328d6b0fac037900d07d6082c123806b00de3bfc07d82fb09ba338c82b80df0d6a416c0df84750d8e030c95946c780d601bc77f806d1faa017c1919043058a0bf43db867c8d6b0fac03782fb00d63bfc26e84df00da3f5427f85ed11ca1ad41b582fd0646215235ac06f201a076482183ad2636220226ec24700d60fac034811902d50fae17d820b048e01bc1f584dd0d6a40b4218902b206201bc1958e3501ae01b47e486c70d1e4624a088f9a8d8f035c01d919c8657377406780c3002e0cac22f93868d6b058417d44dd841601bc17d86b502c2137235ac3eb00de338c97746b1a11e10b485046a18186009c00b82d30b964d5a26ec4dd086210bc84544dda11a10b484e43eb876a508a19dc1bd28d50bee105824700de0bec7b18f5906763d9c156806f19e2354219dc06f0076386406b833b0d3a026219dc06f1c32035c0358edb01f601b47a7869122fe462496e8f431ed63df4a0892d51ede10b47bb42fb80de01ac17d833b07d606c477843eb80de40ac105824701ba00ec21681dd0da21a4403b83eb00de4084a0890308677335c26e820b086210b419d824701ba0464061806f00be009c00b86b103621a841d481dd0da20b348bf88f10f1a0be41fb8337211a4bfc84746a1848e082c26e842d05f61ad421886b101f650bc35046b580de01b467f8eac8d6301bc0358ceb1e3233e478e46a1807601bc0d891c923c20bf41369077210650447d644dd85f6082c123806f00da01ac82b8fed1e2e03eca11839d07523afc8e4433b85f6082c12380dd023201bc036806b00d2017c0b281670d4213747f68f171e7a1ac49b1833906760e741d486f120f90cee035806f1e2e00ec35d806b00de3c5c0368fed01ba033406191891f660b34153936f050e394480380970676488c83e46b1836203ec06e803b0d8e1b0c34886b522fe462408e92dd0f1a0b6435844dd89be1ed4105824701ba00ec02f87e509d61d643ee87eb036a11d425a861503ba18bc36886cd0f2a1a448bf873d224e01dc26e878d04a234d2350c7b50416091c06e805f0d4234d468787e50eb206d423a92669a6b01bc0368cff99fe33e47f84d0f858a35d40378d0f210633e63228d548d43008c0668189067201bc0368fed0d420b1415f907d26fa401a350c06b00de3c5c0368fed01ba00ec00b80250d7646247d9823d050e0a9c14a8e510d42401a35dc1b101ba1aea3acc4df09d61f743f584b50c2a1d6426c4cd7848e0464458c06b00d205923aec0cd0186008c00b819d20a202b217dc2fb036201ac03781b51e36091c0348119281a1d6e28a816685f7033c06182fb095d1cee8bf80fb0f1a093433b43eb80de50ec1eac26d1f350bee105824701ba0464061806f002e1d6c368869107aa0bec32d938708be10dc1f580ad09d60aac157947120610fae061806f002e009447882d1047a22c217dc69101ba00ec037806d00d60bec7758cff01f647e44628fee85f70374034811900d6462417d806f002e009497b8cf887ab082c123803b0d9e1a6c24d811900de01b4035806900be1d740d587b502ce137c27587dd0fd612d430a862f0f3a1e5439d9127086613741f580fb0c7e19d41ea8e248ebb082c12380dd00761b3c34d80990eb922c6a1d91891f35217606187c19a960b323aec6590cb601bc71f8d451c691d6e10583d381ba077217dc8c502cd082e0378069048e030c0358cd71b62359c07d820b05f6374c1e98d83036204b48bf86d10eb61d746e887c101b234dc6d088c51162352ca2447c180d201bc0358d670f3f06c40ee475d80d201bc0358d67036203ec096917f0da21d523adc06900de01ac6b382471b62082c1e98d83036203ec096917f0da250346e8875581c20772351c089040e19d231fc0d901310f4e037806905f605846e942fb80de01a42628dcb1e0a01bc0348cd71aa23682105c06900de082c2708dd284b30334011819706920622105c4df00d201bc12c8db109d6058417d820a85ff011c92442fb848e01a40378db104b20f4c0b08dd11b0603840358d67036203ec0368d9100be0774368917f0f1a4b7417c8da91b81082e123806900de36c412c8d8307a63744070863f19ae14bc32e84ff1e0a372c123804700d201bc1e98dd101c201ac6b381b101f601b46c8805f03ba)) (q (ReplayFast.packedGroup 6 0xd246d14521868e44521a4c24b04160ec412882a30ab2058412380cd00d2017c23c83d10a420e941a4875d0eb20e4c17c8de10d721e348bb8d728eb3196432a865b0186005c1af93f28d7701a46cf43498cb6058406780c300d211ac25485151b3e196c23580cd0046005c01288b70d7622fc1a484f70312180c1b3823d0acd1aee08c81a30fad14861d882510546156435d940d0a421d6432e85c311911d6603486570c1a335423588b68d7701a4a068cd11189114e22986bb0116033c06180690f76115466c88c5095d114e35d808b010a033c0618069199634e4229873b895e1c6e290865c8d77021c0428089019a01a401180250d7634b4697834d050a0d9c0c446bb810e022c0618069002e1d749c384551af1101635c84050d4d0a8e105825100d2156415145ed8da21b348bf873d080b1014096455984a20ec412581610416091c03485ed199a23840d8864528de3d9ca119471050e0e74153855900821a8606c93028bdb01a42018cdd09bb100c06780c3095612bc7b385150a42172c06180691a96197416983670fba13546f34403819e030c32292c928de12bc2d582d10c1a4442128c3b10496058410580c3002e108c12884dd080609646778f5724be3542201c4dd04a2082c21183b10496058403684031e9a1bc47a4440389ba094410584230762092c0b084030bda33bc7b98645259251bc6a545ed9bba36646a8440389ba0ec412581610416091c2f6840301ae3852201c161007603ec02f8e151ebe100ca088f408bdb137410584230762092c0b08f5689bb09441058423048e0ec412580cf0186137425781b101ba00ec07d85150d4217b494d86bb07d64b7472592d51c711aee06e80c322fe442c368869303be46241ce82d51c76504470e45ed836203ec2f646a18362037412c85eda2da0fac96e8e8689bb06c406e82510416108c123803b076203ec036940d0a2a13742f683eb04b23faa2f6c0dd22d9140e36881dc89bb0ec428a81b1048e03ec105806d09ba3fac8b683ea89bb0ec428a81b1048e03ec105806d004e005c1fb84512536389c715847907a2134e1f584379bc21ae2128c20b084e108c12383b10496058403684dd086e140c12884d31fea19146aa943689a70374211842709ba1a8435d86450bda1c6c26945eda31217b238dc423084e137401d80fb0d1a08b43bf8d570802118c22c8d51206a3e7404593848d7703742138423007603ec02f909528423ef403b82030d1a1a3c6ab822d08b21dfc8548401011619d2350c423084e137406186a1212a462c81c82a710b91a86211842709ba1914a0884d39aaa408a128c423084e134c1288e4d28223962128c427084601b41288ff528223fa2128c08501ba00ec02f8017004a1aec03b82510d721a6c92a809684a306c406e803b01f61e343bf8251049a1004202917089a70374213803b01f601b402f86a109a63fd42018fbc8d43037421380cf019a01b47148e1f23121a3411683eb0a22395a2f6cd551f39100e04284028a07108c21384dd007603ec037806d00be3ae47a88f850a06386c04280d728223d14201c2030806462420093548a07355c2318d511eb5100e101826d010a035c8c4868d045a45d49c2812d080602ec12e44d38c8a13b221bc4eb0846109c0b08437284600ec0368f5b2072408c7e580dd036250447ce826d1c8910de26e806d065e10dc269903920463f2ca08826d1f3913766ee8d1289a7352c6aa8f05212910de1ce803b0fea1ffc09491e119e63e146aa8f5a876712fc30443b1848e082c08c83b10852109c1d9843727ca459a21bc247023201ac0348167048e04641d993e50a3a076410583b1085203ec12584d309aa10dc43d91e30c69134e10584270852427a21bc0cd00da06fc23f84d507d6233443d86c106661c6c428850306f20e6441e8fe28767033c06184af04160ec421384290846424c0368ff309a6504473843b184160ec426788c104160ec421280690766133c1258437119a19a429890f11b4910de27383b08767091c1d8820b099e0ecca0681f10fb90ece08c84368763091c08c806b00d2059c1258069065743c46d3424b8416091c0348017004a092c26e8db5083e411c6d78d9b065601040228d3328a63622195c3b3076201a4125824700d6358c07d84dd1b6a082c20f8daf1b360cac35c869b19ae411c0368d8f19a6030c02f8f0528223624101867507a236cc22c92cf1a66036c8f88096876701a412584dd1b6a082c20f8d571b5d0ec61258069041613746da841f108236ba195ccd7049601a410584dd19b6091c0358d6301f601b46c792dd07d636e428c85ed11ca41ec47342578082021407d81b10c7e036434e869922fe19dc39e82570255096606780c324a1092e12580dd01ae082c213842304b2403c8058e2f06563d4a12cc24b01ba035c10584230852033c0618259095612bc1d9845f0762413a1d9ce170a46390a12cc06f0416109c12580d71c8203747628d0b01860b5416883bb07664ac2125c20b084e01bc03682590496516c7ec906b23121a82125c2590416108c06780c300da092c6838fd323123e9480582d125920aa488884ae8497091c01d825900ee092c3789411283d1bc66cc8ddd019e030c68a92c88497033c061824b20ca1b1e22884aa8497082c12c824700da3f7c80a91891f5601ac78380fb00de) (q (ReplayFast.packedGroup 6 0xe2c1aa4d7b8416213a6bbc2d91aed35e62718b289aef08841784d75845e1da26b9d18d0f6535c68898353039a062a44ec20b113935be16c94249adb18942cf4d6b81a20e626b4c3631089359e10588ac9acb082c4534d63841621da6b0d4710ad1357e0b893069abb0dac3324d5b8c1619a432e4633a3c618ca6acc61d06f2198a6abc1e301a5355608c8171035135460bc81a69a9f126c2ef4d4da2624a126a4c373236644b49424d0f9a1e1eba6a3d1330cc535162e791589a870c9c6a0c1cb021a062a69fd4250c6934f63cb86349a73168429d8d388bcb16842f24d3b8c3250ca69cc6250b3134de1b5907a9a6b01741214d33a87a4ea2698c01f04850bd611782f4846308c40b64d2f85960af2422c60b108934b69839131235d1ea63d486329a57101c2b84bf186e62fc268ac05d08d9344e1f9823b0acd343e3cc91b29a170d0c57e4d098b9e4dea683c1c301a533fe031918099f30cbc1914839841620e23eac20b0fa933ce107824299e3472c3314cef8b9e4e7a675c6110c2e2baa674c0dd1c8923d630e88f499cb03649714ce383a604ea66dc5c3267d33660da91c691df195c9cd47e98c3223ba398c0df0e6104ce0df81328b1712542c5467381be19ca358c49b0d6110062e284008eef1fa43bb4cd7837605da438c1f110e1335606d809899a703d49b84cd18082025a667c3612681333606d92c084ef0b0413b479180ce1e42413c217104d1d9602e87648ab3073c2ac46a3839e1a8a31fc0410c7d332e1bc9136924b07541cc48e781d2497a3c6c0630f190206076808091cb170499944f1839e13c212cc57d04b123860e792e491bb15bc00248cd830213ea464c181118b13e430383589183021c0449306917f08d414848b782320bda440c1f70a5d21ee171832490bb08bc2a848558b8620ea428c22b0ed121063b586e4907b00bc00d82428d4b1a94000800d25e1209e1838268900314f42e085628fff179c9b486348feb181c19447eba2d201e23f2c04f2351103e1e5840e84634a7c0b74005800a08c23eec20727d51f5e02c81228f8303d4078852a8d63109c35847bd8c5214ec2cc47bba796155a278c11509e11ede02593e88f6b038c9754765852a157c3aec20f04811d6606d847701351d0e2a3803484af184412b46f187360e641ae83588d771604a00468b822a13d48a843d587aa3f222f6c58304d5156624784f30a1d115e2e18549088e16da201c40308ae2454117892488af089c115893a880723e4486823511f5100614082b48763173c33187af0e161db418085ef0ae50a8e29a87690b9e1d9212cc5fd0bee180c8a6826684a31b5c36e424b80ae02b2123c6130a6a4f84318420b848e0944105806b049610a42118f13084e3c843788ef4849701ac0348d6d084a10846b58d650de23582123c24700d60944125820b04b2108c2138403281a0ec212cc06904a201ac667824b11ba19146aa8d60848f0944125820b048e0a8c12c8400880701ac6ee8ce884b31454291806b04b2115c0da8f2b08063bda22bc06b08ad0966291806b04b2115e76f84031db10966211806b08ae096478a84031ddd096603582591c1e100c705445781ba00ec94d440185461454291806b00d20944125820b048e333c6b7880108021c6c2ac84571a55156623f806b00d2030c00b8259270e1d746b284551aba0f2c6b480fd087e1d0c0ba445780d601a412882a30416092c20085230a2a35bc4008d5f048e010406c8457050e4b8a22bc06904a201ac667824b01861f046b044018cb6366467242a384a21004125820b0546377403580691e0a35446b04401841609441518ddd00d6092c21383b19e4a19146aa8ef2854701ac6ad8423084e3c4212bc68b0cc10946123820b0762092c12884010546095c22b80950936009c00b83f71e0a11a222bc24b076209441518ddd00da01a422b8d950c8a35546c6445784960ec412882a31bba05840348f0508ae35446be44578546009c00b83b108ae0fdc123820b04960944200825709363c1423484eb08e6377426f80fb00d2156426a86bb0bda022c0438dd91af2145c3ae865c8bdb03840d880fb00be17b40ee46bb8416091c07d83b109be092c12882a304ae11cc22b84eb004e005c1fb855909ae058416382bf048e456c08c85e10f061bdc14787eb11e2209a2acc0e10362017c3de88cd025a45fca2386d103be137689f863488af082c1d888c109aa510a202d16304b9095e0b0806d00d2017c20284571b26095c6c24457880a37740b084dd008201b403484571af606c41a4445780d2017c6be82578082021407d81b101b2095c31f440580d2101412c8d311bba1372202cddd00d2369467c8dde88030a8c013801707ee0a8c6ee824b08ae35442ac42578d3a1a6c8bf8405025a02f420082568ab30ec4128824b02c201a46be82a308b2094403485591a611a8e279818a8ab306c4123845380820d2606c929a854709441d8824b048e082c2ac82a3069250340b084530a2a1aec1e58047119206c403484550d4602e423f929b1a791a8e036806900be363412b8d3088a701a46be434984160ec412882a308a615641258161048e01a41a4875908f20f446cf80691afa011c07d806d00d2017c0d88d9d1b1a4b7417e82c50d7219f433a86a301b2080c6cb8d3123ce361a3acc0691b450d26128855900d2) (ReplayFast.packedGroup 6 0x44c61bc912d86e62d7288ac17b09f9434e1b9833d2396199a867c70b0f5d42d6084810b0c112e463088b90a15314943374d578b4218942ce41ed83da355a847c1c7072d418619983249a9b46bc1b98d4ca0a30de456e4fa59f4a3562802c255223507d62e2853d200a158c11c856100ba16f41ec81f50922024c1b3860d211e414432e866f20c214f430686252832182401a81092812044c0d484f90392481a847c3d90922024c1b3844f27f64f4c16a80c301e200d44788107034d40162e2900503ea17141b3860d0abe41842f2924ea0c314f42e288c59b8e16f243bc3731a1107d62e2853d0b7a12443069005004e07d4462823b047208842e688770bb92cbe03580cd072e0c8a43bc5c506ce356c0498b2f10ee3594854844d211d21de04990a9089a423c10588ad10ee4184431508f86ce4c6401a908f02fe42b604f81a6a153113c1f2934d05ae0bc484fc7870e09424e98c80d3013e4f9a847d08f01a52cbe2e283671ab62c943428b2ea11f05ec2838035211712f427c4b2f8c6a46cc597508386e6272a837d4610f0538ae31891b31c55418e08f81a4a0c30dcc86141f581564f4c22482d5018a07d49f3500586ce0aec15a809f05a9231601383950b8a0d9c6ad853d0b7a08e411d8337118a0994802505b86da49fa802c2871fbe40148249015040e0b14153923b1c8e47ec6dd50518922024c2ff84bd006a50642ee4feb95b20e0457648c58922024c29e88c5089a3fac2ff84bd006a01b4037820b0bba3594456884f10c60e048624feb8922024c29e860d1b8e15fc30482ed2812008c98c4dc789221772462c4910a7a1834227803107ca0bb4304857f0c55009e1b382811b8e009c0c088c506ae07549574027804e3fac63c40279fd6009c2e283671ab631f27f5cdc70a7a171414085bd01260d9c0558d1327a6111c15d823905aa030c078803502fa069a013cdc70a7a171414085b90b7a12442e6860d089e0f641f285670442416c828908305ae009c16a906109be3fac83150618f8213fc63f8d0f9a1e5132013c2810a7a17142dc85bd0922113c1ec836720a2159c110802701260ae404f906f20c1420e1b3911306a605e41cc506f89be1734140836701a605e4889835705ae0dac86190639a7e2ce2830d06106ae05e40695061a5524c64255852aa0b70b8c9a685dca0a318b46e385c50c1a19bc98f4dc78a7a171414085b90b7a024c30690551b8e416c3069055050214f42e285bd0b72124482390510c02024c1b380ab1a26111c15d8ead0bba50642af84af08d9371e8238367030223141ab8dc72551416e3068c7920ab1714888505181260d9c889835302f206040698027089e3a041d793d2a08f0d9c04f82cb05712cbe58d84e5165d40d61bc90c2a04f185444a500789ce138c54e4d1b9a360bc27fac18109f93fce06283989fe32b4411a8b489fdf19b40fb8361071646c27f6c379073d3fae34293269fd308ac1464b918c3618745c848e38cd213ac4714fe587da3122731c4a50946034a3a1ce630aa115162a287429fc706041aa47a98c221ea27e5d1bf09413ef639386989f7709d41464fb3a7761e027d6c0a7035536e611a8db8937f08bc4df4e1d846a38727d3c171034936e66dc8a669f4b44cc6c14f858c36187456f4f7d827a069a7b7c2271491221611a888505221bf43b84f67a452179a7b2c5e71ec73d0c1cf4f61a502179a7add19905e53d4e12a8572828305040a381a49e9f360c1138a1e9e9b0fb45874f4985b2503a7a2d2d708393d0e34387229e7b173c73c4f33a6d2179a790c05703513c761138a3e9d6f3adc27e4f1b87320d5278bc61918a53c160b0930e9d2f00cc74b4f01844e28f22b2c53b0ac931ce2718c729dfb007401983f69dd7183429d934a9dc70fc42b34ec58c3a198a1d8c61d07613b0616c861706013afe6bc8b3e9d77023404980c101964e5a010c08f00423aca74bc02f097e3a5a6c9cead06a5318e6c98c6309c2327275cc6110c2e184c5d54eb7891e1442759c35506ae02447564eaf811e02441ab4ead85d20bac01a4eab81164d82751c2c504b53a7630b861516c53a5e30682e90a821822326c5a10c993a4e0f983c29d1750ac3314e1987163862744c22705e13a1e2ce859b1d0b12548874e818c1a171c9f84e7b9ab20de4a154e798d0a46ca73bc28d0df61c8c1cf4e738dee0a32738c2271b05399e11a86111ccd39ae11a927e9ccf46cc732d0d30f2e17bc3804e638bd642b272cc053015939361b58de69c974eac3b44e45866621ea4e0c235045e2702721c235045e27124e1c22f138538be3088e2e937f08d44df4e2f8c2a325a715c6130c2a3292714c60506a5389e08c93a89c4b089c5204e1f8c160b8c31386089c3b44946c14e19865e21ea70bc2270519379e89f86309bbb08d46ecc37924fd3756117927e992b12d464a4dd3846a08bc4db4dd18ece1c826e6c05d07f1372e2fa85f70b3136f66fe84d51c0936e611789c69b67189c19883249b5307649894da58a6a184c8694da38ad2158c1f9932a9b330dac1cf4d97a7560bda6cac6290651364e27184e7189d364627a86089b1b0bdc17884c707f935be11a8d6f217935fe1b081811afd36260ec83a29b0b184c3184d8385b20bc2464c36111910f9e1f283e69b030d744224c9989c632626bfc4f90bf219726bec35d05c6))))) (q (q (q (ReplayFast.packedGroup 6 0x9f61af94df04fa364aa6fc035030e3aca220c4410a0a13daa6ec5cb2756398c2208468a9b714f4018828105d64c4494791130922061c22754d98122024c94754d785020d7c20082bb01ce02baa6ac149064d1c063b583fd87fa1c0287fc4f321fd534e07d812e8413080c10482f0a9a3080c136825ea33f185c8cf4e2593ae2cec1158a5e938327047128ac2a99f17bc17854cd8c1a182c2d554cb830235f2915d22b284d53260fb852ca98f0a048a55165a2ca153aa62c1b508a51ca63968728a987117c79d54c1837a4b8aa5fc0df0efd52f632881eb03aa14b2a5dc60d241948b632c922ca97318a419654b78b8a52d62a185b8a96708bc8f44f538c423d4aa58cfdf1e0e0bf482447578eae488aa57c1070d4552b61b6839ea95742d401a54a9846a1d0aa52c6090b3e4534a5254a784fa444aa52c31704c9528e1178742a94317242b1549f892e4dda7b0cf610aad527622488cca937125c24792f4a607073c98154999b563f3c1368fa0952b2a646848a94a92f196c0d340e3806600ac012801d06c2364a025c04b01c52a0602a88a494a72a04529822f136952561c082e1067936466c88358a927185c31845698b8e15a294dc5cf0c3212c28c0c091253530ee2ff9180977730ec5dd838116d55246106831d04c9237624088dca91f06cc07086aea91b188412a93e6a917121c20d5489a1760db438653cfa8524f3aa43d0df003e43ca94bca4b13ba08d44e24b45844e08ac5a24a5194a22b941138a7294a308bc1158a5083c3036431f929703c1521601e8078a90709ac1338313229952066c584291f6d51fe081812ca8fb040c0ba547b86ca069aa3cc1cd069e06328a1c4e50c2a18bc8a18e88a8ef157c122421d843a0a12a3ac62d0b5551be17e8130a8d300e403c5467818a0344255433f85c20cfaa32c1cf031144ce0198031226548960d892250255518e8a98530a8c3013c121823d28bf17242b0545d86ce17146ad545b8cd214c2a2ac53b0b42158aa29c21504c950aea158d08a8a3483c2ee5449884a1282a0dc5c12835511e24185d89ccb112427e47439cca17a43a14e659cca18c2122c05d0489510e131823ca88309d42dd4761891e113a280c50102ea1b143b0543f8b862112940c5df2502153a0f4c1e9071f0e3c1de543d889a13da8cdcd0923361da2a1dc32f03de0ef2a1cc5c327e1460e0e1808f01e6460aa1bc1c3031150d62e582cea2df071c8b75355807603f406e817526aa01e2413c827083a3d14019831304d150ce23f9406a85f11cc2679406a84f11e41e8840aa84b03f40d78174a84310bc95f43d3836a0f4aa0fc10d0d4549a60df9268a5f318fc97c878ca83b03bc28a91e0a83714f42dc5409a8121c7aa0acfdb05fa411279bc6151e6d503e117940ea827150c98844db8302181c1aa44b981f612e426d5411830250361b08354a8131c3c9f9c2db067d136625a84d884af173412b53eb88464252867cd59219e446a194c06d00d618142fe8328a7d30b6c33f53e785c20db4180530b86be4c2a6abc53b00de01b46ab53e5a6220a0471453118b8a4c429f0c59504cd0a8e30c82a2a5cf02ac97348818cda2202689c5cb1a2510061af8400a7af170c9eb48718cd221c2668c0d919a14d062e49340a77b189c3348333277919f6031867ca5a303a496853bb80c651d2978c1b125c51dfe216803f00f11cc6398842722161dfc008800325e14ec60439440a7570b2c069539b80b64b4a799cf330c614e5e2e685dea70f016c1fb529b81e646aa7adcf5b253534be04f8d2ea707015c02d81a2a70316e486a859ea6f7023c04984fca6d71ddc6f1470385b60dcc38152af8bfe180408b402186c2023c04880c9255e0082071c0e301614da60af81aaa6c315a42b1853f07ed4d5e1b98aeea6ab1b1434745938b2618229a6c36503ee06aa9a5c6290b394d062a082390ac54cfe1739150a53f4a7c61e533b9fa209b46d65333806a05f47595013a026379a6a3c3731a8e46ba995c4e309ce2ff2977c2db25dd0d060b88340a4e3089c938531b84ea4a12989c08f01220d62987cf01166d4c1632a81aaa5cb024c972530383aa0d527ffcfff1c6e0a247cf4a6986f20dcc53452ef86e60cfa0cbc17b032e4bba97fc36d15d5422e0bf908aa3f714f42b191fb25ef01742b052ef81ee034a66ac04319a94bb60e69150a5d700bc98252e587b200d2971c0fb02594b0e1f2844e83eb14f40fa47038e060bc2960c325029e0cb2959c61d26754ac626a9440a53f2fe41b68baca5370dcc1d05271873e46648d7525f888a119292bc44d11c949560bd84f8a4a317fc74351c78c5247ac3045131a262471a927c373169d492601d8078a45327c4501836d142947de1138d2c93e727cc8fb89e2a447089c1375213844e46ba908c32902221822903c4ed02dd47ee29e85bd23ca158a8f5c2e523d52cbe0368b2ea3f3015c90851f183a605b20fac1f50b7147ae1738034a3c3122425449f386f20e044f951c984161fea8e3cbbd07022db28dfc3730cca472c1a041e382f6078c0d251b1835606a40f19150a35313fc687518da2da330a0ebc1e303ad462e0558468a303181c192517186e633c41a04b5386e60de45a9516d89ce31928b4c1f10a5544b66ac912d0cc5459e2738bc0a2b70dcc19e51459f8e50746cd513385da0f72352c0670d49) (ReplayFast.packedGroup 6 0x16242c38e091bfa1204ad08de903a2072c0e28df91bd637b4164808701ba4bcc3538dfb232a568cad2c26528a608046f98277050e0b446fa55a3819a032466f82632aca0c6c09c934f1bdd56860628df505aa567e6fb8df5076a0ea44138deca21b4434098559dab06099a950ce07254237d2ab7c48108fa55ba9ddc4d5082141a617c94531be60b0c0448265041a37bc00e826b018a43cc69487a51c0e12042c48dfc904f381c69480dd1bf206b4062806119be209c17c915f04ca514c1358df71bde00740198219042e37cc2b585890b0e160c3048dfd1c1237d4240956d25e61a446fd9485084e3804964906907ee0edc86882d0904f381c69480dd1bf2034466f93ff1bea37dc9508e09277637f42c48826a54303142c182d105aa4e3c1b192a0a77706b416484812776135470281cf1bd64d6cacdc0870cf94eee9dd8cff011200346f984130ad64e3a9ffce071a52037410693ff271237f42b585831c12120497993531bf5500614a82d08de30be41324127842a37cc044820d1bde37a4a0084d51c0a0754100856b2b361bc46ff81272ad755ac70046f184c6085410b81d50d5613cc378559b9bde37a42678e0309aa3814100802b004a034c244848f1c0237fc0939547aa8e34a2093c3d100ce00f490586730e5e049c33a5401842a37cc1068def006600ac01282c31c1251ac9548e0509aa37f42ca9400a8d70b0c7048df52b0651aaaccc1d1027548fe91f9452ab2f0b246fa8e0901ea122c90d5595a8a637caac9c4cf0256380c0d881611bd948fe076923f1bed56461069350ab1f4e2413595651bdd563618d860907ba044425f5275837a018c17e800b232646948d3800f04c1002e004800b24e9562e0d881b32b1337a418e8df8ab0f55ec6fa55838b06381a12ec205057e09b412e546b81ea3804ac080d501da34a407a8e0101e237b4a358df12b0e37f4ac18266ab0f03c46f680ed1a5206c4044806101ea380406a84270e621354a428e050d1a1cf41619585a5263822ac1c033018e1072ac0c47108e655666ff85551bf951ae04481b1057e09b412d87a528d60be423a8df71bf23814aa2c3a9124954de26a9558a4df07542d9926e8dc337dc8ef8dee80270044009812d0dc20972a37d1531bf603bc87995451bfa54dc6fb8df50e664b54885946f1bf155166fa8df701da05746f68e07003e551486f8e00aa8b5514238808b01c24b7c8798dfb003e1aec70495811be201941638df702c6052c7018de9085606c487655818b124d1c20e557f80320304879557d8ad61772abdc06901da034aabccded24120be4030807101aa05bc188832f061a37c46fc82c503661cf412d80891bde55de6f99575852a0b3aab6c0890582464a904d2092ae255b40a38df6aae7527c6fa5571829e37da904c14d028a55c49048e00aae311cc238956faa8a37f2ab6c46f19be05bc18a830924123804703847308ee37f470485811e894826904956b81ea37d2904c13700d6337ca9c816f062a0c249048dfd2ad34b5c86f520988de11e49048dfeaacf0f7c86f556584da37dc1888df0a69f0f749a7555f862237a2a24d5611bea03841e8847100d203b4aaf8e052aca06cc0d881af1bf237a46f5814d011e380c95494491c121d2c8c7840d0ade4ca418e8df0aacb03b4aa480e108e251243a686d322d745ac0ef555f81c211c4250874b231e557aab1c0c70bb955862129548aabf509c26a84cb1bd20534701555d842a08341af92a0aab70ea46fb5559827637a29a2d34501da37d2aabd10f018e43caaaac0df00f5554e0ae8df6aaa30c446fb540ba81643caaa7c30b1bed3ed60448fb4aa9b0be4aa5cdf3262e37aaaa4ce032a8f058c6fb48dd884e2372aa2d1031bfd550e1b081aaaa8354ec6fb553fa71e37caa9ec14b029e34a42148e02aa77051c6f681af265237aaa9cc14b1bed54de2b783cb0902104a99bd33727e554d615391f88af315fc2bc519986ce027c0d54bf7873e46647444bf197e230d25ddcbbb17ee0db45d55533974e30dc1b68bf2977354cc5b48381177154ce1bc837316b154c65dd837906e62d6aa97ca6914d629dc1c08a9894d329a453a836d150d4a7e898929eaa5b42f45d3552b96ce0e045db511386be444a9f0c49527c154a63069236a7c34f842ca80330839549e0d884cf0261549607d867caa030224a805523833e547aa90c05d07f5547e0298122aa3b016c091551b89c63142a8cd38f27120aeaa8bc60b066e3432a5dc05729755456008840aaa273eac7ef826d1b7554462758646a227444c0e683529adb150c6b6550f86e60de45ab450f8a1e4e94069550d82260622927c379249d2f765ee8b9306da307aa85c9cd1ba6283a78bc61b1e2d5426213841f1b9d09161fc80330489119e047809309f60234016801921f2119aa83c0930122023c1ad95058c0e13f29e7d3cf1995540e0168029097d5406160867ca9ff0d7498954fd8b8a4a9286dc5cb21b53d6e16d8f5aa9f71834a7cc5c9222153de2e38ebaa9eb0b8c98954f38122023c1719112a9e345046c154efa2be51ca9dcc0cb012602449dc54ed8122023c1af8356a44f0d741ab47918f22489c66b54eb85aa0aca6d1c5c71b4553a6019803105d9539e2e38560a9cb00c425d946589fa519427b54e392ee34244b954e18cde189c1cc54df86be0a641ac81cd01a5)) (q (ReplayFast.packedGroup 6 0x15bc32f81df0ef6511a0efc6bd02e905de7048177021a37ac04382cb037248946f8806503be1ab43b180310bb23814922856f083237f2922c65f0596511a2ecc1df00624a446fe8df7244a37c42b78065021a37ac04382cb0372464c348918f029654f409c8d2883bf120423e955882ef38249128df100ca043401892450bfa05dc23b848128ce38020bbc56b1c1237ac0dc836b010e0b2c018801b004600bc35680bf0ec61af436985d90cbe38140bb848f293616fc32d85c51d660a120bbc1b901f2008c014800501a614440fd81771bda0dcc0ef52458222043c66f85430c114896aa89244a2df163c2cb8608859745bc70482cb2b060b2c0178266a2df0b2c0178265059237e4aa782ca99af109cab08d288b2716342c942cb9be20afc6f982c51bf20b2c1a7916f058e38240028cd71c0a49bc25e851299af37c415f8df3058e38242d98dff058a37e4165834f1bd60ce405e80f90062335c3658745087e0f447428dfc859737c46fa8005005245bc1628df90046034c15f8df3005e0a141658396a2df37c415f8df31bea0b146fc82c71c1202dc07c800519be56141cd916f072e0be41738ded073a0ea42d89211064248946f45585858e38242488dff092a37f41e884971c0a0afc6f982c51bf202f407c8339069e37ac66b86cb0e8a10faa9dc1c12a760c346fc5233806610628c4c5cd040200cc00e856b0a8e561417c862904c6166c6f88081058e098469491750d1a437c70082fb0efe46246fd92331bdd56160178005027555f623b848108fa38046fe8dff01261e2291fc1bd0d22018c17d956d1be61a34396800900221cf41628df11bea48fc694938f0ad616543be8dfcaa7f06f403182fb2a9255bc34686910e5a08b409580090022551c70493e11bfa11cc3be956d0ad654faab7c2fb19be1dfc6fd83dd00f2109c6fe8e070b121062aa4c1bd00c60bec0008007000600f40958def0d8245fc9c487370ad61df46fe85951c12551e23b82c9232551be0328df301121a3439e8df7268b37e40de8de90366051c6f641c381ea0014034957f23563824879801f268a37c40e19467a1be37f20e1d5531bda070c70281b52a7237a426a946ea68b03d491d940b065e37da96ec0dd00f101ee03d81c1036a37e46f69203aab646f203dc42705f6120403382c3011202fc39e86af22161a3439b92dd240615bc6f8938904d637bc17c803d00f6563c6f484d52a2a49a2901c0890586120403382fb0d5e1cdc39e868d084e480a96ec06705f61abc39b873d0d1a109c2b59203a4061df23c9c48f0f2637fc905872f0e7e1ad2939c4f1294933666f982010fd70b0c13c47938ad607446f8826b05aa0b441b195190b92168c1988df683a315ac2b79584838703bc2448069000a55fc06941ada512007c0408df4819b561c002c0051a520334a338e01018a37dc0b18e0325be10ac6fd4005819a519c70080051bfa03442169344819b519c70080cd08e237fc00291031bf90336a338e0105f6070c6f680cd1bf207440e681d51bd24d6c70281ad19b2380a0d6c7932a8d0336a338e0105f61fac0e18ded019a37c403281ad058a02fc36981df018a0e7416a8df48fd700146fe80d1011637fc1ef910e8f27519c70082fb019a37c43c98087000200246f581cb039a37a46fc87eb25b91e4e70394671c020bec0028dfd01a21e4c70485810a1a37ec946877e8f27519c70082fb000a37f40668df100ca06b406882c723261a443bf93448387519c70082fb019a37c40d681c50386071caa48de885f7037c07082fa827301e4003840c800b03346f881391bd207446fc82c5035a072c6f5808728ce38040e28ded01c20194ab78d29084e11cc8c9918f0f2600142b7957d1c110016002840d04da0f2c6f78df71c0e49cc6fd557d81a255f2ab7c1391bd205343c95565883e4a8a3c9d4671c0204e46f481c503a63814701852b084a132c6274139a8ce380423980cd1be206b43c98ded01c204e426a8e0503aa073caa4cdf91bd64d6c16282fd2b3504e6a338e010f2637b423980e10e6234a409c95488f27519c7008473019a37c4aa981c30392071c6948deb1c0a37e406f84d50f2504e6a338e0108e603346f884cf027237b4aa981c3038e34a46f58df901be1e4a09cd4671c02109423980e102721b04834c74f094104e60668df12a4e04e4834546799be37d406880c505a24b2425791d928cd4ffe2b585dd1c114e3614a92d8a68b49ac6fd52a18b6637ca834c2fd1bf1209e2d98dfe85f737b4aa98d28827306b40e881cd03aa37a49ad82fb1c09033683480cd1a5255449a240cd819a41a40e28ded01ba072c6f581d11bf2209c06280770d1a1bb4ad2955120d1033683480cd0192337c01e803f1bde37ec106826704ca18a418d8139269d43be2c48266a0d3559487790691bd143be0628ded1bee43bc6fa5069a0d23824ace820d254141a6694956f20d200f49ff8deea0d3209c83480dd035a567c03b80092719567e0308827035a037483490fb22f637ac16481cd1bf155969209345a68a0992413d5652482209aac0c6c10e6e1042ab2c265003a03148798826a48337dc9208df4904f06b469495a127124e3c1358def254237cc17c95651c1202241618df51bd237dcacf830b2592209c7008ded2b02037c0e1935b0cf956867038d2900c206b4062856b0b06) (q (ReplayFast.packedGroup 6 0x1b6621395548d2b1b7c6fc441d85a21d6c6f8877b1c020a1c2b58e07019a34a42d2854d083a37f42b784271c121a546f782950bba1244947469584da080c01e9555046e1b6434a441d9c0e15ac2d280050aaa10743c484951c111e262e688e4883b01bc20e80d28ef715ac002831f1c1215bc6fe84870f121076016841c8eb715ac16882d506c61714a8c46f19bee1354aaf95368dbf0eb46f646bb9bea50046f741c385a20a1c3f540cd819a37d20d6c589268e106a066cdf72afe4b846fd95391bd2058c70180cd099e13346fe81ad1c0903360e18e011c0610acaa98ded189e14ac0d68dfd289237fc24780cc8387070c6fa46b7831237aa357c473083e498a352c1bf03825622189ce07246643ba006cdf71bea0b04044958b01ba0be4036800506220c4c6f48e01001a33fca80935b011e48f43c48dbc801b03d4002846f2afa486c0068e088d0309ac07a8e010cf337dc189c2f906220c2c18983071bd254fc6fc45d98a7a159a18fc31f1be9142e2c193e2870f0f5c35d431f8916337c07a82cb895637dc07a92c91a9609362e582d083bf122c2ee41d185f20c749648df9073a0e1a0bbc0f523550036000802b003200b40498dff1c0e11e46fe85812805002e23780050a2204943ad4001800a00a401180310ef637f43578deb000211bc23f847908e638146ff8e0109e6113c7318558800300040068dec800300a401180011c12002cab98e04801b000470487910016381400681d102ee37a416580f903621ada000c00b1c0a00340e886af1bd61dec6fe81771bd20b2c07c8023005200146fa923d1c0200046f681b10e6234a4abd848f1bfe022c35b4001801638146fa81d102ee37a40008df1001a0b2c3bd8dfd0ade209a0e8c00b1c0a00343bd8dfd02ee37a42678e03000237c40058e050d5e37ac07c8023005207440d881291bda554c28c831f1a52077c7048dff0ade0f443408e010efa1ccc88595931bed074628581771bd200046f885d91bee0be433c8df90ef637f40058e050d5e37ac03182cb000a1a9c8ca81d10d4a09346fa83a9262e0e4c6f98339258e4752352c0011be21abc6f582cb1f6a1e9c6f98203069e37bc9b78df48cf305dc6f480011be20bf42ecc1771bd20b2c07c867d0a17002c70286af1bd6008c0148005011637fc24784f30d56034a099c4f30a2500060008d29005e4904132400182ee37a4099800b1c0a003416580f9005e000433c81bd1bf200bc957431f892e1b7a0efc48f21fd00063bd8dfd084e00040dcd28d00f104ce0058e05001a1abc6f5877b1bfa05dc6f482cb01f2008c014802f000a380434084891bda034c0d880ef1a5204cc2678e030a2a142c2798dff011619e2099c00b1c0a1abc6f5877b1bfa05dc6f482cb01f21adc352808b084637fc6fd84f321c100360118029000a035417d80d309123802005c02f001637c4378800b1be206e40bb8de9037e1dec6fe84d50d5e37ac08a8113059603e40178cdf24d21b0439b8133234a0224045800d1be637fc209856b04d216d418f8608826700bc09941b9801637c401781b903be04ce099856b04cd077e6fc877b1bfa03e40bb8de9037206fc26a82cb234a1e44704865f11a106e600581b91be1002e0bb8de900160bf42ec8df880171dec6fe81df1c1215bc0bb8de9037e135416580f90266002c8d245d98bb237b46fa877b1bfa1abc6f581771bd20b2c07c82f91bee0ea498b8df30112335c06e923b1a51335e0df84d50d6d17666fa877b1bfa077c704856f02ee37a466b82fb0266380417e85d91bf1335e3bd8dfd03be38242b78df502ee37a426a82cb104f49d49018df883bf05dc6f481bf0ef637f426a82cb01f2077c35b87918112022c4138df28d5f37d43c88e0924de37c40bb8de9036e021c3bd8dfd059603e40118029000a077c35780d301ea38042398df7256219f470282f905fa55146fc46af8f2238240bb8de9036e021c3bd8dfd00c60b2c2378491092e122c3578dff1c0a380439b83d109aa335c20547918ef637f49378df10ade05dc6f480f9004600a400292d5244a035417d813301a638046fa82fd091212146fc8df71c0a37fc1d492610f2148966fa81771bd249bc6f892251bee0bf46fc92d5000a4912912c77b244a37f296ac77b1bfa12049378df10ade05dc6f481b7010e0b2c07c82f90cfa04ce3bd8dfd02ee37a407c80230052001406a82fb01a6380424484851c0a04cc6ff526f805e099c017926f255f553c132526f82ee05c4957802f24de0bec7008df504ca070c96482e7064e34a41da80dd1bd949be703858303721dec6fe8e09244b12040bb8de9010e06dc07c82cb0cf91dee0bb8de90ef648946f88df705fa37e417c80051bea49161d48398a44b06e43bd479b818e443a3bdd29d092638140bb8de908de06fc2438e0105f603e4165848d1bfe022c33e41b9805e1bc20bbc029004600140dc80d302ee37e46fa8df7061a0ea47f94763861a37da2ecd2d51bed06e606381771bf237d4aad82d482ef48946f88065021a37ac04382cb037205dc0ef85d908de125424886af1bfa37fc3a2879a8bb305dc088810f19be17642bc8e068d7b1b748ca827a8bb317740bb41df804600a400280d505f6034c2458e0082ef04346f581b9244a37c416580f9004600a40028e0902ee035417d80d31c02121c2448dfd1c0a) (ReplayFast.packedGroup 6 0xf0a006d00105123e82004c08d06c20022005c0e705320b42004c0a72665001622180038b864bd2000c00105f200246f8813b1bd2000c006915f1bde51acaca40019bea00246f88003027637a400681271bf200046f9946b0dc100060938df9001237c4002813b1bd20334694800b001a03540008215001e37ac87d8037007a37bc14a823c824f003407a8e01001237c4002813b1bd203346948003017a02ec06a82c92a92382403b868d247e513a007d37d23324c32004cdf7027637a40668d290016003406a80091bde00f400182c51bf237d41d482bf1be6001400082cf052e381c00782f921f637ac0d5937c801f0cdc32281668013000c1628df91bea0ea415f9576800b000c0668d29000a37c416282bf04da37d46fc8df31bde37dc1d49574800b000c05e800d018203346948005001237e4acb8df51c0219e410b4009800602f4004400b801a03c46fa40038006002c6fe800d018e0b1c23b84711c1237fc1ef92791c0d002e09d8de9001a0334239847f1c024d9c0058e048007003c0018df10013553c09d8de9001a03540668d2904ca09ac6fa8e0701ea03c42c48e011bda37f40938730800737d4001800f027637a400680d5019a34a40788ded03621b8c6fb82f90752002404480872a95002609d8de9001a03c46f681b101ea380406a80c7019a34a4030873d22f61a3401f825d00fd000e007813b1bd2003406a80c7019a34a4030826d1bea381c6f78df701ea03c41d48e011bda06c4004873d23261a348c7877f04ee37ec00380030cfa09543be825a801304ec6f4800d01e237b40d88089010e55340044277801a035406380cd1a521dfc03c825d9bf6109c12dd26b1bf9003e09d8de9001a035406380cd1a5201846fc81bd1bea03d4700825d1be20bf412d8e07001e37ba12ecdf504ba37e410bc0cd1a52457c6f7803d001a1a0409d8de901ea38040de80d500c20994a298e07042e37cc2c3956d0d2255ba12ec25d1be209dc163d56b00190a6e106934e84ef033433c8d2884bb0be409d8de91bf206f400680d5018e0334694806104b637bc7038df501ea3804007c0090e7a464c33e868d234e000c007877f00f209846fd84270ad614346fe4009801a03d4700813b1bd203540668d29011200246f9812b0eca442c6fd86930efd04ee6fa8001000a04ec12e87631bf10976006825d1bfa0004002813b24120be4063829b1be209dc2b793fe84ef003406a80cd1a520b1412d8def01e237b40d9806125e637ec703876504ee37ca14dc001000a554409d425daae20034ab58001000a04ec00680c7019a337c12e8e091bea03c40b7831506123d142c08e0684bb37d40668d291c0610c400080050276003406a80c70186030466f80f102de0c5418495791e8a4b5c3469189006a00dc03c4259890a1b1a0e1c51521ed033e1069352801b37d4703800d019e37c42c48312819f033c6fa800d00de001416a87db01a5033e12c8df3040e0afc0668d291bee033c70082fb1bea0034030846f092612547028e09038654ec0df8de88387022435686f3038509660668d2904b209b435d4259819e380417d8df5001a01bc20e80051bee097490f825908de124c24684951bde38146ff8e090406022ca0282c722c60a6c3d3425d9bee033c70082fb1bea0034037841d1c0e03346948061000a37cc04482bf0d06458c12e80d308de124c3568e05053754ec9f78de884bb024c402857b0b0216fa12cd4011be9033e6fa80051c0e003424382591be2033c037921f1be6081c257831f1c12334c20e82cf286a0a1c12e86dd232a1faa12ec2cf019a34a412e87dd1bde0be41528df71ab60cda12cc58927c5033e006848719be0744168400d99be003416580ce83a312ac8ec84ae819f00346fe841d000a38040678dff04b237cc048921f243637c41da806b1bd20334694829b0ce60b140e8429b836206f434a42599bfa10740668d291c02033c6ff920b0e6a458c16a82591be20afc3ee829b0ce60be4aa08de884b309d4067800d1c0e001412c850b0b7d033e70080cf05a90ed60029423243d033e00680050126486c6f88dfd083a033c70480d300d637a4950829b88e6033469482fb00c237dc1d48df9268a0bf413bd56d04a3469c3ee40cf88e60334694842705f6107403082c7019e09b46f78df7076a0ea46f68df9036650046f9946f2ada463c09c41d1aab637e2067c0cd1a520bec46e407ba8a6457c15d400d80f60b4423780cd1a5201840008005050e033c32d82d505360aa46f98def011208141368df11bee43c41d48ded035637e406e81b3001a0b0435682650de6557413b86b6819f0b5466f825080f710746fe80cd1a52337c0678e0100f60b4416a84911bfe482c39b86970db200f46f782a904a101ee6fe80cd1a52033c7008cdf1c1207446ff848f1c0a01ec6f993fd05aa09466a58df683a337f40668d29019e3804703843b0f261262067c41d08de033c0658e07019a34a4002831f259248c42428e0905a238146ff836303a200fc01e8dfb1bde157c15488450b55074614392c903a237c41288def271a1de46f94251a80a094436f41d187a21bc4209872f0e66465488587190eb60be435281d1026237a23adc26528a633620e8c6a503a20c741648df88de3000400286f08dbf0a1ca0282030dba08dc8ca854d0b561fac6b4829b1be5)))) (q (q (ReplayFast.packedGroup 6 0x3986672820d04ca0a1c17c925b24a21edc730804f21e603041068069271209943de918b0afa18a4a9494a5062e3c9415080ef018e1edc121855f08da4b0c2db4e6185924bf47aa901d25f605647464ce5850e02ec92d8efb05923bb46729491029a4072672d25b24a21edc77a8ed91c1605646728e609ddb3bec164804f2712083413287bd23160a84143857d0c52496c928952909be464477691df062e05a485185b6a3230b2405d925b24a21edca48813f25fa3d547468ce58082339277dd25b1df6052c80b518ba96e4e228bdc4df009e43cc9c4857d041a099431480ef018e031406092512a5201a418d82431e4a1684819c5130a56318a7fed03305863ff2886c1bf09aa44348bd4f6d836206f47b64e13810a022c70950a3812618241f28ece89df13bc24792c2993f3ce48298f691c8e06dc02186a0881f428c2079096993b0d7c1a94b29899a2ca464e8bd923d2327a85bc615231542ae72e90b721123b3485580db0592480a843c3cb1e5540be26784cd205d420684084d5099a41fa840d081099e421a795c06709024642792c6091cd312f47344ed783e21262734c4bb0069383e02782430a76518217fcf151e4a383c76b8e6905fe3caa901c04124054d6e97d8e909463138c51847bd841a1ef41215355890256040985353850e1f929a3c04f04854d163eb951d0acd4cfe12d849126214cce02a824284f3081c15f8278a663031c0628510a62f17142a5827f0b7148061af82812401045e25e8116a5ff4c0496d5101812244028bec08722f9487626683ae83a303d4168848b03a20b528d5d21d2356259296ac535045e154a963c35d06a53e362738aa09dbf06d40df8ede9d9f01a402694aa9cbf3b3c7c681e11cbd36e66dc89df045608bc53352b9823e068a950c44b25414ac61ca8ead1e354abe065844b09f613f495486030b7d4a8628284faa4431ad49109426a5070a04a0d4d739ae63422940c4cb099a3c228e0c46904961192725c22f1c96470293cc22f0eb549de2248002a4eb05c4922421f84fe152c10f526f8b52200246ec8dd0741498e1b692bb2919498630b8ddaa4ab493c5e5525181d6461a926c37323714916a0483a0a4831244227514f8caa121c8a751b9874246e48d9523f8f6a0aca919c35f06c60e5a90dc017004601a490d5231828e14b2905d20b0da148be3168336a44b017493b521da35648ba90dc12302d5482e8bf83aea35746ac9058976a4234464a8e520b87022512904c0d72505480e238809aa3b30de41b98ad6a3ab4bfc57e51d195da451c56c433f86da0cfa8d5c37306da25528d3c96f06e6257a8d2c3732855466616282c11f89464e347807697732ee4a99410f821e56628c5c6170c222e4a702c1af1c0946260d79354a2f711fc9dd5131836204c2222c44529c93a4e1b28e929a5f0d946974f438c063d0a35dc5f70d7544a633694c8a20b11ccab250ff81da502a166c0f5059943ee046921ca1ef035ca3450ef899650ca0f4c32f03d1008601680209f6b170495c4191839606427d9c0e92985065e04781969f4f0d849994f6385ce48427a1c4bb24a1008600c802083ff19b40ff4e09a206105423442b7856e16da703c0592209381606c81dc875f06dca3f43a7874e0ebc32e47f58bfe1fd2701d12920ad1aee2fe86050d7538066db925920cd37fe24d85e69bfb067423445758c46101c29a82550ae937ee1c08d449bf31894a7794169bef1bec1494df58e6e1aba378c3650de137ce9c783529197098c10f47b19996232c3d84df183e213aca2d48d58cda0d9446a831e9bdf1a143184ded82323e9a6f5c5cf218537a630886311b7a1e8266fc5cf19bd36f63928fec9b2f172c98f4d8d8b421922122c05d048935c61fa83f900ae11a26a5c5c7088a0fc42354d2985c6044ca1b4d1b836a06cc3d44ce98bba16da66fcfb30bbd0c262e783088ddf02243774cd980b60fe266bd1410e3e473a669c283043d2d8e6cb8768937b08bc6cb885c8ab7156c2d248dda26a0c02413c379285517662e085d88f1f0b843c748058bce1a1c38247a7846a1e4e3b591411b191e4629985e9276e16e23c4c2170eff180c732477d845e26f23bdce7f1e8e388497c8ee48ecb144c0c0839a8ec7082c6b290c311591d6e16d8d1a842b14f410b85c70bb24f5c02a829f0429063e0c4818f039e13da39ad2d7221d1cc60d88ce8805f00bc0198efd1b460fe2379c66d27bd1bc6197939481731cbc347840b017201e2371c36d0702301a370c47b087d1b7e0d3805303491b6602c805503511b261af828129b6009c6b846c78b8a35a2057c053015d1aee96b841884af095c2cf46b796a62d8a356d13117591a962de82bb09224fea34ac50724a91a0e2e1944a8d0300cc14246798a96085a339cd9b201e10b480545878b9e4f2c428457b8b8a0a041af82ba8a1b4744318450b8e3e52dc3878275067912661b381a4892b3d8c2f0443b9e86178220ec093091e4dd2006c00d1c750efe329865b077d0f7e1ae83c0876b0b8c99f431f8cda0d9499843138b9612aa184c53525010a6e036829a85170a2c17dd24d05e10b2e2e48566858f1734a0d42958606133489b41758d9205d2144d4b704ef17342f0425d823e23c212dc5c5050216f210bc4492579085605680e9223904ee07480ac824f172c8c540cd8c0a17f4192400f86ca) (q (ReplayFast.packedGroup 6 0x6b43db84110aca03b491d82d121e60e741438363003601341d6814d02be443c0688487091a124c240838b0356062464f82fe89030d8c1e086530b6d0eb6143800d221e06b4324839d0b2e165405d8487091a124c1d68e5f02d214ac18e8c6321123e2472e8ecd0382114a1d6c649028a0eb40fe81ef064e34a476882ff18c6018c2404565801a06b480a4481a15642ba208d10f018e502a006d557003a09940b1814b02ba055c17c832f08221edc00080bb035a159491d82b3001a1edc88790df09261dec29589c114bd10462ca84810cb61042240c4812aae00748bc87b702c605740ab85950b1a194c208458d8bf219742c685c521a916362fc865d0356181c1aa88e10a5a170c4c444818902555c00e916f060e0992240c6570b2a104688192f4881f48ec15e40cf87f20fdc2e394728177014487983d70f350006027820d21e6031c9c48001035a49ac7074001881e01a4027820d2a52099487980c1271200042c685831c1e18a405d823d050e033c17c92510f6e055c0b18f291f12397497d8ecc881f083402790f3271200042c18e0f00d254a413280c10c52163405d840f24a23da4027823d050e0be43db8f0725f6391a207d3890002160c20781591d41103e9c480010b0641c4067d25b009e43cc00093890b1a160c10682650c520304a948069019e3c94183901482634cac2708c1c819f01a4027820d2a52099487980c109be4e2431480010b1a03bc063858324a2383c05d823d018a033c1ee8ecf02d20ccc05e40cf89be0c1c17182e721fa05a43eb909318c502ee18d8f252b190006106804f04ca43cc9c4856b01de035492d92510f6e54a403487bd0afa02ecac8800122f604c4067840f1dde1abc705440f88e610942678411231e0a863a584a0819f18a42b582f901aa031c06282a11dba3dc470d8f87099e0f2c21080850902443479593b11f063db47968511294a4ef406784f0854318a42b582f901aa031c06282a10a224ef4067867d099e549c3608737081e1204a2b8cfe881f425c210840e8cfb15ac7938e0d1e2202142109087036606bc78592731da50a8626f852b0542132c23f8c4f1186108467f8f1085433c8c8598e57099e12040428cfe8263013c87980ef0262496c81541318f6e496c71a804f2712083413287bd000245ec92d925102623b6c1508ef1027e114c74842a18262013c106826524b64e243de82430b420a840d98ef12922406a150c001009e43cc9c480690182083413287bd0afa18a407780c7018a4944a948edb0636393a098d25b24a23d64106826505f24be40988ebd02ae417a098c04f21e60354106826505f202ec92d92f90362018c04284770e7a1a64748804f041a09949c487bd2b22055c3f2828725b6412a000c0010262055c0ac9058826300043db81311ca6058c71f41318262000415080bb009e43cc9c480690182083413287bd0afa18a417c80d524a254a404287291cda3dfc07d84770cfa06f40df8f6b0d563dea394c13100020a84031804f041a099487993890f7a564405d82f901aa06c497c8ebd1d4e11dc0219353013504c600082a1009e43cc106826505f203bc92887b71ca242747bb81591d6a4d4c97d40018542013c3db820d04ca43cc9c487bd2b220be4077925100021ca409881631f023954761823d050e4bea098c04f21e64e2410682650f7a1edc07795910002390402790f3271201a4060820d04ca1ef4a94925101aa03bc17c86290afa02ecac882a100021ca404281311cde3e1c07d84810cfa06fc7b686ab1f0504c60429251041a013c13282f921e603bc06a87b7165212049a98130965306c433e80fb1d3d1ca6038815702b23802000c2a10176013c8799389041a09942b580d524b649443db80008d570c5c79286aa8d5f1abc394872f0a9a1a6c91a828725b50006027800102b240fc7ae8e37204a06c4042841f210d000617c82430a9a2ca40008e151c6637d43c64b2988e602143948f571d1e06c4a9242a1809e43cc9c4820d04ca1ef42b580ef24b61edc59482a11c163bcc121855f1dde335498086ae8e53010c20f83cb0d5e1ca41f74b2985423c640b18efe8543496c0a5814d202102ee106826505f2496c92887b701761f9414382a116523bc40a6902c965340b47ac8e3502b24d6a150d25b01763ff402790f3271201a4060820d04ca1ef42be87e5054218a407780c7018a4944a94822109be396c91b85a1019e16dc6728e4f23d61134289852b16520b2480d4b299652429a72dc04f2712083413287bd2742137c92d80bb1ffa013c879938900d2030410682650f7a15f43f282a10c5203bc06380c524a254a42db8ce51c9e0c6c78f82c91e11393e26f8f2520653396106804f04ca4e2431492512a5252448ef8317214605a2067c4df01820b8c79280bd98c61aac29540bb8fca02ec02790f32712083413287bd0ad60be407792510f6e0a1c67280cf017a04c47278f8b02b2090c73a855f01f63dd46fa812a9c9f1edc928804f21e603bc106826505f20a1c09893890ad6393c0ab815920e5393e17c82430abe396c97d878d1c9e37d66fa86c09cb7000475892ff0d5d04c68588f871cb6056497d8ec8817b02f405d82f9099e04c436087370822501c2129351212d033e672804f21e64e2410682650f7a02ec2b582f901de496c73084cf26aa109421080cf2045) (ReplayFast.packedGroup 6 0x3a3a19ec33d0f1e16746fd478f92fa0cf65e28b7518ca0cf445382e10f1e138c30884c31bb62c423c7c3810c224c9c3d487970f2a13fc3878709228e52540b8827509f212cc3c785351d4e52cc6b787791d813a9e3c48b0e867b2f144538c6505c2184419e84c31bb62c4a632cb75178a229c56d94b313c92dd65e288a716ee0e046778c6718b2546c8ac85cd16e9229e6358b7d1636185c1708ddb295204645538c65114e312a5e2cbc7169e2bbc5e5861d05b2399c6ed8a7912b204645e288a7177d3a463d986631a121734636927718913a3e8a3949502e209d43c48c489bf725644c28947070245642e68dfb130249dc4bc4c5b8f422f0e39291ce96eb150c3418c44867b2dd45e1833d0702317a19ec2e10c2e18bc3cb870f067a09d462f939f0b9a31046778c5b0a864d7246ac1f7274623548944e8d8c6246cc30b8b7c9ceb176c06946e39cea1b8c5af4731807a1cc2371ce750dc62eba73ad25506da493c5be4c9f993e4bd2705c1791c1539be113822b1629398673089ce9cdb37fca224e69a752397e08c8e5e9cc708d43ad4e61846a26e272fcd8911e1396e1b380ab2361228e1b388a29caf53a439a4e559632369458b459d9306138c4bd4017802e1672728c017220102ee00b80ba9c9f005c7924e4d802e39a2703c0171c0d38fe00b92ae9c6f005c95842b7802e0ada46ac01711a9107600b841c805f005c0174545802e1512004c017001138d600b91849c67005c9a74177802e05da714c01729bd389600b94dc84fb005c13e4e1b802e471a70ac0172645143e00b850e9c1f005c9164e0d802e46026c9c0171b25382e00b93aa9c03005ca4f4197802e065a6fac0171f4d07b600b81ec9baf005c9724da3802e4ab26bfc0171cc535ee00b91ea9ae3005c7564d6d802e3aca6b3c0171b45359600b93769ac7005c90f4d57802e4c6269bc017255134a600b92aa9a0f005c91e40d3802e034a01ac017006933fea54893099cb111c66c4c9fa206167a0c6c18d09f5313e00b80ab11e25114973918303512cbe2a1938096530d94a1f48b184ea16e2456c5cb1ad1229e0f888f09147172c05582ba8b1f0d7c2c7489f850238a412d40b381664f3402a85d889b70d8426d8ff4913b35c488e4895912a0d3c73248958b86112410b85bb0a864a4a41cd32f293a180c41c486389c6315a427c4970a210d2e00b85c127e2536429e92430696085241cc449042e51e427d434b842e0fcc141834b1e49205e7f28c688ff7005c734943d00691f964668d7f0b5e23223eac01724a51ef62718b108f7310ec1d1479b8b864f7a163c275058d082e22485c3265e13ec86c84bd031101ae0be92b8802f082c00b8335113a01ac105477b8cda07f41e0472989fe34da36dc5cd1cf1082e10591c88d1319b41b286da8417359444e8729002e07f410588950d121e5c8a0877b11623cc408c8839063e44e4431838b05e60b64427477b8d121e5c8a0820b002e19b41978839109e39c43ea881706ca4ebc3de476384aa0ec22b8c36305fb171432e40c386ca01be336860d0b821972036c49b1e6501ae275877a80d30d8479a405f88e6102a012d13f1b09008e3b59141299e217200bc02301860ccc105806f00da35943fd8839002e08bc44f80250c5214ec2cf85cd204e37ba012c02301860ccc6b2820b0ff620e400b85a9041608bc44f8227102e17241108d6300da01aca5094730c0a17f4451832d0c26393200bc023018620e41998d6504161fec17c8017004a0bf43f288a31b0a184c3cb879d0ed645043b982f1235e17bc16b82dd05be218c456805f100208f43b1857100d215ca3b1c5cd250501a610588a30ade1d8c1b5930a80bf082c3fd88390f7201bc036806b00d2017c00b8025113e090c96a8fb71b163e4c772803f07961e6c33a86b924d11f96105862928321ef6a51889e85fb358c01180c310720ccc6b2820b0b5218a417e82f10e0e1e84813863085fb01b403582d70bd6404a061c20b0f7a229c3fd884f018601b403482fd0fca0b54a4c47e58416213c41c82d90ff6358c00b80250442090c6c18d570dfe228c384900511590bf641c820b0ff6005c012889505fa08841218d831aae1c1445186e921710bf6011864504161fec6b180c300de01b403582d505fa08bc44f8d570fca228a17ec06d00d63b8493f82fd1f1d27068408f0e91870b64930489b86ce02ac2e582bc911f0d9c2e48d5a8feb135477a40b5816a01e23f2c2551dce3f242678fcc8f7b48bc011477b80d601a43bd816c8f3715bc6874329a82a3c0a011c79b116204641948d65041601b403580690046005c41c812302da137c44d888f112a185479b93b310c60b640c0884f0fea39923cdc06b00da1e6c191836b03b2358c1948d6504162254394931c8f3707641948d650416358c427872923c642f23bdc1f124351ca627384e311290ca6036806b0e521fd41948e1f165d1ca66bd8d631ace082c73d806f00da17342e78d6d11451ac630b8dee8d5f1a0c301932e8d574204786467d83e642b22cec6071cd2165e14183588b2b016c790458f85024cd41ab82e312490d463048351043915962b28ddf27d642822c6c6050c02181c9fa859c8acb1ac4a848dd689033e543228f9e8823440c47243ad8a8208342b142ff809a43ca0d6c9c11c4902ee0478d06801b00342c785950176))) (q (ReplayFast.packedGroup 6 0x462e32e81ab03e219ba669c8010bda334a8c2d33b1f45460e142941aa11f171c847518184fe1a928bdc5c10a7a423a8bcce151c9d45ce048808d018253aa8b7c15d28c545962a18c9ea29f110c069512b87e215a2773c0551dcd44367bf85aaa20f180c2db51018b8209a42f683aca17b11249ec50b39afe11a2847cf770acd31de8eb908f034d205e63b8816a16316e42dd8549089d1b5e36b91929eef0f741d946818faa1a0401a4b759eee02443ea8b75006942be24b8ce8a15b0cfc85590ba97b3138c5ec4bdd97ba543ca9550ab84ea429e0b88788a1470fc401a50a1a0f6430c27f85cd0d5e42762e7898ca13713fc84bc5cd0d5d424e2a1935d21aa166a843c353073242061a981cd06b141ce3378d57034d3ff64c88ffd12d116b62a585aca0d3453c20d505f9bae11a2118d1f1046140fe81f838106f22ec281fcb5106e62d822d6c7d50b5a02447bb5033a77e393427c502b830212ec22684fc9fc71524340c6811f912f765f68c3106da2e8a2d6c5b10b5a3f8a5a9c04b26d11ade5ee86b707022d4c5d9502789ce4a7a809c285257931de1f68c8896ff31dc5bf837918114016334864a9ffb0de44a44ff78b0616e27f3c2851f013f96226946499bf186466f4fe38a923ddc88385dc9f93111c95e4eb79d6e13e27d7c3bb28f53e9e2e282bc9f27111c9474ddf8a6214b407a848909550ade29e85c1056d1dde3bb936a9b9337247c9842f0856377a7c9cdcf086242527c7c03107f13e366d39037084e40b26e4d09b215e10b46f14d119f5e37247f3451b8a3634427c1d10326e623922f6d4530bda506a7b5cf831b1d346668c8f6a9f1717646eb928e9f0f007c20c4d11a0b234446db4f839faa109c7ec4f81918a16e27bfd1030b0223927bdcf770bba23142a491069eef16e42dd80930fa93dd67e694311f3d1616a45858521bd3b2e806900b0846366a2c2c58525ad1dde3bb8eca9edb12242964e039c063db4a2c8db48a37146c6da84251b61146e214851a9ee336ec835842720b93dae7b5904e9edb3fdc20f8dae9ed736dc21190589ebb0fb425a91649eb31b9413943c1878e0f048ff839a9eaf39347aacd570dbd15162a28e1a9e9f42dc3184f378c621e8479ac72529593cc6048808d05753cb63db8d8e9e5708848cf4f2780721a823dec4e70f793c9631685a886ef1edc97082bc8607139ca8d412986ee04a41814f2389e6073c8b945698b8e51c42b44f21845e360a455c8ab20d2523a78fc8f11e3346f444d4f1184aa2c22787d4451bae049a6e9cdd32a1608ac52a450181ae1402768d5071da119f61b1867c805f00ac0174d679c26359a759c66d2255227e1af889e9c2714fc7594319810e384a087c319021d0a5630d82948d4b1a942dc4197833a065a786c6692a2138a60468e288a03010ca1041bb837614026fcc5a11bf100be00e802e9e170754a704f098b8a535a781c5c123f507d62e281f49dff3e34563427da9da09f26c9ceaf1b253bee2e385629deb0de4824486389ce218a779c1f7269a041ca3d4eef8ca6195415a4eed83aa0e6a773c2a726113b8633691ba9dbb07f40b74edb82de04140b64ed982fa00d25c6c4e317193b4e0c28ed309f6181c9814ed3830a13f25ddd531177516362fd858c9da30d846b88fe29d9f07ec0694ec9a64e307a760c2271431136e31684da82ab05540ad83c09d7b0d9c9d74eb387e2539a193c111064d3ac619783249d5b015402c81aa83db07b40d541358a76505c1eb8e86822f04d408f81169d4f19b486b43ab9c9a13da1d2c3a507553a46183831b02d53a3e967852e83d707ac0b24df38caa37ca746c4e3182d31966328068848300cc00f82409cab484c51c4dfb8dbe02c4a3d4da982d205b402690e29adf0d940d54d43937e275266bc05703550e461c880d298cf0f5c74245118a22073c27e409d88d213dc04e8e4c85730ad499982b898cb36a43a84c4185c60e2c6a18d7c87bf0e2c1ef4bc599ae46ba3c7c3730f1d2286131934a822f05fc08b478fa27e4c9a394c35f27c9136e3c78c6511422f1419e84db1262399c48e44db9ade3104224949d0e52136a620cc431882319a6b7cb131cce2a7a620c1f706ba31040c086df28f63c1405880e70d11319e0fb866d0c2201b42984c6598ca1e3c746833d0f3a1a1c633898105020a22633c79d0d0e23a2632c33d178a22846338c6518860a0445182210e863952633d3a306ba171414086f3208e17ec2fb8353267e368a632d4fd0b8a0a04a0990471add22865bb878f067a2f14746879722822c544508f4f15452286746897f11421714140904718ca319ca098d6f8bb6368c0698179244d31963ca90c11a7613fc4648c588f1f1e3c6354bc5978a31944c28de912cd31966b78c65178a0cf46fd8de917fd37ee0c08361236637ec57f8e6715123a3c1b5828106ad3a3e8d987952182430c68485cd2826300a6fdc795218206040108361199613fc99686071fc63c6c0e386df002d35be6328bc5067a30041bc8c4518b2314427187a909fe5272632cbc5067a31ac746879722822c6ca5493a9154e04646258ccf18bd2f165bb8b7d067a2f145368e6715b52f165be86111bde17342e7941316f12dd622685b6914f02ac0d3478f9636528c512459d823205c424c400f8cda07dc007433d867a2f245bd8c710702187462e8e910e2a) (q (ReplayFast.packedGroup 6 0xc1c18d81eb1d9e059205ec06f1e4a18d43d087250a76026c16585c9002e18a43068eeb25a6015c15e865506ce25a44c883a30ffe39e40ec849b0b9a0d4429740b39e4a14ec04d82cb002e18a430682e321424b4a04dc09b002e3c94314862d0b8220042ec8f7f017a02cc4318c630c2207c42bf8def0b9a2cba059c62d002e3c9431480bd10023dfc31a879d0f421a1c39281971b1202ca0cbc06f1e4a005c04d86350f3a1a1c4008f7f0c52065c0f88c0c817b176488c88010c1a45ec17180bc81673c9403785c1059e176477e91190136005c31480b2832f170416785d91dfa446460580b38afe2cbc2e685db050a3e2c02893830d52353c0cb409b9e4a1764400801700de3dfc04d84e712f1026e16785c10c52241404d82e3165e1b6c4c8409b8c6a1e84392879d0dd202cc2e086290a76183477592d3006e01444b48933132225e43ff83a30936127424f84dd1cf2346c7c6836b06f6197c2e692c10b6e092427792231c72206c04d43ab9bae0eaa36bd1bd26091aa60908cd68bdb3db4298457fa0564e1c3a8438f896a4fa21a8c4ef0b6d0cb684e8e7886530d9419786a88647098c1964191a29635f49c7819085db0cbc0f79206846f07dc1b28dfa83d342d49a241919a820c8a0c5c2e5119505be11391e880df01bc2ec853d29b220042e080170c1a18b477e91190652062c1b183770b520bb401381e902de1a9414c92cf0b821834276816d03223ebc86b416f9a5e4b3c276816f02da048409b919083d3170469783630bb2536415e888711ca39d40f2838e83170ca42ec91191dfa14f440085c1002e1834316818b0b5218a40f49239242e0b4411b80bd27f20e2c43d858311c908de07383511ade0a149f685bc83d3005c400862d0b5218a42ec91190a7a18340f480bd05c63dda0f4c62d00de13b40c5801710020ca431685a90bb2446477e860d0b82200429e835103d20a140908f8a83170ca42ec91191dfa01bc29e88010b82005c306862d24223c94314818b06a215fc16883a7050a0314a0d8583187608dc192418ba23214f430680bd05c635f430490cd031515fe27681e98c1a1704400853d06a218a4a6c81e90afe07e473a85b724ae2cbc225910e8aff17640b7828500a23e2a1a8c62905c60e2c6be887b0c12160c27a85b685db2624037c5c10c1a4444194862d00de137c2e0860d1d4e1764a6c88010de6484405e8fe500a23b72037c5c10c1a44442e0860d1d4e01bc1ae82ed0bb22414194866d0a7a536440080170c5a16a47f2862900a244345978583228a4b6474784ff04ae2642194c32f002d0bb631688010bb202f629e85c10b523bf48c185db27f20a142de401786522e0c1948b810b8202f43068ea706a207d413a94d90bb2005c19482ed13c627844e48d4913e10bb61768351817a0ca4316835113cd0ca62bf8329145115fe2bf83290c2e27442618fbe8b3b0b841a1457f8b8202f43068ea70afe185c31787a10e4a302c7f68c7e8aff170405e860d0c2e18bc3cb94d90bb2005c387832913ee28bc9cf83bb858e52521dcc27528350ede57e8af9119e2bb200bcea706c2060481585951ada005c34a8e36865315fc05e8367275e0bb436b862d100217b4194866f004e176430b8367275e18c43cb870f0b9234bc96f83b922da2f648e1859d228d0ca62ec80bd0afe20042f6861706ce4ebc31882ed0f2e45042e486d70c1a18b43378d2f25be0ee41948e2709310ca669792df09da4ca47ba83b7074e0ca21dcc3bb07724512176c0bd06ce1724306862d22220cdc17688010bb217b471e457f8c5a02f41a886d70c2e18c43cb91411ce22aaa1a8c53d100217b42ec94d90b8218347538337059e2d4c8a284df0b52446477e805122a61edc96f80eb1bae00d47c5853111ca0f6c32a857f06a2069a36bc6d71bed38f6013839506ee409c8c24df78c5a02f43de82ed866e20042f685d90b8218345a98367004e0ddc2d491191dfa0bb48a281f5237a002c16a81ab27364fb42bf92f496a70cdc40085ed0bb20b3c88c8efd20224514028815916a63e2c1b082848daf170405e860d1d4e2c7a05ec9491312185c3188797228224cc16c80bd0c1a241474494f9123d18ae6fb8704846f543475b40bd900217b431683370bb208dc1f8853d017a344c2e094d90c1a18ac3bc91bb072a137c995902710c646e436b81d906ee460476d80348c571124341821704fe00d472684fd0226393c2bc862a8daf176440085a90ad61b5c14b9008831b1124341825b19d2125c068818c8ef30d7c14086a48daf3f4414391c9200646143bc4237930e18b405e85d91e120e54143880129b2153490883370bda3ff47f2805100ae3e8c7e88e9b008a080c8c28dad1c7a08dc06b86d69fcb446477e83f71c9a3f928e4c7b725c20aca784cf092143015c2bd4f259e4a2002669c1cf01a502f62ec88010a7a18b48508337059e02f48e483f107e61a0c2bf8cd3072a46ac8044cd38a7a53643068d7119a6393a8e4c5d9100217b4167862d066e24148a292df1fe63ff480440bd90020b3c2f6862d066e1764484914525be454c07591bb09be02f28ddd1bb0c69334e1748cd2a143170429e90a1238e3ae431891bb8f421c948dd51c788921a0c6749563091647028ddc99d12da3fb44a550a1930e26447fe90a0a327027c05291919cea2dd2813d0270dc5) (ReplayFast.packedGroup 6 0x26ec8948163029e16ac6768cf519ba33ec11787308f9b33ac094866d04260d94316854d0b86490c3e690d909fe26ec289836b12ad144e2fd83652606003ca0892170a2526ee336836524864e8c776800f23fe485c2d58e0f02aa348a36dc36b0db641ec5604957a0f61b6c59c47cd825201b4440421383da08843a182128eff00cc6984491a08e368a109cb1f03da2d4c0f6854d025207dc1b28ead0486083c1098033274608841658da50b8a415498b85bd208e17e459184911cea1a542274689a27237b49f9457f8f2215422a9c9bb16810ede6a08df4832f18b40cb918c859708fc0f64279a2b2426c3d4417587d2154a094c57f025205d413c857f0596467c11083b706be0a04200857b107202340548d711b2635ac34443b7a952185c31887a10e4a2b5c48d42798c2e18c43d08725125e3fb44a04175825224ac2bf94a90596251448b89550f9a0a048d9874310721e8411087251b3104a60ba83b70efe15fc30b86310f421c943ca87090f2e1c3c46182d9050e0b2c8d5827912ae42b409449579fda259213cc6170c621e54860897712ae09e4a71477f9e9e1e84392877f0afe46ac1cf477f8afe25121dbc57f059633ac31887970f2a1e8438790c10e4a24ac3bf83b7295a2bca1dbc449215a2bf481a8c9f076d1dfe5868aed23a22c1463d81710efd05d62bf82cb1a1618c43ca87a121821c940ba94a92a5e245c54a8ad79fda24a254aca9914ee2a5413cc54318f505d62bf8d0b0c621e843928797059605d413c8b050afe46ac6f342798e1e24bc8568fed15f905d656c8aeb239e2b5a094c95d132642ec19f93e7025209e407e81749b3315ec57c80a91ae1362605483f89adb356484d8cca9a830a0c6c94d0b8c22185c6858cea8aff15fc6a04d4fa9462422465c5cb276a44442fd85f7122915fe465857e868705c413a83429a83232c4a04d0ba95229d264fc5cd0005313e2e69412913f112412d889f0c061b6a48ac28126164cfc9a48da29197232c8d987972282253449c8f211215232e16585c3119644442fb866d06c6434466b91b30f2e45044a589371e422422465c2cb122a150c46582cb189e31ec64f48cb8b861bcc2fc88cb19af1a0c99785cd2351327e48c8e67125931ee8d987970e1e4e7ca4a85cd04ea4d7248ac2cb122a170c37985f7238e232e4658936922b313c2a68c7b2952245263dc93d19de24b2627c9171cce24aa48ac917122a100c8cf4b758502421a5a9c2210e850a56860870905292cbe1718af88ae717442b94b2184ea3fa257ccd9926152ab62e694b694b3150c70d49bba9522b223f4cd3b09961fa2467c0ef0955232ea548920856f536415b489586ce313a0c5c547031520e62a48fc8903719b4747409d818202721a5c60d06951a962e286a48ff74efc3fd46db912a20e2354c0c71c7d1a260738e288313062451444ef845e467a18dc4ef12650ad616c82db13c107b615a81ed0636528c517457fa946244a15ac1ed002e322a0f6c1ed056a0c6c34482b50d5107b60f683b50afd1aa600b8c80876b1714200857b1a5e023405283b51b464cfc30287d502fa4cd215ac1ed056a15fa344cbcf296628a2277c01709de262a2bfc57f09de0c6a2bfc017131513bea51890486370c6c593449d865e0f7a18dc31b163d0ed6140889f244e1ca42488e0a863707b449982b5802e415415a862d06350ad682a85f70b8a46cc3ce8687056a0ed41448f80876b07dc1b18299269a069c8d6831f02b63b84683912886a317141409311222639d47c042b5a0aa17141b18689001e100415a91ad07363c14a5e431b865e16ac68641ed83da0ed424e41ed83da127400b83511cce26ec733831a86a3296417c835123661e5c3b5822b10a24f043ce86e90dee130473c828d0ffe474c13985d50f46492c3ee42cb8596241224ec017093a322a26ec5eb0f064504744449d83da005c556898b23661e5c8a08a2b18f6532c5e89213164107b60f68017145e0d4651589bb1cce27420f6c1ed002e0d441dacab329522c9a1a8cb47174e2b3c73887070f42524a0f6c01723661e5c3b5835103da399c7a693c083db46cc3cb914103d90d46556831ba9462962165d4a312650ace4e38a4d2952277a0f6cb211ce22e120cbc62d1d7e399c77f41899902528c58f40b384d65262037d00710c6399c3de4017816601bc00b8863265646cc3d08725239e02f62719166802f01bc79286350f2e4504059809b002e02f40c482d703da0b5406280f101ce0ed458e82f30232068c0cb41ed9e4a026c29d82cb0b9207b41b382bd110e239414bc5cd0d0a18d20f6c0bd130d062629d82cb223218a4306917a817b01bc79286350f2e1c3c8a080b30136172429d82cb1dfa44648b98017017a0b5406380f101ce0acc16b818906ce07d435481ed034e09d43fd8b75023205c427f85cd1a1e0bcc6854189802e01bc792809b0a760b2c2e480b3017a0b5407882b30c0e039c06292e122321834a8e89890312519427c84ff06360a5ca0d85cd1a1e264218dc6290cba0aec28b85b31d22327a159c6290c1a4b4c0cb83670d51065e31a87a10e4a25a44c891cf12b502f604d806f0c5a02f43378ebd131102f60598f250136172429d82cb1dfa44640379173002e02f430381970d2a0d9c8c982bc832f18a430391191fca5474a32805700a2112c15985b3193e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7654a8296831b170c0c691c695d34cd4302825a8d5b0e743568bad16ba2ba45c48ba909fe2e445d04ba997522ba416d90d30cce09d43d6870f214e4bba54ac3610b86112454a949d1da617e430190e90a912e465c8820b16d9395e9b6928e9c7f0d7c29e82811a2620e46b88b749c7b19b49924e399cae443a105c66d0db6082a5c8cb5d175238e43d68b909c730b6c38792ef2156456a5c8cb9122592ea62e685cf24ee2ea271bc58126e538a69c78f809c4b11c43d14e1b845a1cb426a847f2a2a0faa707c03f00f252fc06e8f509c1b322c5c28379181d382e81d8e07a05e3bdc2658ef093834a044e04dfb93e648a26fbc01b1f1d113e1f3844e9bc7189c8024dd381ae467436e4dbb8b8234526cccfd508fe3f726c9d1bd0579352e01880ab1a96396a12ece1304ba35e69a080350476359a2a0c5c90a8208e42b34d6f8b9e186464ac4ff096112ce25987fb19290c9e19386089a8711247814d418aaa522c8ab84649a63171c29e91c69a2b14f47c04d0b8892519213cc279109e085c1b590d5187533ae2e68ce58a7a1a0a35dc6bb22ae158264fc5cf096131ee2a190d51fed2f661f883f31af52e362e2844d071a078a5a9c2cf0b563e820c8c1910c52310210ec5c30d06112430185f70bfa08742dd4ad7845e08ac52b4a63986228342c38c2c9387270c53141ad8a9a06b24dfcd43137e08ac52e4a838b9a49da518c6530cb60f1a251c5c3018e110c25191c082833f8c1b285c308920074053901327ae11a4301814121f24cba4ddc44725cd0f7e171838b29aa0f7a4abc36503de07fa492c2e3261522768818e0908d5213e9978683042e399499881cf1ca11fee2e1932f08920e3209dc449223a4f5c809801d02751fa627184e714311f362a68dd28553172c154831a83d709fc0f14133839e04ca09bc13703d51a863ba87ad0fd111069bd844101a5091e1c5887a84270d8410942118faa1a0a0a0c3f919b23eb2072d1410e1e1a22037c06b0b8604a4316854d01ca091c26f806f06ce08442d595170a4e23c4964814084230bd409384490b86154c055836703e245a441e8243034e08440e79151124a4c2a2a9c0a71a2901be037824780d6091c316854d066e16ac838424782521a84055836701ca170c316854d03e2091c2d585531a1a1c6a350c06b0a9a18b42d582cf066e4052340c27f1145154e2e1846908da33940d545498b8611a42db92bd01423942289c17d06b10e9622485c311390e6e8158fe2871b42bc2db4351888e00d217ac0ab06ce170c78c88a3113623c40d3827f2592041c16a846927da11b2072c12901ca01ac17a838d06a218c217ac62d00d60cdc2a685ab09da41c2072c0e505ea144a1c6c61717190d463d087250f2e45047468d791cd22e3217ac06b02520a5c2a98bdd04f10a5e1b08a950c06213a123c16102b623c2109c1ff03ae0aca0f1d08b0ff5075e0be9062839b07340ea81a708b213ea0aac5c30886122c23240e58a9a2e346bc81ad233d01ae09481ef042601ac2e58129015651ec0aa85f701ca46b41d393d2832f1dfc70341558252084c03580ab28f6023c1b2854d01ca07348d6934911460e6c756824304220d42072c129042601ac478811902aa18b42a680e514620bd46bc40e591e202ac143839d0b5603920a0d3d31136083c76a40e581ca41c47b490491c8e05640d986a1007236ea072c15702b63e248448e5d1bc606cc793406b825207bc072854d047e084c2e18155025218b403585f70a8615241d285a3035a3eaa035c2130b8601ac95293b880d704a41b2821302aa03944278141032e01aa0a0c365071a05e40f181410a12075a035c12906ca084c0ff80e50d02091c050806b052e0ace22b82b326b91a06109812906ca03940ff8eb91506170c05095631f0201ac22b82b3850600d2123ce751375078e8ff838d077903960aa821302521f6c0f181e501ca1f3428941e38fb60554109812906ca078c2a581ff0d02047c0d2817f0a2507fe0908fac83c71f6c1098fe302aa04a42a681ff048e078c2da91a11dda1cc20ffc155146245b46bc94b317b1078e0ff87db04263f8c2a6823f02aa04a41b282470d06085c2e685db28a616d41688e750e62073c0f184ff1a1e0acc1de8f0502ae3dd22dac0a11ade33649eb41ff82aa3ae431887970e1e084c2e1824708921a0c10b8ce9092e09d424584fb223a05c41f481ff29524c1c4ab454986ca1814989854b0a9200246fa90c90a96152430285c3258e00242da846a952b11247fa4a83937617346f749bb8b86453c2db484f88921a0ca4e8ed3109d255e5438f3d15051f3630185c308924cbc73281950b2211a2072c12903e607940aa8213048e170c2248683042e404c73a8e511c1a0074674820b09f603949ea47318b86112434186db1cea33a2123c24715ea32b463d8b948db711240bd84fa8a272cc4123d4a9157507fe1238b3c82ab04a4109815503fd0f060fb80ab28f6073c2e593a309e642ca0aac0ab0cda07dca3d8ef311e243749d188cb02aa073c77691511c4a003a0aac66d06ca4cbc89492ed02a907fe2a681ff09ce136a0ffc7cd0c6a1e5c3d381290cda084c1b2862d0a9a170c92190d9078207fc27f86db0a2507fe336836524864e8c44081ff2252128c2d58da31a1a003c0ad91ff1c1d0f0633683652486153411f81f70782) (ReplayFast.packedGroup 6 0x53643068367248602ac2e4852727aa355a089c367015606a4a6c860d248614f412e88c91e32043408a811324a2182431d863902d5232612e8b891e310976a6c825d0a7a344ca6c8367119223c44538107122a228c2ec827f21452456a6c855f13762e22464c5c90c1a4b3c0f981e51136157c9738e35288909760f7825c912f009c44b449d893a26b22c7c58f1191127665f849d17ea24546464a4b8e4a397a3c4c789023249f489c478981560d9c47881a903b249d224eccc91692127461c8373073e1c7c387928527e605c413a8c8d0f1232d24e0c3730156473c38f91410e1e44e46aa93f292af1724465c2811a2918ae73882270c5512764d68cbf191a12740fb866d06ca170c992911f169233144ab80ab119651ec5fa8171149e08bc69682751f01255e1b2866d264a33147f889151fc6490c6368cd907da08fc67b4915952a32d224ecb4903ee19b41b281ab11e202545689325198a3fc414986f9224a360c8d7820b093a2fd2470c0dd24cd22669528e748ef719a429446f18b064e22355c9c10d5513d65168b25044e2ac21a8c3cd0dc2091e7de80988323022495a40cd83e6034a04ec0cd22960a0c04e94c70662091c29e84f50bfe06443fd81ed047a01742d48fb4862b0e3427b4191848e0274198926f22960a0ca63838b062a0cbc0c8431586ba07bc1f24247813a452c1418267071633e406694c7047e07b404e85c322960a0c17194ff1afa0e2c08686f10bfe17f418a87fb0322091c4ab83508de302748a5828309eb099c70c43bd877a4a5a1f2cead047907e648a8898819b0d741c5832f0ef60cc406694cb195503368a594c703f20e2c141809d04ce0cbc06683310322471c4c741f9865e0e2c0fc42478716452c141809d04ce0cbc0668c3b298e0e3467484f7242e50ec0c8409da2960b8ca638d7d07160d7419886290a860274197824718821dec378817d287607bc32986510016182498284bf1eee47741f2846b03da32121dfc00b03550ef65258b451c86299204ec5430c520b8ca7f8d7d030a027422584f501a618243288a58813b531c1c5832f013a07e632983bf14b20b4204ec35d07160cbc3bd82e329fe452c1418a9d1afa0614a6588e125ea39d40fc83bd02ee02744c44a9d9afa061431482e30a8653fc30486570ca24bd473a8a5983f21272525ca4b168a2b3250cc62d2256005a4bdc1d51ac51936312864c922b0fcc2ec48998b8e38547718df4912f14f4689860d06be227c140931104b63e4c6b88dc7266a24548898b75217e29621efc35706aa16bca8243318c4e19ac19883df2275224e325864d1be51de62e4853d004e0a042ec8779042e3c223abc53b0b4218948af8e86838307045884661a13e484a26ec22103d90a8e12a87571ce1070626e8bfd12f607041518b2918850a8e26e8bfd06ca0a8c62885e38b82356a0e0cc5718aa070462985cf1e2e37ba26ec4dd18ad1666306931e89bb070462985cf0382314c26e836b285513762cc8fa516e613745e082e326162a742f087830dee0a3413a835306c225ea2ccc1c11e2e3a2c1bc8b7306d613745e08ec1124a2a7226ec1c11e2e0dcc26e866317861eca26ec1c10b9e314a151c2a317820b6c0e08c53281e2862151c2a317fa315c0e08c53143208bca1585871bb20dac54e892516e50a8e50c822f0a9a315c0e08c530b320a8c2d282550c922dca0e0c1c117fa137436385e28383070462b8c510cc22f045888a1910bb08bc5e246618cc22dcc62b885d0b9a39ea330c66106d621742e684948cc30b8c98585e3953a07046288b1110ba17342b0c7a7279107060e085a109bb31542b087850f3213722b0c27710b913768d98c56870b37bc26e85e083830704314853b0c1a22641c28a9d0b9252849a08561047630fc5ec8e4f18990e160e08287187e0746314853b1c26539c1f98e872886033a0e0c85d0b9a225c4498b7303a22a7450c8b11044e39c438286ff0df61a1c860829318ae187433186610bc60e140e0847501b643b20e8cb731cd2168462a94930f2e45040e882211b062c420e8ce690b4231542e4860d10ba005c4bd889b114602ac0e885b308d139a62e48b730a7652842b0934104422c448cf8c550c4a099409a485d90ba31545888e69153a3a34a548c509d1b2c447348a9d0b82506c13a8e8d0c52459450c8249044e0a3491186e70df13a365888e69153a2dcc7468797228239c450c4e8d90ba3154a498b729cd3217462a8e6928262f045888e8d044247a462b4e8d90ba31542a180170d063132734c59910bb2c442088c5718a22864117885d153a504c5e08bc50d8e2ff242eca1916221044628876704ea39a23b3c22f051a1be489287671d1217bc42e4e698a864d7461f4e618b8a52dca2991649a733bec00b4411882234e272dcff305a9166662b8c551432314426d85ab23661e7434385e10b9a173c62985430c52166c2cc824922064bd42e28a9d0456474a191c6070bfe0c8a6e4cd871f3610a47cf4bad81d64b7a5d4cb1b235e2f2a5c8d35715fd2e2611d823900692db66b8835a8b27381c816458da906164c2c183070b1911b6329846c95af1f34a858b07044e2a4a4a9c5a129410fe62348465014e0fe242fcad71cc11ab6046809308d115266e492cd0eed082e5cd895317422a5422485c310be1ab45b68ea7041617dc2838d7f0a91)) (q (ReplayFast.packedGroup 6 0x6046678b3f114e04640ec8d328b2b06b415d86270c6e30bc3208beb0b2a2cfa320ccc3185e061c1b389c1167d18de0d682bb0c8218dc0c38c21186219bc73c90db0b9a17dc34146418c4e0b8c14086408daf2cc4a518a368c83061c1b388a306b208840c08743166118de0d682bb0c4e18dc57a94a313f518de15d81870c7645b431b8b408c77316c8d94627830e044c6158cbb0c4e19045f3863b167519060c38113194e0d9c0c08069114e32f41b581d9237118ee0c38113193218de31a88f314961e82313c187022630ac6538b9f052e2f9c1bb8b3a8b2b3214655818706ce06046678069114e04641b581d907421c7c8a082f7045e29122a0cbeb167e0dde1b68788857706b4563818715762aac14b8a7f15222b241b982bb09fe425c86142bb835a2b1c0c38abb15560a5c53f8a9106e641ea0d6c37715220aec52f818715560a5c53f8541044206b456185c728aa2b148d28ac88aff19148164541830e2aac14b8a7f178a2b221fbc679041e0a5c86a87b7066645121d8c60b0d06170c224862727ae11a40ef9455252905fe0bf84bd1cc90dde0c382bb06ee4e9405582f5022620f43bf83b1006a01749eb43b1830e0ddc1d882f487b3189c83043b1841e19e21bbca29030e321c3b78c810b920ddc5c183d90bca320c12a83b1004e15fa1ecc37717061dbc6408541030e3af464393a50c16165432083f7003e0f6c1ee83d9075618dc312863b1e1613f49948269296119060c3908b09fe1eea2cac3770ede32040c38ebd0b2a0fde36b83f68b2b1804303860b07b23fd489943778ede32042a081871d7a4e940138bcf0b2a181c30282e70dae00d43208377163d19062a081870b9217945c64377a74a150401a81871d7a0d9c6eb83d709fa310c253817106ee08846968275251d0dde2e485630c8619041bb851a8daf17241b380a504761b5a2cac60b0c4e150475e85c906ce16540bf889322f2029436bc5d9057a016c36b45419dfa1502449c239047645e22cac62706ce182c2ca82390db214f472745958c16189c2ca92d30bb116561b385950bb11dbe514876f190e061c1b38b1f045e30345e28bcf03020b8c14083588edf321c5148b830ede2c7a3ddd42d18191dbe1178dd9181915fe1c08379176d07ae2e28367057a497405281ea85772aec6108cad057615fc1b58379124a2e522bfccad030e31e40898ca70156172c2bd828104420e7c38f871d0ed643042bf42bb98422aec5ef818718f232b41b9860b06ce172c32e80ab05ea50ac3b78ca9155a0aea3b7c36718ee4dbc8048643203d0aee55d818718f20d9c05585cb05764f4c110818718f2044c65392c9288a0fa43dd43ad814e0fcc2354187830e17344d28989132e173c93b89a0830f061c1d6899f0252268c4d28997129a26242e1864912be36044b78d590f661c944d281871fda2532324c61d0702224a1d6c187129a269430e8997131218342e383ad0c92268c33593df12be0e043b788938cc61eb438794952156451a3b7c98919d6265a324c989132e33ac4d28187129a18746f743ad934a061c4a68989132e25bc1bc83ad134633942e690c2875b25bc0c3894d127226941bc89890b8e3764a15822128aa2682198c2150a7a085c13f8cdb07e639320c3c187075a1dbc4cf4187830e268c48586490662267a324c187134626242e3864913491dbe4c489970a7a06321d6c3ad121519264c489971cf2173422492f4875b061c4d18331a94624e20c3c3310c92061c4d28997121625bc4cf8989127208bc5e2895f113e0d2e11f82cf1f410cc6305834b13120cc4321924286630eb40c3899f0ede0cc44dd89388edf242c4918187133e08ac167823f1f290eb64cb8989113e26244d288ad12de061c4cf890b12be217449c41879216265c1a589890b8e2694422896f29ee1dbc70983ad134250ac1b591a712720b8c1aa8a4f030e35e449143ad8b8e189c30585e50a760fcc5ec86091c9e0eb47a1476f8c160d2c4c485c70cba2694422896f0c4e16843208643134250ac1b591a705c6224c43d434b9272242c1a5892306be257c3b789ad0e4a473c4d249ad959a08bc4cf8989132e1e2c4d64acd8696248c1af895f0ede2f144d2434b869626843b78a4f121529661138acc949f089c52c899f149e2b363c1878b153b1bdc8a0872505260bdc1cf83a30366114a52cc5871349293e4c48997135b33ac2f0476f869625bc1b1835d135a257c48582db124626844c489971d121c143b788511a62267a1a5c34b12de0d8c1ae89ad134a257c49189bb133e36344d191e9044e242a4ddc95f124626244cb8235235e1c143b7890b278215441f4853302750d2e32d899713120d2c491835f1272257c48589bb254a2694527885d133d293e31486590cb614ec2f2945517b2344c11c8e4e9377196c1a5892306be0e744d18989132e112497a85cd134a469c861434b92160d2c143839d06d218a44dd434b850e0e741b48655069526ee49c899f2946268c3d386e50e3e488c1cf824906d639121a5c62913120d2c4cb49ad86ca24e248acabb194e30845988b951bba32b2464c6250c8d1a0627184e70381149e221924711c9044e1b3811311e2229c08385268c73049c68384f68227044c08f85278a4e14f468994d917121a0401a452787e226ea089c0271a960d9c293860d24860974089866e8a4f) (q (ReplayFast.packedGroup 6 0x43da1d8ce23075b039c7e3439ba2063f5a15dc2bb018e0e6c9358fd2873706b47ec842d06db0a146c742bb835a3dac142c0ed1f8d09e635381b104bb053477441ad81ea3f1a0c4c42f08523f4c0c3cfdf070e3f520bfce1b02863ba209cc47301be12843a5918f0d2204e20a0cce70cb9026e0a085c302fe026c0c48187035a0a5c6108cad06f2187412e8ca7104e0e7c7458ca90e3e17342a18a370dee2c842dc425d82fe061c0a081ad052e32b430e809b18420de4740866f104e3a2c65485cd082106b60a0817f013606b4142825d04f230c465e90ad19ca1c4c2e6878684bb0974142c1ad02fe026c6108cad17be329c1b6861d29120b1c74541ad813605fc17c8189050e15340d6891484f311242e183810c92173435785bb09fe09d489b91cb292906b60d6825d82fe050404d8bb717da3fb4a148d6c835b05fc0a0809b035a30c41b6870d215906b60bf81410c9217342e786af24ee06b410ec4ff285905fe0bf8ae302fe061c0a08189172a0a5c5ab821d13d649c41b98ba2843b05fc04d8b66842311242e186830ff60e3467485f909f6122c6fe9242835b026c616417f813606240d68c21195a28dc108817f1955084651b8189050e026c167821117be05040c3860b28722cc4113821d047e3e54321834a843b0ccc29e8e1f146e06245988227050e3e548aa92eb097d084604d8c2103120dcc9388b30835b061c0a08297013606b452389fb141a473c391871d0d0e43042f088770b9a49dc52141ad8136050422485c3031206b41088c311682089c8d78a590e0a178437d85cd28820a32108c1ad030e05040c48287052e3f8c04d8211043a30ac1158a6324ee150c2e682170bc209d47398782843b11242e183731eca126c1fc4211830e05040c48287052e3f8c9d285c308920eb46bd928f04ea33942e6853d0422026c73c85e10f061e2c37b8725051e473c04a83b1185d06b60a08449030e062414382971fc6170c9d2809b059e2fb40d68be719ca084429e83ad0b9a404c6bd8e7917d60fdc1d841ad8312061c0a082970b0e06b493b85cd0ac22bd2105cdd110a105fe0bf8b30835b061c0a08ca9052e2fa20bfc22702fe18c46c285eb1d121c1437486fb244609cc14682930fba00e46e9417f844e1e5c54e87a0828306245148141044e2c7a0a0cb1f0312026c6068c79030e05045c1817f179e2f14643417f86c20b8c0c0806906b20dac13a8e768283062404d8c0d145231e40c38e7120b649fc3828bcf06d61bec1b081811f760d5a04dc14104160624143817f00d62e0c64082bb013505fe0a081891452082c316809d0c4e2f3c3cb914124262c7a0a0c17f041606240a089d7295229020a0c17f041605040d68285150639e20bfc20b035a061c0c482970c5a05fc5a0918d0c6a1e5c8a08a4724262fb2108c4491cad05fe0c381ad028214ec0bf8189050e0a5c105862d18c60cbc13c417f835a0504105862d02fe194c224854324ee16f42e68275216e0844631862f0f2e4504387825d043a2e8a12ec18703120a5c2598e7113f65254523417f841601ac0a08187035a0d949928b9f197a2a0c1ef4141841609740d693a50736061c0c48287052e27ec52186130b8611240bf81410faa085c318838d04ea1e5c27d870f02e24c1c4eb44b3830e0a5c5a0863715e90846105806b173e1f6c65e83df030e06b40c48287052e08421efc187035a0a5c3248be6873709740c381ad03120a1c14b820b073639e49d282118b9a05fc0a08210873709741058cbd0312528c1158da516790a1665e94a3168109760d68ceb041617843c28799043a3614660421d9cf2082e1058b3f0416150458f421ba78a2142105c1ad030e0d94105821d0436061c642829717d508760d6820b031208746428ce50b9a1984522421d830e0d9410dc5c11089082e1058cbb030e2ca4640420b830e06b40c4828706ca08744228c85052e0e6c12e8141030e06b41b28845190a05fc9d287d50d06085c2e68187035a0d944228c8508920624143829717d60b6c86a85b1050a086c1ef91150db617fc0ea8eb11986192410543df990a062411a8899093a330c2598619117509760f985b4843b08742e18c84843b194c0c481ad030e0d94594821d013a06041ef87e517060dac27f8c87226e1eb48a08e71145108760c38b29031208d45e787a70eb628a437287830bce09cc2168c42835b28dc5988189044e32b410e81ad195508762a08c78835b47a48cf8bdf013a2e520c4c4dd0c0a32ac0c48187035a087412e86d7194d18160c38189035a087405585cb04ba0d94224817f27ae049c9d2863909161cc432e8605042e1b1c32047318bf217dc42746c784fe34d2320c5cb0892049c055889b1a5e3ebc68387308c0b18142fe854b0b6238cc451463981564f5c0bf84490d064c5c30186050bee17f473286391c663e9a31bcce50b9a192210ec18709ba2b245638abb035a0a5c73c85cd04391506594818689bb061c0d68b29031106b60c48aab0d8e32143138797228206b45e78b1f09ba46ba15dc221233e2c7a0d6cc79030e532c0358027190106260c382bb0a8231e42c78541179e06b42a0862703121e5a313cc8518e618d22cac1a904ea357a0c4d141190a2c7c8d78221002e06222c7c1810502163a2a0c1ad0576189c2ca806f030e30bc5d08541174230bc655818706ce) (ReplayFast.packedGroup 6 0x447ec91531b1e010c7d98e23000e3f5402d8fdb21ee1a341168123020a041c7748f2f099e0eba008c0071faa00e47ed804301aa11cc21280f10e961d1c34880cf1fae03e471190f71b1e04fc0a88ee91e96133c0d8801081f3116405740f1800e3f5401c8fdb084a11cc07c80f11b1d03e601c849b01363b8420540f181be1282067c0391fb61094021918f0d22509c26784dd1dd2363c09e90f71e961b1c711400780723f6c1eb80071b1e04fc7748637082a3f6431381c0800f001c20a8fd8800f001c71180cf01af00e47ed843121ee1a5c3a786930da6035c02184a108ea11c47ee8fd70d46024c7978fc71c0a03c47a5400780723f6c02180d5015e3ecc22c8fd91fae11c40878d8f01be10c4081874b0e921a4439f8079000e10fa067c3d700723f6c06a80f9020a041c7748f2f036e033c7118637025a1b043a781e70207010c7d98fd901aa02bc01c8fdb01be10c40cd40cf87ae041477481071e5e06dc085810901f200e47ed8cfd0c6e04b48bf910b0da21a4c7028f4b02a2363c87b843100ff3f647ef8053890e105a01cc07f00a600e47e9805b07ae48349c385c7113900e604d81591b1e014c711803901ae033c7ec85151fba040c1a88fd68207440c03f40cf80fe05646c7804908e20e6a029c0d50136010c67e8e59015e172c0298fd90e360aac7e340538936035402180af1cb201fc02991030e2d014e081804300a601fc1eb951d22ae0a1406741038086198203fc0d50136010c0ac8d8f1faa040c7ec8f6b08e6037c0248fd3028604e4250856b0e961a4403f90f7290a388c7c88e5908c6157c1578d5b0b4d050e0248fd301be010c06a8f3b1c464a3487b41039faa026c02181590a2a3f740818fd3028613ac77484d508264842081c09b0a463d2c28a8fdd02b2363c06e8fd5084600fc03c817f0d190126a5f91fd0f45010e0c98fd300923f640218e23033e3d2c0cc8f2f035e03840ee86d10d2252fc6c786cf0d8a51f4259404983263f4c0218e23033e3d2c0cc8f2f035e068404d80d519fa01246c7803f01ba0774368869100f210bc9e38fdb090e12ac230871a8093010c71181991e5e068404d80d502b23f6c0248487027e3ba4255810319fa11542308fd721d23f74266847b037501260ac8fdb03263f4c0218e230332068404d8cfd1faa1084024845508c243a47ee84fb09963132024c1931fa60f2c0ac8fdb00ce010c71181991e5e021c0d080530136035467e80b11f8e239c153937f21d23e447e28fdd00920814877872f0a8219d20c9c0431c46067c7a581991e5e06bc0d080530136064c20a83930763454c6c743939faa33f406e81dd0da21a441c98f91290a10a47e38fdb11ce1c6a1c9d5351f8d064e0218e23033e3d2c0cc8f2f035e3f6407081dd0da21b54348874f03260e4c6c78f6b290a066c7c88ee71f8d0e4e7ec81931faa11cc0218e23033e3d2c07081591fb6109427841e7a5be363a0cdc4590b6212820c9c3d70086388c0cf819903424e1c45386408087026c04a80431fa60ec46c781931e96066c7ec86d703ce3dac32983d71c124e1a0cdc3931e5e066c0c98f4b0762363c0218fd3013633f41e98fdb0e3611742e083f487a7023c06b84151faa10a487b86930da607741e981b31fba3f441fccd291f8d0e4e0c98f4b0762363c01c80d7253238120f3c52f25163daa0c9c3b10136064c0f381f71e5e0fe40db83930a3a148c7ee8fdb243a1ae4362947c8727363c06b8061010a3f6431c839308e611c41cd8fd48c73363c06b869926c90e4e0db822d0d861cf48bb936306fe0be419c83931fa113c625981b10f3e133c00886cc8763010c7e9810f81aa056409f81510c71010e02180d701b20ec46c740438136043c7ed84f11dd205640218d8f199a3f64291878689e3043c0a18fda821f1dbc774810f09e21516797842f21ee1a4c3698e05027a3d2a087c76f1dd2043c7ea842100861c4c278c13f1b1d043e0c98f4b011e1dbc77481050086035467e80990d3e1b4c0ee81b503663f747e884932652043c190839102423d1496b84f10a891dbe021876f03261e1e7a592990f3d1dbe7978103036e010c04c92870d311cc606a84aa8e2743dc06b91da8e1b0414a8f46db9b1e01f487b90152a26465c711440ba4763f1a008c72d045a102c008812c8d8f038406a80af08b23f5c23884a10e961a44a4286c68daf038401c92be8d8f3e44330d1971f8d01fe6c7869121ee01fc7119015236a544a324c2ff1b1d104e22f8e2308a23f5c7ef847907a2192493684128c93363c06b8039233a1cba142c10b02120f5c67e82848c8303541688fc68c734b7c0b64637899a4a247ee462781aa10ac2188fd31b1e016c8794605885217ae91590f68b77133c0e043f7882a3f521d8c1511e950aee2e98fe0832f4e640cb4285a21210620d6c1491dd103c623b84751fc238047ee40d5850a3f740788f4b036a06b47ec8475057603542508e7d0e990a867e58cd4850b0aec0d68fd907ee0a847e982851b1e383c347869b19aa0ec21b6c04d02450a86150836c8b6b06cc0d88fd1021e3ba21d6d1891e5d0a86038928b1faa0eb415043f78182031c1fb45b188e23f5a2a0c1030965137626784b3827e3ba21fbcd651f8d0a867118d8f035a3f6423982bb01aa0fdc15040f181e23f1a1fcc13d1dd10fde15d83df8d22)))) (q (q (ReplayFast.packedGroup 6 0x6cc05d8fd7011605b2008c0530021025e0038e8300a63f6c09e80ff076203fc0298fdb012e10a41fb409781ba001c741803b1fba03fc96e868f0d36040c7118097050e4b647e34103811a0fe207fc0531fb63f7405d8fd7000e3a0c06a8fd900820384711808d1a6e3f8407f8d8f007600e421892dd1fa61a3434b80570dda1d3c7e3819b01624dfc77382871f8a3e4410287ea81ff010406840af9fb610ac2128fd325163f52029cfdd00a602bc07f8101808203447b540ff9fba03540e140d18f6e388a057cfdd000e3a0c06a80d10206363c01d80dd00f21a3c34d80ff09121454254845f015d03fe0038e831fba040c6c7803b01ba01e434686c3045a02ec7eb80531faa11e4033808b0082388c07f8ee901f606c4095873d020a073c0ea8f2f1fa20dfc0b940ff9fba03440208e2300ae02340e080531faa02ec7eb847907a2001c74181031b1e00ec06e80790d1a1cb4206861f00ce137c04580d519fa074c08281af0b6a06cc7978fd1021a4ca469b83211fc20f742b68035040219c407f81010be612e2082c08d01763f5c23c83d10e5a1034033808b01aa1cf406984970575040e08380d081f3036406e8f2d1c45034606a80d10912040c25740d181763f5c0298fd508f20f447e980d10d1e03e4206806703b2022c7ec8e0f01c2363c13c856b0ba64a4c7f041039fa602ec7eb80531faa11e428a8fd901c200e42508d8f0e9a1b4c0a6879f1dd103e605d8fd700a63f541e884790e5e034639f80bb087e3f5a067c68d0e4e10fa029c0d5019e014c249910f07c202ec2888508819f124c93240bba20603e471180bb1e96001c7418041021e3f4c023812d01a2033c6c793c70e2503e608180bb1e9604cc79781af010e041407c815908aa3f6404980d50326034c0ea817f1fa1064e239806702db0384933413381f204cc082c15908aa3f6405d81051e9503e60ac84551fb202ec7a580e101f1056605d8f4b01a23f64070815901f3123c07c415982b204b467e816d1b1e1ed402583670326145c17e419382da363c02587b502b202ec0038559093105b60688fd9021e3f4ca5f86930da6056405d8f4b01c2024c06a804901a5056605d8f4b01a23f64082c0e101f33f740da81dd0206043c7e986d10d2252fc6c7918f1fba016c88240bb825a03540ac8e230176121422a80f88177043c7e9809301aa3f640b68d8f00c2037ca5f868d020a3f5424680d3083a02ec0e38fdd1e5e3f4423a917d02ff0b248cc85b31fc1041609681ad025a05fc0878fd302da363ca5f868d045a03541f5810482ff001c74180fb035905b60af812c82b3043c096815f02b2440c9e34159800e04b40878e8302be363c7e980470e2505461f584d50d821cdc951410f910e388c087804082873ecc09e4011800e0044741413f828a363a096c12d1fb504f62628fd2827343e47ee412d800e130c7414125800e3a0c0e281cb075a3d2a087c0d504b1042e915807882130a1c3204043820e010a082c41d1fb9040e8818fd48083040c02180071d0601047ec8fdb020a363c083c0d525bd041621887128207010c0038e830082040c6c787131ed60f5c7ef80530832443c2768fc70b42485c90788ad07e9040e0038e8302be3d2c0a68ee90362114a07cc523095903c697886b901af1a6c31f40cf88aa033c711869d0d3e45fc3698e051e5e559c06b81cf09e6485206bcfd5000e3a0c06a8fdd036a016c9718ee9039638d2068c4850e61033e0038e8308aa02be31f8e2280ff03ec1f5405b8996135412e8fda80a7010c1eb9103221e124c06880d519fa3f1c029805b056e0fd202dc24d1139014e9ac881b05a901260e981c91dd21e7c7a540439fa6001c2638e82807352fc8fe8e24802313147ed40078086001c774810500223f6409f8d8f01ae02ba008c0111faa121c88780430f55001e0088fd5000e3f4c01c8fdb008633f402d80310212042c0838f2f00fe033c6c7803f00923f6402986db0d1a08b431b83ae8093033c6c7805b00223f540038fd319fa012423b858b1fc1033e02d80cf00223f5404d803902a214ac249929c819f016c018801121be3f5203fc10b021200c40088fd5000e3f4c01c8fdb19fa10ac03f405b800e3f4c01c8fdb01aa016c217864880b70494021805b019e0db46c740cf807201c40b6405b8136016c7ee851d1fb205446c780d72a46388a02dc05b1e5e00e47ed921d22161a4c06781511b1d033e02190f7015f547c711405b800e3f4c02d8fdd015e05446c780cf1fb211d402440cf80223f5406a8487017502be01c812501aa0bfc0b6405b811e00447ea80d50926334a008c0430022388c02d870d1dd1016e01c8fdb000e3f4c21085ba802300e47ed80071fa61084008805b000e025407885c308d5016e01c8fdb000e3f4c02180d5015e388c02d8ee9027e14046c7405b80b63f5c0038fd300723f6c21084cf2441016e06a8043015e388c02d8fd907fe00e47ed809b01e23ba426780cf1b3214747a580f9295e3cba07cd20b1c0903c601c8fdb000e3f4c2108043027e363c87b868d0e5a43bc7ee941f0a89033e02180391fb6001c7e98421099e4a8c399910b0ebe0ebc2748f2f0636041c3eb405b80723f6c0038fd3084211cc06d80490942363c3a5813f231e50bc77440118b763ba2003c0111fb2001c7ea80391fb6454c6c784290072) (ReplayFast.packedGroup 6 0x10616780410b564052020c02d0c6a1e84392804115ae0e8c167833705f216ac81e815b029e058c74c8ef91b561e3406e917f0da21e7a020c23f16a500b611f83bd16a500461688a30800f00447a580471fb2001c0168138800f011c7ec8041000e3f4c0218d8f00223d2c06a842f240a3f6a016c0471fb200b4020910f003e010c6c780111e96035467e804921ee388c7e380b725a1012605d8fd708f6001c7e983cd019d011e05d8fd7000e3f4c02180391b1d01060038fd30086363c01680bb1fae121c01c8fd8800f010c6c7802d07ae10548878fd908de001c7ed8431008d001e01683d7221e3a140088f4b029200b42498fdd082a3f642378ee90082001c7e34041837e010c6c780df1fc2018405d8fd701163f1416186a70e7e10f2003cfe1005a124c7ee8ee9037e010c6c780071d0600ec03080111e964adc7e882c9242e002c14387591c4500b60088f4b005a05140088f4b005a3f546c78041085205247ed4041800e3a0c01d80530092010405d8fd71faa0f4403380111e96022c67e85eb284e02e471187370d66065434b8f2f00fa03f433a811d1f8e088c9688f9100aa239a029c10100223d2c7ec802d00a6037c09f405381763f5c0208fd5284e1cdc34b80111e9600b40038e83249204fa024c041005a3f540088f4b01763f5c0038e8300923f640a28d8f1ed600ec06f810a809301040088f4b005a02ec7eb8fd5000e3a0c0a28d8f02923f6c30281431c4501060088f4b005a07147ea80411fb6132c7ee804900a63f540208fdb005a00447a581451b1e10a405d8fd708f2011a024cfd500823f6c2658fdd00223d2c01680bb1fae11e428e8fd9084a04fc023c0071d0600ec06f81b8808300447a58149005b3f540088f4b1dd200b402084cf02be3f6a020cfd501763f5c1e88479086e02ec7eb8fd51dd20f4423c802d000e3a0c07d806701160354a6983af29820be47978fd1230e3e44022843f0e8219dc10291ad1f8900b67748fd501763f5c0038e831b1e00ec0208047005a509a023c0071d063ba407d80bb1fae3f541e884791ed6011c2698fdc808f004487c8f4a808301046c78ee91faa00447a584d5099e3f747ed804721f23daa023c0071d0600ec05d8fd71faa0f4423c80471fb2037c0678078808f3f5405d8fd7008e117c35a8e2307be1d02020c0071d06363c77480fb01763f5c7ea847900223d2c7e993c702a201047ee84cf03923f6c28c804900a716447ec4049817600e47eb404780223d2c28c80d523c1010602392a3005b1ccc39b910b0d2e02d49714011805a0104711801100c23cb2008c011005a3f6407080bb1fae11ec0da808b24ce01247e980531dd2034402d8c671fc202bc7e3405b805a3f647ea805b1ed6109404b405b81763f5c1e88691231e00b47ec80e1000e3a0c02f805b2492363a068c02d00223f6407081b50a05014e01680111fb203840da80d51f8e02bc7f0805322fe1b448b54053800e3a0c07d80491fa6014c00840af805a010471180491fa6015c06a8cfd05920b0c7e88fc526fe0a6423183a705a5014e1f58186809300b40208e231fb202ec7eb80391e5900b6057804901763f5c0298fd3079a001c741801108f6040c71180d11faa378401640d18176035467e80d082070f3431f80f99f7a10fa068d0df07c2007c0188487016e1cec32a819d031e4c7c05640b788c20c4c452402d805a02ec7eb801108f606d4045806701f21a9a057c0bb1fae014c7e983cd0022001c7418f2f284a1b2c3a286e080933f6c0038e8300a604f2016c0d5009200b46c7805b290e3f5202dc05b002100b603880530176035401693c71fbe121c20d8581000612aa016c05300e2001c7e9801103b203540578fd5090e437c01680d3024a0592057c0b701763f5c23d92f30ad6077c15d4049816e001c74180531fa6011c05d8fd700923ba40578d8f01a23f549e3810a81a3035424390df083600b49628fdf1fa216041648fe0815f012477480531fa6001c74184c5012f05347ed4049800e3a0c978917f0da202dc00881b50091014e00881b5000e3a0c0298ee9012e4bc48bf86d1015e02dc024409789aa0fda029d15300a63cbc0ec8097015f02ec7eb91531b1e0184008847b036a022c4704097821a072c047800701aa034c2458fe105920b0c7e38fd11f8a4b249be8365077d014e6c780dd000e3a0c00881b5284a1b0c366804983b60e749648fc6802302ec7eb801108f23f5423e80971fc100460298fdd009200440578fd8802300447f080531fb601240c48d8f01a2454c7e940d180223f840298fdb009210847ea80979c6e3f7a024c0111fc2025c7e881b31fba02ec7eb808b000e3a0c06a80d11b1e00ec06e92dd01fe1a4c8cc86d300923942068c0111fc2025c7e880531fba076400380d5020a041c068919902063942083c0531fba019c7ea8fdb000e3a0c945813c820b3f7402981d9000e038406c8fd91c463f1c04681770207074c0b440d1812e3f440d980bb1fae022c353869b0e7a1b3406881b3000e3a0c0208cd103b60a1c7e3839d059903fe0308102802303fc71180071d0603640088fd3012e3f4416481b31fba02ec7eb808b25163f5403386a70d3604246684103a2c24b7207fc0111fa6025c7e882c91fba035467e928b1faa019c07f8fd9091247e47d9845f06ce0c4c87484a881ff)) (q (ReplayFast.packedGroup 6 0xd84432886b010e02143df9069080e394c0ce8f3e858f021c0428089051e1bd48d182c19c22212215dd31511810aae10587ed0556026c82a85f9117a235c1e0932e856f1714140849085570aac40342af917e387437c42ab9052026c06188eb01121d9c42342a7a0aa17ec98542a18a9a0a663168024852f197c2f042858a9a009213cc0910126032c9d3425da3da0af2127c37923a908c601985c50a9609fc118424d806a35c4a5342318b7249042de420d841a4cca116c4d51e25082e19a820a84530e043b142239d4e026a10dcfc304da3792108d06f0bc1082e335809b03fa061a100c62922c9079e6a7893682ef47140bb41dd900636d20ebce130efd074e1b382fc839b044c19841cb8c2e07263cc8630838b08ac10d41c384160e7a0ded1250f324f741784041808251520ddc3811d8906e63b5822f07f906de3298d93260904e6a6c8138835f170429341ad86c2075a0d0c2f900dd067e2a388a0833714ec4a940058bb60012070c8af01c10666306908e832b17148c941938c1a45e20c7d3bf075506262a185ac830f13ac9de945b0a5a08c48718da90036338a0bfc33509d62352031c09b144a240c0f8890302e64ef46f8887109d6279427f817f00c60d94a168a0480c737c4438848900c6356a0bfc9e502fe27d40b981712652451c6d48715066a1ecc6658a0482ff05cc3058903143a19a4a1c8a1682e705cc50b405385c6014c3644173813605fc0b98113120505ce4dc809b02e6273c51194a9029218342e3866d21ae240a0b9c903143a288c3fe81f1030e289479e8a210a7639e40b985cd042627d20c3ca1d02ff05245128a2302fe19b44e78e6713720d8c86882fd0bee335c50d417f9446289450d890302e62a544fa41738c762812020c5a10eae384c020915481c30384455416786ca21120accb7d16e205244a389e5022629b411385c702b22d7c5e28b4f06c2059c5bd816d9ab6026a0b3c611028505660898a6d044e171c3068b2916f647a404d86f3169d05260ac8b77029231a40a8d3bd01350526635861102b22ddc31887970c5a05446008b1502922f1c8e1811912fe0d940f7832f01ca06ac1b5831f0f6e0bb20a4c15902922dda0acc15909fe0be426d8c6912fe21c4630415992fe318417c815906d6054460084db18d20cd418f415998c2054460081f706ca2c5463591370f5a45040728bc71c4e1d4462c415198c225fc0a8836102b2136c63486690c1631ac5bb837902ce0b5c58a8a1f17ee0bf4551416782a20d8458a815916ee0b64635837902a20e7450f8bf716ea2a8a0acc15912fe054404d86690c160d849218c4482b305440a48c6882a32f1c4bf8c6b06e6054463486111bcd0546635809b28ba2a8c50f8e6f178a2c520a4cc6b0c2218c43d0872505c625fc0a4836b07160e7c6004149a82231620a2c61f1a55050e31887970f3a1bdc09fc687027b0a3416385e08273014c3bc41338a7a085c1078d4328ee479c9eb412f9c2635e2096ce9f0c8a3b0a095cd9b0c8a36aa092c22f0f4e3d6208ed1411e41043e7b28a12821b34742118d1681b7036c150410b89363252084c2110319041e3b586a0820b455474241038b422322080c09d00d503fe97b8562819f033c8aa92cc81ab4cac43183730179033e96690e5019d034630c8e8a819f0f8c2b340bb8a7e159a05cc29d23c902de28384fa816b2a1456a8373152d02be52889c9136608d44f640979b7229345678227168d01f61f983f106c20a5c0c08d711da207c489183591ad607346b140798a8622c203bce752825018e0d386df01d202da02fc1d50ec9016e23b819080a714f412d82390476536c2268034809312948a4404786ce02ac2ca88a28087173c4a840418b921794a2a8df900ba47d2016c61b1d15009611f8b5300860094016804129521df2021c02d004a185479982cf0b56217c80a84e5066e40f417c815b029e05840b18e991df23d7c6d592f9085a109c71d90292062015c906404193a608ac52d40258b560104016823f059e3e8480a8ad7066e009402180470092055c2618e98809308fc80a80491df23e841148dab29320c1c06e82f900a601e4346822d09c644c2029c6291a0a10c421490392ad240c2024c31102965262023c4e31465010e1679015066e0be411f8fa115ae00b41d18f5f0e421c8c0a9814702ba1e643438e991df236ac318804501f61854097910b0d26010c03b80df0bcd010e16790151ebe051c77c8337005a010411f8fa115ae00942b582f902ba36ac1d187210f3218c430a81531d3203ec09786bf22c653447e7830b203e06f48bf80630e461a1c55a82270f72179c42180df2a8d009611f8fa1004a0e8c39087990c62184c5658f6f1685009617c9015004a36ac0ab814b1d323be43c681b122fe1b440218a490c261d547994043847e3e840218acb044e2d0a021d0151b56055c74c814b1df21e3435c86b3221603ec031823f1f4201143098d850f3a1e543748271049e4b2c530882305de19ec29c84b70cfd00960ec9015047e3e8426f807100c200f406e804302ce3be408c81b1004a0924185938f203e400404482c1008e01245a186131bde3ccc2e8843101fd012610282271596184c6c28ddb0f3a1bbc2f787730ae5011e52487a50c2617446f7402580e252647e78a4906760092021c2f906220c347e78ea3203d) (q (ReplayFast.packedGroup 6 0x46bc5f2812b196e2e7404e8c2900fa28fc0268cb900fe18d43ce86e904de094c13980750f2e45048d786130f2a449c3b988db1a7e18cc6f385ef0be206cc1c48719192e02fc0a28483227904ae5ce856b147e013465c807f0c6a1e5c8a0815502562ce400b899d02262b0404e813882ab30a459c8a3f009a32e403f86350f421c943ce86e90f2e45041d1839f036605541108227002e05d6560815f822626720aac26f235e08241628389078a0982095c221009a32e403f86350f2e450459c91af013a2f92026c04d013313ac04d404d813232b43348103009a32ca04cc09902a22e7204cca3f013232cc65b8b39023a1dd40954139a4262f92095c575192d03f60958da681f30d846ad4099947e32dc03f8cad0cd213ac9de820b173a09548808fcd000e4b247bc407f89c2325a026c04d19722ce4033d4a3147d013659c8c5f07da013411a8ac1133a5174656404d8c161d6c5f2809b133a31fc3349438806f00dc0769014806f1edc72390f325be01348298ea1006e41d4033905d00fe1a7436884c520e205340af8edf1ed2036466881db23e64052033d0f325be007c3db80f9221d00de879801f006e4a2482e40378f6e4b7c879801b009a00dc75090531a1a019c83584c520e2057ca0e930503463eb4a1c81cf0cb64544279846a806f43cc00f8155006e443c82e4037a1e6013475092df20a600dc00d87b71c8e0f2c09c8f6901b2026479c86a320ca11e4123843e813301f43db8e4721e6007496f9053009a3a8409c8f6901b20f2c8c38fab006e03f42629071029a3c1c97c809905f21a649c28265000d0556249848920ba019c835413982be1314838407fa31e45fc8779071029a01fc783406780fa4b7c82983cb00ce43cc0268ea1230e3eac01b87b71c8e335420f869d00c61314395907107de0534783822501f619da07cc46f20a6391c246848720ca41ac1e680f919a9049e12e93468117046402340898a86085a043c4d503810216032806104e101f6045807d0f2e021203ec07d011602168d9819d0c61020e2e1844302aa16da03ec795218208c43d08725228202140448083024e088403e8087107e072c17b82810fc2046405593d311e243c471640878442227c043889f08921c3c8a0876b05e20aac15785ef02ea4b9a03ec70f00fa0e74459883b1182219c2c787d8824f1c3c03e839d0116049c18d88b30b1e219c460883a824f049c469808b00fa072c597806e824f01f41ce8449113e021c155889b2592049a043c70f00fa021c04482c11061020e118870f0116020c09c811305161de40e582ab039a212209cc54d107622cc46081388517044c11c823b0a7a020c44b81cb0516393410a8bd91dd61fea118c231103a2034410870f118220445ae87c6833b1854468407d811601f40ce86170c2a214a0cec08b033a18c203ec07d013a0b4c163860d011606748d9807d0c5a21d431a82bb06c61724873918c85a7022c0ce91b300fa040442480870112202c43a822f1a590b1e045819d058e185446342c78c62022a157c843118221ba0e5c70f107e2304436419d80fa06740e5428b8e1e021c04482ab105e167441841cb8f2e072c045806b0f2a4304387828b10b223b430b82c710de0a04157836b054e237a157c6631a120aba163c08701120d12157c5cd296e1efa155c70f11821f3a145c2910397022c03587970e1e0a2c411880f0396005c40688c110221f1c5ae882083971e5c8a082211b0620320cec7970dee0214044828f0f2e01f40ce870f039602743cb82ab01361c3c460886d011641542fc85f710ea335c43342ab811620fc04d90550bf217dc4248cd71075072e045810110222304406419d8f2e067437b80850112072c148828f10190a46a7d809a83971e5c0ce809d03950a2e3cb82318dee4d0a0e5c5c10e1e23043e7860d04450676387884311820274437407d906a01f44098085011206743cb86f7058e0a4203ec07d011606743ca90c11116072c492836b2186342416941cb833a1e5c3878230833b022c318861510f901f641a884d0116020c04280890516204c0ce888303961be438882910462088400b85d90fa601f443f428b909a022c041828b1106072c38882311c7e21e2145c08b00de21e20cec08501120aba045c19d01160a2c0a887ca8517022c3e482ab0f8e1f0c16c80850112089c14542ab8556022c3f042ab8556022c3f8413990ce04e445c42ab81160aac3e985c5033a0bb41af889f1ab622d2176c08b0f9e0bb404380891c221c543d988770f7e067404587df0c3645c42e684110fce21743e142ed81161f220cec7ed0117067446b808b0dea468c155819d1112026c043808911ee38444398a951179022e0ce808b268620a2045c2ab0116163c0ce88d685a7313c3df408b833a0aac444808b010a21cc46b88f706e622f405584491c92475c18c419d833a026a166c60906aa0f9c08a84be8577021c04482bb10590b1e11387f6857721248fb880a84632184460883480ef027c05280ab0b1e05e40be828100ee08c47bd419da8ba0aac0ce883510aa20346ad8361058e20c20cec4eb033a19a430585e32486021404488b9103a0b4c448419d8cd202140448361277a21c427f82cd0576219443584e1033a040c43782d387da221215dc08501120aea166c0870112204c40f8811101e188c8df882c833b) (ReplayFast.packedGroup 6 0x24844be9143121104ee3148e4f04c6062c13a928506d63ac209ac5c70a76159c5ec800105b607341f9860d0c521e8439281371c9e062c13a8d491202259c8a18135123504de8e7896c826b07343ca90c1066103162e3853b017a08842b3800107e6183431487d111fe25745ec82271c9e031448c40bd800207343cb9141235e18a429d80bd037a0bc416b860d026a08e43e88e4f12b904d605e853b037a00040e68797228246bc306895d039a1e5c8a091af0c520bc416b87d11c9e0316131821e817b00040e68797228246bc17882d7018a25743e885c70a76159c1f981d1017a18343148e4f0c12098c7bf844912ca095c86284ff06d613ec9748322818b074429d855f027600040e68797228246bc4ae4001813607343ce86870c5a07a409a8001002e157409b82010616031209bc001002e536402982311639000600085c7039a1e743438200800307a418585c7026a18b429d8629000203160148c7a80030c2c18e85c70c1a06f4089911102d204dc00087b721e648ec15e80c5246504de09b816502d504d60f4853b0c1a18a469c87bd026a171c0e881d7022644447438169063a0c2c0009071026e05960b283970a4a4c7a09ac1e90a76183431485c11f6a03fc09a831725a507a60f48209002e14ec58e893300d2170472b885b03d207341048b1d1266170403482358f3a1a1c63d820184ee0802104c20903d22c72104c53b037a07a43068629039a1e84392820929f608c441b8833239e212a118d4fb002e08e429d81bd0c1a18a40e687970e1e393c72682d71af62bc4499844d03ea0d0c27e420985c653cc13e80331c9d07a60f481cd0f3a1a1c54185e0840f07343d08725239e249457941e98f7a171c29d860d0c5207343d087250f3a1a1c49b811303a22ce40618f7f03d2343c12b85cd18f623941718361059907a65828297073d073631a91b310c506f611d8d13002d068e5538e8900c505d611081bd0df21e1409e407f870a06f42e686f900fd05a630681e880fb01f4470414d80fa499a087c07d0ce1041603e873c802b01f400a40f780fa19da047c53b0c52023c69c9417020a166a047c1cd0c520274171853b0c1a3d8c04780171432171c2b480f7021e49ac94484152206066406388cd049611a2087c2cf201a366c21484270ffd03de11880c125bd023e0e68629013a0b3c1718d950abe023c806900b1d96107c2109259029a40da047c55f013a0b3c171860d0e6a55a406391870ce500a6314809d05c653342c485ab059e07340ba85ab013a043c2be82e3002e171c2b480f7011e024401480c100420d6c96f934506d60c740b484df02d505a631a87a10e4a06a4233816481ef16ac08780170ad20fcc2be8a1905c618a4a6686090b06073404e858904c600d47278111022a0c9c85a836b01ee1edc5d681690346137c31a87a10e4a06a61cf896c81ef005c04e82cf0b8e506c4728005068e114422c83910cba146c85480f682eb4e74103410f8b5605d404e82cf041202742c4900d049216ac11a836b021e06a4585839f1eca1c8421386e704e1043e1b585830b124034314809d05c614ec6818809021e081c213841f1f2a366c80584f5175a33941098908846b16ac2c185890c52340c29d82e3064e098ca6c88e5040e0f9c2ec803507e63ddca08898e84130b3c01282e304122a5c4e282e30c520b3c012860d064a0dac1cf87210dce08d4110855f04e601c433985851d9508d631482cf004a14ec3068f63105627148a282310ad22ac2118c2e30c520f740288035044b0a0c0c5420990564054314860d0b12160c1038f9509ea339455f4207a5d6000414d8eca83530b3c0d4822704c616247ca947700023b2a0d4c2cf040e06a42b585a9202906a600382e3093a18a46ca81a90649081e00382cf05c60be419c8a13044e40542d4856b0c520c9410482bf0fba081c35e42099f2a3fec8f28521069e1b644ba41a986d60be419c839f0e3e1bdc8a08209044a089c12f86dd232a08c41478ffb012a0d3c1a389111efa06a2118c2bf04f508961cf871f2282082437b82f9051a0afc35e87dc839b07340bacb19154a18a404e8063059e089c7ca81750b42301411285cd0772089c1468e770df20dac373887b0492488a112c495202e0dac378887a839b027417181cd02923bac1188225126108c60e68149013a018c0ba82cf04622a9c1c282271f2a06f42af86f90f0a402c14985e708ee036a118c09d23661e5c3ce87a10dee1ba4392823106d60e7c8618a890b9a01fe03f941a846314ec30682e30c5221ec19382490b0609bc91182211032005c2ec83f3056508961b094f516362bfc52b91b30c221e8473c87250b9a0e8c1cf941b028607641b582830442431c0fc8016839b18b404e82848397295c5d491e914f10676a0d85aa82eb0b3c80a415fa96a12720aac57f20610516471809a827317242cc412ba4f228f205fc2fb051901fe13a8e16809b013462f40679672267403f80671e3a2b0203fc067158232b471786310f2e450437b82f7235e04645f2836103e206ac04a829280cf019c659815f18fd013651f804d197201fc65994a3167101fe0268cb900fe18d43cb9141017e04ac1108d83167104ae05f8a3f009a32e403f86350f2e450400b8b391ce205d205fc04d197202fc0958f24817f013465c807f0c6a1e5c8a08b390442))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc03185cf0052161c2f0822702b21e0c3c2878122821b9c860921305e2488c6848baf05ae09241b58db282e704bc2e7806314b21782097c0870052054456d412590a21dc43838e8905ae00a40e181c506d6041612483d8810f018c30c82550b9e17843c287810e161db48608f530aee34ec2f78087060904060a8802881c303842e18b0e81c303842e0814881c317140828aa70202301c3d385610e3e1e0c1d1839f0bce0b2423b80e0820b040408285c317f504162e281050b862a6a082c5610bae17542e1888d0f4e018c38f812507460e7c0d9807c8203082c014403b813e029449282e307224cd499f817d0fa900a604d81a70076136c0e6879d0d0e0524014810100c616aca518b1b1e7a2c5c3148543020a0b2c087c5e10b9a424a082c5c5222217e45898cd7161d00a60d381cd0f421c940148105163608c457f4105834e00ec082814880ff49340ec807e805300ec0a481a7005225e44be889f19fe2472014c03b034e136c17181cd0f421c940a4810f0b1e2d74a0880290d02312c1b58d45188d043e5898bff29522be454f4105a94605ca03fc3730d1100ee0d3803b039a1e7434387970dee01fc08282210279041629e8017162609dc341407f80c6089c03f403b834e07a401d822100a70004792403b834e014c0f48209154e18440318815039a1e84392879d0dd21e5c8a082f105ee072c16e82df013a2a24167850d073e0e8c13982c506fa0374924803b0d1a045c0e08f83021e04142d484092061014e0f48209034e536429e81cd0f2e450408b8f250b520884a2f91af00a6446444b811312b1014ea6c812f00a62efa104ca571636082411a829115fd08d61ce81a7039a1e84392823197220e7a0f4c1e9034e08c430b86311bde3ccc3d084770e4a0e8c1cf8fed06ea0382118c54d02b107a60b981a70a9a0564a4981e904622bfc544919f1186088408c80171e3e259a118c79521821e5c38781a70b8208c48cf822103da358411a891d0473030c04d4235834e14f43ca90c10f2e1c3ca6c83630ef2044c4c283310d4a09d4a4a89588463295c58d820915de08961dd81ba8413009c49841e98d62524c2e687972836239437b914104ea39c41468aff044207b42248b12834f2c646248983034e2f245ae8c5c834f31c44c181a7180a0dcc3c481e91549069e4c1809b1632069c5e480c302920cf463880630b5649e411791af0e0a1bec3438209154a087e2f082930bce175406d42098cda074c100c32f1a19069e7f78b7b040231c41b588a9034e2a940318763093a0adc2a1933e834f3fbc5bd81f706ca2c640d381728403018c7f78b7b03ee0d9458c81a7054e2a920d3c62b012a069c0c08c5c83d349c40b941d78c420e7c89a912e817b170429e862d1e4a16a405e41d18122024c95e41bd85d2165a0d4d3ad27320aa47984199806e3dc20c9c01f22aa384c9b0418f8c3e0e3a0acc15915b5062e4ed91af13fd05b663a816d1942062c089899482db05b424e8b2b294628d20b6c151171e05b460d8b2b0316326c63a85cb00de12743058669263e2f6c1bb8994831705b460d8ab71936062c9de8b8f146a2cac1138dd91949062e0c9849c82db082c595816d1942062c24e816d194201ac0e687972282063a0b6c49d165605b455b94fb1935064e0b68b2a831f46bc04e8bda831708bc51a416d82da07343cb9141235e2f6c6498c7516ba26520b6c227146905ae34281cc82d30d7c0b6416586c20eda09ac09b022b16843128f0c822319a404d40d59e222b6205ec0ff23c9023e8a0895d124224dc9098908805318b4000809d004900060008117005205d400b40298c5202f408b8287013a0b3c2e380d50c1a14ec1718609011e159c50c83f30052062c08884bd1c9e3aec356818f011a14547ff411185c607343d087252a0612fc08a835916da0d841b581a8805314ec0478001022e0a1c50c80bd03a200a4314860d05c618240e687970dee09d409a84bf022a0444185940d1c2e2422088c0bd022e18a409a860d0a760b8c3048001011e286425f81110b8e52e48b2836b0b9a430c1c28a3e826b024404781690179023e05e8117050e18a4171808e822f536409a8117017a026c0b28921026605a6306853b0c520b8c30484bd0b8e159c1f982250325059631480bd0c1a14ec171860906c22d7474b81f1218e0f940cc4117826a000405e809d039a1e8439287972282005c1108a8b05ee046448f8c651551023e8aa92eb022d00a63168029011d04d6314853b017a53cc17181348277380c38d8d18826b0d7c306813481ab02f4171853b0c1a18a4a6c80d5200e0d7c09ac281267e096c44b8d91089d035600081cd0f3a1a1c3cb86f7027a089c3f440bd81aa171c0e680bd022608d40e841178a76183409983b281ab00040e687972282005c11091af10d202f4306862905e22f3416b8117112605d453d40bd800207343cb9141017a005c11080c5a35e256a05ec001039a1e84392862d017a031463187e9044e401ca7d932b01aa0e7a062c1350fe6073409a80c502761e8439289770fde26141cf83a30ffe0dc41b78685093e11dc0a64135a9b202f411080c5027604d43c7896a8277171c29d80bd0442159c1f9860d00022f640e687970e1e059409d899282cb171c29d80bd0442159c5ec809b00020b6c1f9860d039a1e5c38794fb0276) (ReplayFast.packedGroup 6 0x18443188797228200c46bb83b480732ccc51c8003009a00e40b78abc8073013400180312366470c8f48797023208843878047190100268d987970e1e4e7c01c9494800731f40018cb10a7a00c42e3804d11b2029c2b38083044200245f1807901ba309c337804901c22e6c6ec8b3681c30b8c1c8940d02f2034a06ec03100122f8c1b0800301ba32c2004c003196200c4004836501bb38f46554009800632c42e3853d014e159c11080090099029e0058031000632c40898abf0b8e01340538be301363a9c59b8f010013002459b40a7800632c4018807911b20fc41f9816506d601340018cb10062044c55f930f0b8e026c3368c27092a39dc13a8090811f173c8ae4003811e000a004cbc5184d000e3c18031000639b43c1804d0012170c06e4009957e09d459b87671479000e1f4800317c604ac59b40038f062364018836100f2194c0048003012a029c0558459157e038441c92bd1ae2144c0c440e187d209d44428b368007002400180790ca600c41b088d908d203849ea80d302f203d483940e1888e01e4329804d11b200c4070828301b903861b080e10cde432c76c912281c30d8489081f302fa4fb40d5400387d2013424d90e10bbe0c242e6800309390026018804d1cda2afc07082830bc217342e78457093a00146ff800881eb0d840f28d50801301e432988d9006211b48a4800907220dac6d18b9b184e39ac59b40e180f2194c02680dd8bc202462e685cf02bd023e59b8023147902361f68e6280f3002ca1c80318062266c04d93bd129601e40268379013613ac334839f285a1c8c27f86871bfe14a2043c3ed005100c6018807d83ce2662018c07d12421f8c0e687a10e4a01340188987112e04dc4ae407d926e38bc0a18227121101e6018896c80c710048e6857a807b185c0e487211fda019a018c09b126e00f44cd804d0062018c18d822123d202744ae40638016018c2e386f3008200f44cd81cd011e1e5a031c031013a24dc020803d133607343cb914100c62af472a8be080c724dc020803d133626fc3a140518016365a020c00b20aa026a011c22f004500fe000926e807b026c9de8031841600c44cd40398b9a01e2018c00b00620134308809b1296261c2e381c90de61c443d7822512b900c60948998805708ac139401985f204a44b882f9025237a44d5400d885600a2005d4cd1a0a183430585ab001a00c49f0800b0032337468e925b21fe1edc1008177005500c600585f70bea00c4a668e8719ba007c87a4031801a002c306860b26e6169c68e8cdd0f6e496c0ef802a801b002c014860d0c1600342d38cdd01da4b848798d17003e106468e84211a46058c686400da99a002c2fb85f50b36372c66e80ed21e6007c006400b80a200e407a8487095600e407a82d10c1a014401c90df0efe533430591030052105401f8d2309da33ec32b889d00163404102852319ea037428a8d25036a347c23d803d0792007c018848700c2196432892e70246050468086571a1a053c67680fb01ee06449538d268073014488186570072010444e4039a99a0144881860d07ea347c69080391a2d0146306860b00a216ac68e405180a200a4306860b084e16ac69040518052183432c86510c16195ca66810d07ea117c6708d1d1a1a10a469184ed0a2a148c0ad8d2519ea53140a0403f885e345a01ec03f007a33da020d4bb08c900ae014860d0cae348466e841f1a2e0fd46fb802f00a2417a00cc019012200ac04688ef272100a6014820b01360384014812f0082259c07c8bae808304bc014807d0082021c04d80e1277a049403180f9020237644a3412f80fa04bc0318041010e04045e2412f805201f4312809b0cd213ac323807d010e018c08091af0e0a1a1c37d8967008200a404d86690c1616840a4875b03a6087c5444125810e01f40318101175e01046ec8b4e820303840148221045e51540a4407d80fa026c0148101277a2de2080c07d18062604092804180fa31bc08080e100520104014862502022df40a4808700c6026c0708029130a03e447186e31baa301a043cb1b010e040456d8aff1262049601481118136041610e8870810f01f458b80290c4a051203ec07d010e00a433580e10c16435c4c2408780fa021c07080290136356c1b38984810f021c03e8c0700fa04145e582e3154e2c6c031812f0bc217341138125029204f4a0d86f904ea1b9c0888e76825f089c3c2878b0dce1c941cf811186d605ca082c07d154e2c6c16d80630346089c7258705020a0522043c07d010e2df2082c6fb027d021e031807d16360a8c553407d825e01f4043822900c5021e04380e10052041453c891d06c2356c550410580fa0384014816905f2038401480630ec635a4371407d810e041403e8a89123a03840b3802880fb021c03e8105234a29e2082c0290c1604140e9809b128e4ef40144105822200a203ec08701c200a43058d8100fa2a24088931e80fb018c2e78619285617841b5837d06f61e0c3c287810f161dac373876d21821c946ba8d3b0746056404281050aee09c423f807c820b0b8c082802882e700a4082826e810f186401480870b9e04bc0b981a70ac2056474582e300c60dac2f087850dce041491141a781c200a40b98d81025e173c0438b5f05c6018c2f087830f021bdc8608e171a1209d41b5835306c2259a0b9c12f010e)) (q (ReplayFast.packedGroup 6 0x356c3348003217a5154084408d92d62c0c0988797228230240468c1902262a340018b5d1766484c504408d983a307c60481310f2e1c3c8a08b031cce2a34045808d176504c60148c1d02623b22045d1af227208840454163976604ee04392788017002c09d415f801615c20acc00b03a50536005858c8297002c71c41498016065a0a2c00b05f9050e00590e68283002c8c5413f80163a9a09bc00b248504d60059438825f002c39a412b80161bca092c00b1b21048e00591328243002c86d411f80164c7a08dc00b2221045e005914c8223002c158410d801643a2082c00b0cb90406005860881eb002c38d813b0abe3dc2070d283139503767bf8f8281b7000c85b863100da14f400b86830b9a1a12044c00b031a022434182831c9a15e206cc5cd216e37ba050c1431365020e0a189c680db020c014807500da036408c80db00de038406e80a081c301bc6f480a081b701b403a81290052020c06c81210b8a047c0c4811900de03848d987970f2a1e848a090c10e4a036c9d48d590b9a52b49888af081b701bc06d40e180ea01bc041806d0052036c06ec6170c621e5c8a093a9164d036604d812903e20364478849902e2036c30b86310f2e1e84387833f000636f42c78bd681b704a41b384e70c6a2e045c5879715ba163c8a0870f00fe2d4206cc0d900de028627380a11a79036604d812903e201bc30b86310f421c943cb80030ea20364a568af081b31e9c6de8ab281432b743d38a6e802b101400a4083805201d403683ed09ce026c0018e9d025201bc1fa862f0f2e2d8460a876b0e1e1d4c0f88c09096a1324a36811918221d441ca8bb1207e451c004904120f205c432d8f0480eb01b40148075003300644a7407580ea30dc27380a117721ea48ac84ff01050286607808d96ba000a041c5cd00061abc60740758532020c5dc84e7227e01d2041c58f000501d6993952c80db01ac181807501b2020c036806b135623d44b0809b001619b43cd406d8106185c27f809b0cda07f4036852e810701ac4a7807580820364046862d005216ac041806b01b646cc3cb86f70c2208fc0f780a110ae29cc05789ed1c2e37bc6c58f4709ce01d416185d51a360532050c00b00d6036c8d98795224e430430881ef06ca230c08c811b09ce06ac050809b1d4e118c008846108b63acc4408565098e053c27f83ff2122373c84a8f151ee6343c33284d903620b2475540db974e025c8cf40d980820b2a06bc00b20a9023604680a78136002c1b2866d05fa490c165408d80d624ea041c62d0106058c04640838c5a029c34087b728ea00dc0a5815d0105029e0ab808d8b5600da041c39d1cba3ca47668f8901b206c40ed80d70d9d013628381832065011e336809a807314f42e080ff100253642248ce5042e083c72690af265d00c62e0853d2672216c18a40038106011c001808d00722d940188c210cd213ac4388df1009a040c27f849b0c3a327c612408d801600a404180471846000c0188c0b184219a4a1c8bb503a62a3c0468b048107082c00140478106011c00180a7026a2cca041c04701062cd2053c047014e00e457040a7809a011c0538a5d13aa0de473d85d5073e1c7c37b93d10e421b9c3b593c11eca00ac21680da814f002c0018031013619a40e940478006013402381110061020e001804d0062026c6f8887100f3126c6b74047800605440018047006227a45ca8df100cf126c024c02327b5011e023804d0136000c0828030808f00e4023804d000600c404d866909d637c44388103093613fc94d8b98808f00e45cb403d807615ea01cc09b277a000e01c8003008e01244f4803d141501260018049008e00e40338b6529261e5c8a08039000600c45828e71151e044c01380170442020a033c00300ce000c0248047006246cc3cb879d0f421bdc3438725239e01e45aa802714e204f41138ae080f337a400140498006011c0248e2f1bde18c42e687a10e4a01e40268f3d014e473c06e89f9282628ea06ec003009a3cf47178def0b9a528c06e9413166903760018e2f0c621e8439291cf00de2f32053c003009a00e45058c2528262ed4a598b0480f300e40124049808e2e5c00194930f422e5c01c8c231b7a0132023c0390092011c00181cd0f421c9403c8c23073e0dac4928be106e6013203cc0310092000c0e687972282044c0138017044201e4041c039160a46bc5da4079800607343d08725073e0dac018811300f2081c02640798006005c11081cd0f2e45048d78bcc8093000c0e687a10e4a1e5c8a08039004a012454783a3073e0dac55480790442045c93740798062076452e94d905e246bc16b8a7d06c20d4c14181ff035a08f40fc4049800600e401fc025039a1e7434387970dee04f4110803e808f00e42a68025008e088401c803105ea289c1178b1c808f153400181cd0f3a1a1c37487970ed600e401880250b8a011c0248b3513aa18a42a185e10bce09bc2e68557093609242db859f07d2511487540498e86000a023cda5000500e6020800b000600e42a680310596170c1114039806208e4005803920aa002c018803903ee19b4001804d0c220d9473c85cd0b9e3ccc65792430936150c0f6888104823ab43b0875d0b7d00e601c8be1008e02745cb8abd1472000c02686110c621e5c8a08e711665011e01c8be1013a2e5c5998003009a) (q (ReplayFast.packedGroup 6 0x18d43ce86e9044203740058ecb00e209ca005c2cf054a48ec0054037805217047da803720e2405416782a5241e49ac07a403f8a9200a2018c1cd0f421c943cb870f2282013461b8b47073e022c1b5806917e5002601888fb007e00240e68797228200c402980010f2a18b447f8907121e46bc0c782210a6616a469c4053807e00c447d80630f8a002444b805302ea23e2031c031120900fe026890d00630024026862d0062276401f8a0f004a28ac0e687a10e4a1e5c3879141009a022c59789fc807f029c018c09b0186000c01f80090002044c31685a9006100fe0048001007e005c0318017044207343cb914100d6062a031c06300df0604001406386c21b6488b403f801200042e3809b0c5a16a40c98029001200fc5ae8e8105c60d8401086bb03e206b40ff8d67097e479470a810106a6018c1878198807f01bc004862d007d01be0e687a10e4a26dc4e391cf13690026037806d010627244ef89cb19de276c2e0800881070ad406d822105e2467c38391b713e101be037804d0106026c03a835d1c7a2412041c06f01360134061807480df028403780830252044c0138017044207d46fd8275145e03844e48d4d13c1038693f89cb01c203dc0dd40e18b9a5224070406f823a01bc094c8fd1bd2244a08ec90100df01bc050c9cd13c63cac06d406f810601bc4f8861101b608840504083809a27b40268a0f1bd22932037c06f000501ae0e6879d0d0e23a43098082809b065c094816b0b8a09e40d1804d032e01ac08e8b6102d2281a08ec197025205ac2e28279009a04745c586170c621e843928167029e31fa08ec197025205ac2e28279034646cc3d08725032e013408e91cf16a10476392854d295a04720cbc16b0b8a09e431681a1032e07343cb9141009a069c0d48f3d17a6256c1b381b10c0e0b5c17282e715e20bcc04d800302321a540ca8140836305ac2e28279035201344ad8003009a3cf45e985430c5204040b583670b8a09e40e6879d0d0e18b4082866f03624a842f085cd262e3d5a0d8c5430c5204040bd868b04ee4bd20d4c16b0b8a07343ca90c10f2e1dac026892505020dac3c88003029e4f0c18d41a782d6171413c8197009a2f5c4c881a3829e000a0d0c04102d5065e0b585c5032e046c04d4197839a1e5c8a0804d032e2c9c8d7822f145d065e0b585c504f207343ca90c10f3a1a1c3cb870f2282013404d80030c7625a41b38f3d18220684144819704ea51342e692f50896355c58091391bda4c1a0d0c221235e2c020cbc4ff02d60d9c0e6879d0d0e1e5c387828903d609d413f81e30bc246f436f865f0681018e171914b210235fc337404d8a9a05ac0268063039a1e5c110870107d2000c078c19127ae02a4121406381e205ac17a816b01e2018c078804d005207343cb83ed0372244c480863b11fd060e2e584691b1211920bec1f10135013604d818302d615340be835f032e4e6414e804d0cf2000a0cbc0f102d605f41af818322e601340c88002809b05ac026801b126d05f60c1816b000605f40c8c27f0cf105f60b5854d035205f400d804c830703c40e687970ed605ac2e5854d06ce02ac17a82210aae0fa4a228895259201648f740f181e205aa026c1cd009a1e7434385cb006a02a449b80a38892342c234860309364e5c341404d888a24da00dc01b0b961124726804d2166028c220417d82d6227c49b417986ca04da0b5c2a100d60cbc0b54177827e026a0b5c17702d60a846dc8f3d1386153416581cd0f3a1a1c2f085cd24ee26fa0bbc54d0c5a08fc2d58faa82e713dc001416b82d6173415081cd0f2e1bdc3b5854d059605cc2a885331f764d720b9c54d05420b2c2e681cd0f2e1e9c1158db91e7a276c0b7d277000505a62a682f900d6185c31680250c6217143cb87a10ed61c940b484ef02de08843b494ad16120024586416f85f218b403584ef05c2185c31887a10e4a1e543848337072a52b45868feb060209240b941698c2e0be403586310f2e04740118aec823b524c3cc82f900d60684316802502d20be4316839d066e0e5430b86311dea1e5c5018afd023a2fca0b4c2f90c5a0e7419b87850c2e168c31887a102d205bc0bc817728a60a220bccdbd140608bc5f9417785f20e7419b839515fa272c1bc8173a01248ec8c2416f85f20e741ca8fa3233e093a0b4c221233e2bc207bcf350f6501be6f4861700de40ac07b81c90e4101be17c86171e6e2f5c037844917e6044c72b80da82cf52b45eb416589c200a2098c0031352331c0b281311869059665d866d06ca04dc64441638ea2000a0a7c1810502163c913867d0d52368a098c131073a00944d4839d0b1d04c61ce8bf102620e745f8839e82631c748608ca30c36199433184ff0b9a1abc64440f783020d841d1839f03b20dac36f8ed081e3026c039c5cb023501861178fab02623f0403081611e8d0186117802902623f048a98d8b00e601847d5854d07ea10547db802908a2117c7dc8e2107a2056c0a78e7f1dca18fc07d80f125f21a7407b84d705b214dc7ae4131a2a600a411784152901042656b89e3141e27347a48a10811b026c0848c19160630240468a09045e008c3728131047e0b3c139834b00e23e5401484810c8a10c42178dc91f3a10547cc4131811a19a40288162821325ac04685c1021203e460b4109811a302429e85c10136) (ReplayFast.packedGroup 6 0x6f403186df1bea35c401a835900124cc44bd40638cde0794066405f80c602a4062405580de01541b0939300aa035c01080a5013e017c044806d01a5017e004801700c6093202ac06f06c20a04574815906ae024c05b82b70cdd01360378002806f0154039811d0002004401b810f16c500de000811d006e01342c3807480ab035c0088001023a046c5b180da80230044105801a802305fc0fb801102324d341b281a50cda07dc29780e901ae04fc23080b1003a2a0496c84ab001e122c9868100802304649a680110cda039c74980c703ee0d940d2832900bd004608c81f706ca06949a6814f029a4e8c69b80d706ca07dc336813f002201541d48329235a040606b866d018605e40ce811b271604020a6c14d0a2a37c202ac23f00aa171c058414f81ae07dc336836505a20f0a080c1011f6105369a68eb301d219b40fb85ed0956118409f4011878e041407382ad002105261ea812b1ee9050e03a85cd0b9e05bc08e4141817a000a014c435005104f62198028826710940144131884600a2097c427005104ae2148028825310b40144127885e00a207bc421005103d6218802881e3101c014400389f6000a062c4fd000502f62248002816f112c00140ad82f6000a054c44d00050226282800280db141c00140638976000a030c4bd000500f606b823680730744109402d81e20dcc016402f84ea4af200dc0c5013603dc07a802f0002171c01c853b29b208541f983f1003604cca39803d1ae2022201ec09b01ee03d4017800129b208541f983f10036049c05e806d0bc21e0c01e9141242500be2a680f700c603d404d93b50b8611240178073113e111400d80a927ae11a42d58dcd00c2126c05d892d06e63d9200dc191003600d2017c54d01ea170c04d802f02860092017c0f50136128c2a680f70892018c01485ab0252126c252802f27ae1edc056801d003e443c3bb851509ee13ec3018217069a404a017c449276a15341f48245061200bc08e92770a8639d48098185016d04a601484a30892170c88e8469238204a41d282450f6e039c0cc83db08ae0534a4c4129a21e49ac92f412799d603da01cc0f70b5200e2092c94f121a09544d34001800204c2048c001012102d600080b4823b000424e411b80020ef2087c0011c850406000881681ef00044cd40f58002263a078c001165903860008bbc81bb000455840db80022c9206cc001182503160008910817b000449340bb80022c2a053c00115f5028e0008a968143000456a409d800230f2045c0011921020e0008bf880ff00045ea407d80022a1203ac001169901b6000896280d700045004063800226c202cc0011459014e0008ab8809b0004532403d800224fa01bc00113b900c60008a128033171c1f880ba802f13e40014009a116000a002c11902c5000604d81cd0f2a430401b8019000a044c0048001018600c40e687972282001401b80190226005c11080c303ea0a7c1b385c50c5a22dc0a04037801201340028019000238ac3cb87a122821c3c392803d006e00ec6458009000201340298f3d17dd014e002801906ce0004026807f1e7a30ca01dc36701560bd401d883d0486017402c80f1236100f60208018807717142a5931704fe2312013c5c302ed006600c80530b860064002862d02ee009200cc0011e4a00640e6879d0d0e479413b941a803300042e0853d001200747f34009800a0d84000800900da0274a7a80190b8a163c140803d007620f49008f8128a2483c96481890aa642c200cc00900da027414c4009800a00042e08027017a3452002c0050b8a000400c88cb00c60c6c11080091c561e5c8a080c480c7018c00cc0190082001200cc04d00d600644d5406b809a26ac4b8804d0c76258200cc019000a24941b581cd0f421c940268001073e37ac6194019809a0062034c7b724b6049a004c04d1276001400483630b8a01a40a18b1e801314f40e68795218200142e2800111960024018cb23164e2bc443b8b008017360c8d78942800b0004026800b000a00c479e8b4280d3000429e8009831a24da002c00b000a00c4034804d000200241138f3d159501a6000804d23d2467c79e8ba5013a2fba018c03100c7000429e818d000500c600580010659002e0008e2b0f3a1a1c3cb86f700163c94110813d1251002e02689aa800b000471587970dee18b4012879d0d0e3c94110813d123e34c449040018002013403a80010016014c00180010136001417194fd0b8a002c17382e505ae181c0e687a10e4a1e5c8a0811b006e0bc4110831b02b21a540ca8030806f01345a38b07239e2bda018c36705e20bcc1108119036d002e04d800505ce0b8c30380010a86002c039803719ae00c46854037800a026c005807305c60b9c3038629000200dc055836705ea05248d84037800201f2002c001000a00dc029c62d0596009201bc005001707343ce86870c52000431680250b56027408740058136002c00294fd0b8a150c3148101039a1e7434380010c5a16ac097819f006e01f444f801b1c9a02a4051403780e60d9c17a8d5703fe090a005c5430c52002c04d85c5039a1e843928001009a046c5e88c8b239e303a005c101267e096c961835f04b60a0409240018002026c005866d02be002c01b85c101b604ac9b6403781b2506a005c02909ce170406d8009005218b419b80370abe)))) (q (q (ReplayFast.packedGroup 6 0x3f40988154834b12940a1415b81ee049c6d041539b3e4084095902480230664008410981ca4b349488528803f026c00f800702b6054c0a1402782ee026a007c027001d01ce013807281f3009c084400181f2000206ac02701a9045608a800081fb03f4000415582aa00020d1cf0d0001061e0c380008337066c00041a18eae00020cfc02706950676013920e8333009c6fd4197804e38320cac02716fd064e01391c483231934000418f9bc600020c6c0270f99062e01391728313009c78c4185804e35aa0c0c02717b905fe01386b682f7009c81f4179804e25da0bbcdf1000105d6240800082e7223c0004171804e27ca0b7c027235505ae6fc800082d3009c5dc4167804e2eea0afc0272a5d05460138ad6829f009ca28414da8ba00020a1d45b000105060138ff2827f009c78d41398bca000209bcd5b000104b601391bc823b21c4000411b904a000208bc0272591043e3278000821b0ccc0004103804e0da2080c4eb000103a6323800081cf190c00040e58cd20002070c6250001037e01389e281bb009c4a240db804e25ca06cc0271761035e01387f8819b009c4b440cb804e281a064c0271601031e0138c10818b009c60740c3804e24ba060c027120102fe0138970817b009c48d40bb804e0e5205bc02705a902d601383988163009c58440ad804e2732055c027160d02a60138b0c814f009c61940a58b420002051c02716d502860138a6a813f009c56c409d804e2da204cc027059d02560138a108127191400040918c960002046c02714a9022e0138a92810b009c54c4083804e2a2a040c02716dd01fe0138c3080fb009c53b4077804e396a03ac027059e08fc7ce401f80023b1c09680751d6a04ac6a9801f25c23a5203ac075003f3a5400080271d523b1c09681271aa603dc75a8081003e483c88740759d2a009c907926a80df009c046406b804e55d2034c02723b23faa031c5c30125016e000809b1be224aa02cc001013637c447e4057843238a2003c0010132000401380590c4a193432586530caa001c3db8057081e009c167900e80af01a411f40078002016487e90671b6a04ac82b8589000e049c826838720da19342b59225241a3ea40ee8057280a39048ba868d24110166833805b00c601646da406380c603b4807406380b63e1c879405ba0ae419c0958db501ee4134970900e80b3049c8ab904c80ab000402a812b207a157c31e81171ee9015600090310abe18f408b83d480a7009c11f8097059e018c023404d807a291a023c027047e025c1678f9e8083000429e85c10cd2040c472838d03be1dea01eca2f000213ac4898001004e00f44ef93bd13e219a450a813514060ddc1678027072a37ec80e84c1203100f60008027277a27c44ef8669142a244c6f8845d08be03e450183951bf604844e382cf291238c482d403b804e0004167900b0c8a409201bc0010cd204e2018c151000100be05e92f4805b186430d816c804f082c000402580de5032010c3611d5e1714140857b076a01dc1ab401b8aaa05ca00cc01900363704093907e803703dc0988dc4803341e46df812b20ed00466d690450256049c82191572081003e480822f12e100266db904f02624162000c01b000200641b2809b0cda04dc06d40018036000402080188003002400c80010022026a000c019004e0064023801906ca008404d807f00b204140fb80c3007a44e4a4b86df00021bfc073804d011626f4860800f09fe17a46ae4021803205c411c80190002046c045809b00fe016401b93371a5a008c2b5838107061b943c1808500aa178413785e701be094402d401980360064045802d004a008400c80db00fe03741b9836702b219bc01781d901ca49ea017c373248a3d6c0b881191dad0096012802d80320362012c019004a002403f837324e20162012c0db003300bc00c80bb00ea050c0164019807600bc00c82db004a01ac01880a3016a02f494788e500a609d42e6861b19e2456a018c025005e00c48d787050df602f47dd928e806301ac2e1802f044e00c41b991cf092a1c7c048870f263501ae012802f05b600ec04e80a1017a4a3c47282750b9a10ec05f83a3073e08cc2f081b30f061bdc1a4828e80bf021c2a74025804a00ee2e1827902b219bc055811306ce170c05e90b3015a017a017c03b003201f40538083013e0254035811d0b9e1584000853d11d21e0c37b80bd005e0a3a035c09f012a006403e80a700d6089c14986fd0f16029204fc01901c201f4053809f00d62964052409f8b86020c08e85cf0ac2000429e81af012500ee00c81130076044c0008019014e027c3c98783014b02942f0409f8226000400c809f014d02962e6816e813f08bc035405f817a050402f810d0305024e05e8ce880e726ac4a7942d12e1018e7ce806181ea361a02ac22f04e500d607a8db0801300d42e08008806b00d404d404d83ee51ec4528880806b0d84037800900be06f401a931306b216bc02680c50112018201ac36100de06f402f80550c0e0bac0628093006a1b7c0fb80248043015406e80198b86002200bd1550031002603780090126030406480cb0042013409f850e80130d84082800900c606f402f801700c301847aa8034802f0d8402f81bd002e147c36f81ad0069018e04480b7009900261b08105001202dc02680c5092e441a004c05f06c2) (q (ReplayFast.packedGroup 6 0x1c018806306d600640b8802500f500767e087690a6a041a00cc0631002026c0d180e10202001c018801902d2059c0bf822f004614d43508fc08033018c1b588010136068c30080e1020203940188033031601449fb826b003a0064a4c87c1016d00660808019025d00760e780890346038408080e50062034c0fd85311bbe233c00e40339002026c0d180e1020200c404c8077003a006400f804b2a86010a00ed49904d2007401983fb007d010e400804280ef02640d180e1020200c40598019003e0694879804306c23eb2031c0771002026c0d180e102020394018806300a2048405d908909863a943d5801f19b200fa031c09b00ee068c2fe80e101de128c03140ef834617f40708177023a122403140779002026c0d180e1006201dc482814d02ee03e424d8f6480ef068c07080ef031601dc0828d11203e06740c9957a820b00c413540778346038408080310176050403b81850166006400f812f12f6058c91f40ef8346038401880990166042c0828031017600640d185fd0c02038408080e50a6217b409780ef0bba07544bd813f1e4616fa085c099203d041601880bb06c2010a02dc0e50202046c2e381a30c1e001c018894900ea05dc08e85cf0215001e003803100b6170403f8afd013603fe000894080ff02a4575804d24c6056c5a5405b800e016c024c09b029a2502003c007013500d6026825529e21b941374007800e016c0a681a301c2001c02482d9009a26aca0789ae800f01240268035000e172403f80e5022a046c11081731b061c1437490b9135d01fe00380ff00920134018807f1982075c4ab818081ff1724018819b02d604e41eb81a0800f026401a804d013603940d181150bfe17f408285c71c26539c08d80ff0212018411e80071b55041602482d9009a264455981771d12126c4024049813600c40268101034603840828ba70092255424d8176820b2eac5c98b8b0127171c6a08165012503f60269083015903ce8288b2681e32d0ca1580aa81d305cc04d40e78b9204dc04d40a38242274203ac09b022a2e1a02dc097033d005610180148087100c0cf40398072173c2e6804300b627bc0518b5b10ba2b9a02dc075013e01a402d8f6480eb000c03a80af013208fc07380490136126c080814281cf02ec0cc8f9680eb03847304043974a27b404e8ae502d22d64938839f05b6142c53940398b9e17340218ba50006150c4a780391709010e2e680750b9e27bc57380490136126c0bb804280b7126c02d4075800601d4057809b0202050c24d80871ec1037e072805080eb4c5c2e2835f050201d439440b5824223fa049c0f12149024601880de80eb01dc15c4029827a4d7c014405580ba33ca003c055000d01868b7800680a748c4003401f82ae001a00cc15d000d003607380068013024c0034003800e0024001809102ba02941fa800d003243c46cf80f520450066003800d0122024c052800907ea04b4812400d800e0244049815d001a0064094832a8033001c00680910126000c8789036801b000c00684c5003d00260038091014a006403a809b0126000c073852909fe057407081d9021a02ec02985cb0012123c0a5816f02a9014e00380a50126018402940758136001c048800302ba0294073809303b214a4028805309fe0186074823f013201d403081748033009c001c0070122029404980f300064dc40ae83f5094e43e40739231021a02d400c80fd010e065a07ec007021a048c0ca4003800e024407380e10006121c07e8051021a052a07ec00701224de424d815d014a024c0ec8105047e03f47cf81271b0d04160038091014a08fc9bc8003090e126c0ec80fd24d63e6207ecf6702a1000e003809121f2024c0ec814700064de407e85931c16381c3fa40fd89363d9c0374003800e03f404880e708ba04140528df701e6096487c836700a250dc00140fd800e0434048815d01ce024c0be80fd00a202ec0b7801881fb001c048815d01264de407e412382ca42341169098816b071c05a4091800e05840708090801f001c007810d045e253c16c83790246049495d911a8247001c007810d045e253c201898b0b9639ec2e694b5282609d4a448960821f03346ec893281d7040401f40e9800e043405793cf02a10286050822701bd024609880e880f723f41bc80c0800f001c01ac1010135002623281230305001e0048099000e04cc80840078012001c04c81b129164032003c1b1001202648088007006a026c072800d00f62eb4298407b80120264805401181ca13fc294400982a606c4004809b01ca043c2d285c901d6061a004c1b1006a001c08b81b1006a001ca458009013603940d485a51d7a3ecc2af855b00f6451415e835f0176004203dc07b02a6514c0c781a701c20644048820d1ddd063e0c9819d21f501ee0a9826b01c20244329865500f500260c78008836303840988090826704cc07b812b000e402c8a98d9a835f07640a141a9821e026a0d3c15304d5015e02b8266825f03942964035834e04bc8ab803520b1069e0d3800d01ea36ba0d3d04f025236da097c133025e36da0c7c18f1b62049c825418f81ee04ac6d740eb81d603940488bad230e4c820adc115013505560ad815501ea04cc6e0415b9b8641f4095908480d301a48ea80a882ab3714097907e82a7063c04d413181ca026a07ec15302b6) (ReplayFast.packedGroup 6 0x7c0088015003a0484062401f8262005475e801d8262003c0098015003a0be400f85c902f2047c0b78762803f004400780be803b003c00cc03101b9003e00a8031001e006400e8955003a003400a80130062003c2b581d712ae05ba00ec131002a3af4007401981d204c42e4942b023e05ba007c03100260044006809b003200744a7800f1bb1007608e807902ed006600889ab00620034009801500222e9c01a81d704420dac0108168802b00340058015001a0064018801d0546037200ec019001a089c0164019802a02f400a8031122e209c4944015806204c400a80130022003400c801d14ea02149318a871d022aca00ec015002600340038099044e0a8c00f808080332b3c1518ba6802b003400580310262007400c800d002a173c0688023044e29a47408a6e804700640038099003e003200ec019001a00542e78619002200c45288d4716b203441b5801d05e20b5c012401d8b9e427a00cc0150b9e003400c8007013200c40508211098e130c01d855f02e9006600a80110062027200ac5cf0022003416c8255219e0054151808a802b00341518131001a1d8c2e782d904aa433c17c815f1d02020a008c56b0a9a00a2006c013013600c40068007003a02945a58009002100362b5800d0046170402b400d800e002400a809b001a00645a34023800e00242b580270b4a00ac7e68255004600c45754023800e00240118014805700ac00380090ad6009c0a78ff92836064c0ce80070012358c03580ed043500ae0038009013603942b58027001a17342e78b470082506c2aa938f0056045c096853080573f342b7902c805316940034027803a009c04d803100fe2bf42e080fe804f00c426f8007003a029401380110135009e00a84df0047006404d401d806200345a38007002a2b9473d85cf168600540068003014a2d1c018802315c9004600a804300222b9a00cc6190b9e23a43dc878103b204bc860933c801b021c00e800d000e00242a68047012e299c7b080f5003100762a680070b4a026c0038009010e000c00a800d0a9a050c097849b09fe1ec47b0803114a1003600a8049000e002400685e10f061e2c04d876b0e4a0e8c0ec8143025e126c27f84b10bd2017a006c007001a00740ac8932803b01242e285cf0b9a001c0068121005e24f200cd3c1108200aa00ac019015602b400380a5016202a447487850dce005400e8270802b005400c80ab015a001c05280b1015223a43c286e7004e08843b685cf0c32002404c807104da15dc01883ff22020522013c0ad003202ac00380a504de007601880d48033001c0568087002a06342ab876b0f061dc4375854d047e02640ba827301ea179a00ac007001a056406140138016001c04d804d006e02b400680090a6223ec4e8849b026a03f47b2400b80620064003800d009a004c0058151014a0254060801502e23a04065401599be126c013400b800e002c0604013809a00640038013002a007401489ed014a023c4f74029801a153405788fd0242279a00ec1d9009a00340b8801d005202ba00ec04d014a27bc02c80790039005600c8013009a00544f785cf0f7100a602889e6802b001c00c8013009a08840528039015e23f41b3849502e200cc4f34013809a0b6430e8379007a0e849e78d7311ba1c7c390871d00ca4504385873921824ea49598d59008a06fc07d85d7280a00548ba80130d1a0a5426884d50cfe0f3c014403d83b2008e10e801c80330064026803d1bb20064026803d000e012c01189d880970064026803d06f2021c2ab84390ee1008e0528022807b035c060809b02ee0474065806d1afd006600c8031139100de05681d900061ee42e789da8033024400c802d8132001c00fc00900360bdc26184c71f3e4864812401b8136002438291410d0e1c7c2f383a3093606ba00cc007001a006c00c801f06be051200fc0b513ed006e05188fa8033026c01e800d003246bc37f90c1001a00241b987031a9a076413a852d09fe199c33285cd296e00b200cc0c10242032a005c00d02b1001e04d804b01ca00dc0038019044200c400d800b00a2043c4a4400b8346183c07085ff020200c405d804f0015006e0d180e5022203840b981f102420d9c3bf81ab2a42007c075400b81ca002c37f90c10cca342427f816d00a6006c355404f806205bc01880e5024205ea025c019034603848aa804f23ca36ec11f403f8bba506a01bc019000e00c404d81010346038401f836b00d2010c025803722aa013c11e91e501c624d40498932809f013c02e80ea806f006404d803f06d600c403480370097068c2fe860101c208fc3bf8c9d041e0154a3080ea807f026c0d180e10202006411080070062012c078919b007e2b9a025c031000e026c0d180e100b602b402580b080b7026c00380311f0a006402d85cd1d15016e7da805d01ca506c05c93af23c9012ea158763013d00ce44d8189114607fc0d6811705063c3a00ec09b020204ba00cc0070062026c07281a301c20064019806300d2010c025801d0192161c028808c803b15340188007034603840218069020203941bc80f315be0144528801c8097006402588010155012e00c803100c6026c003837900b62b92021cae706f202c201fc0b1002350b47b2849b002100ce00c809b034603840038031139202b4011c82713b5006604d81a30c02))) (q (ReplayFast.packedGroup 4 0x2940078005001a00c4005839f0e3e45045c38e71155d001600180310136001c0528009001e171c0028099002e0424008800102ce02ec00940118062000c00380a5001e00444d7800f06f22542008c09b0006171c0188005002204dc00380a50012005c0848099002606141a3803e8027026c0038009203a406c07b812b203200746ce40118206007a002c09b001a00c40018007014a002400780df0226039c0b380bb073e05b44d790690e421c740b2907f0e1643044a892b309aa44da001c0110052001c009800900060054002809b0286126c010800d000a3d9400d85e706d644e417982f714b20b5c0128a5300322f42010c0070012026c0a1849b0232058c7b2803102d1007e0989324803b04c403040198262048200ac011005200c400380030012026c098852d09fe01ca008c0290262026c0038009001a000c00980670a610016006800b0022021c0068011000a08bc2ab87710e0e00a40018015045e3c8417b811911e2006200ac1310052000c008800d045e155c3b887070dfa49e40028099047e0bdc00a807d026a02f200ac29303c23d02002c011010e00340148013045e04ec00180d9019a155c3b88707000a0bda008c131001e029c00180070012026c298811700de0594008823f02a205d2008c13102b202fa007c131001e) (q (ReplayFast.packedGroup 2 0x1400480db0136000c2e38031000e02940078113000205dc04c81670176033c00940098006001c052800f018e001600780050006001c052809b001205cc4c64009801a000c00380a5001e00241bc800b15a5003600280310006003c03a400b800600340058227000a001c052800f1bb2323a004c003000e) (ReplayFast.packedGroup 0 0xc00380a5001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36582 : (runProg 6 (evenMask 217) (s36582,get4 s36582 0) p36582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h46 h52 h56 h64 h76 h84 h87 h90 h100 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36582 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4158 u45 45) u84 84),(R (R Z7641 u24 24) u52 52),(R u1 Z4 1)⟩,⟨Z811,(R Z5113 u84 84),Z811,Z811⟩,⟨Z1767,(R Z5592 u100 100),Z1767,Z1767⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4442 u48 48),Z7779,(R (R Z190 u84 84) u100 100)⟩,⟨(R u117 Z1058 117),Z5229,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),(R (R Z5732 u38 38) u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3326,(R Z7096 u24 24),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4908 u14 14) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R (R Z5341 u38 38) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6486 u52 52),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3564,(R Z7252 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z635,(R (R Z4997 u14 14) u100 100),Z635,Z635⟩,⟨Z1566,(R (R Z5456 u38 38) u45 45),Z1566,Z1566⟩,⟨Z2645,Z6785,Z2645,Z2645⟩,⟨Z3826,Z7479,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4223 u45 45),(R Z7705 u24 24),(R u65 Z24 65)⟩,⟨Z864,(R (R Z5133 u84 84) u100 100),Z864,Z864⟩,⟨Z1820,(R (R Z5625 u45 45) u48 48),Z1820,Z1820⟩,⟨(R u57 Z3033 57),(R Z6957 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z288,(R Z4492 u100 100),(R Z7825 u52 52),Z288⟩,⟨Z1109,(R (R Z5251 u48 48) u100 100),Z1109,Z1109⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5802 u107 107),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3378,(R (R Z7135 u28 28) u52 52),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4929 u14 14) u45 45),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1386,(R (R Z5367 u38 38) u90 90),Z1386,Z1386⟩,⟨Z2497,(R Z6682 u52 52),Z2497,Z2497⟩,⟨Z3616,Z7283,Z3616,Z3616⟩⟩,⟨⟨Z695,(R (R Z5037 u14 14) u48 48),Z695,Z695⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5492 u48 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z6832 u24 24),Z2694,Z2694⟩,⟨Z3864,(R (R Z7520 u24 24) u52 52),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4286 u48 48) u90 90),(R Z7733 u28 28),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R (R Z5172 u48 48) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,(R (R (R Z5655 u38 38) u45 45) u100 100),Z1899,Z1899⟩,⟨Z3114,(R Z6996 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4594 u48 48) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5291 u45 45) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z5846 u48 48) u127 127),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3430,(R Z7161 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4951 u14 14) u90 90) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5402 u48 48) u90 90) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6733,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z7400 u24 24),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5066 u48 48) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,(R (R Z5523 u100 100) u107 107),Z1655,Z1655⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6849,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3967,(R Z7562 u52 52),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4371,(R Z7754 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5202 u90 90),Z943,Z943⟩,⟨Z1966,(R (R Z5687 u48 48) u100 100),Z1966,Z1966⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7042 u24 24),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4654 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z5319 u45 45) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2244 42),(R Z6094 u52 52),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3503,(R Z7204 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z591 76),(R Z4973 u14 14),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1536 126),(R Z5432 u38 38),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2607,(R Z6753 u24 24),Z2607,Z2607⟩,⟨Z3752,(R Z7445 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R Z5088 u84 84),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R u65 Z1700 65),(R Z5560 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),Z6878,(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4091 u14 14) u45 45),(R Z7596 u28 28),(R (R Z4091 u14 14) u45 45),(R (R Z4091 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4184 u84 84),(R (R Z7688 u24 24) u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z5118 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1776,(R (R Z5599 u38 38) u107 107),Z1776,Z1776⟩,⟨(R (R u121 Z2964 121) u125 125),Z6900,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R Z7792 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5235 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2012 71),(R Z5741 u38 38),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3337,Z7104,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R Z5347 u90 90),Z1370,Z1370⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6542 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩,⟨⟨Z646,(R (R (R Z5005 u14 14) u38 38) u48 48),Z646,Z646⟩,⟨Z1579,(R Z5462 u38 38),Z1579,Z1579⟩,⟨Z2649,(R Z6796 u28 28),Z2649,Z2649⟩,⟨Z3830,(R Z7484 u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4247,(R (R Z7710 u24 24) u52 52),(R u65 Z28 65)⟩,⟨Z876,(R (R (R Z5141 u38 38) u48 48) u84 84),Z876,Z876⟩,⟨Z1827,(R (R Z5631 u45 45) u127 127),Z1827,Z1827⟩,⟨(R u121 Z3059 121),Z6966,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z292,(R Z4508 u100 100),(R Z7835 u52 52),Z292⟩,⟨Z1115,(R (R Z5260 u38 38) u45 45),Z1115,Z1115⟩,⟨(R Z2078 u100 100),(R (R Z5818 u45 45) u48 48),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨Z512,(R (R Z4936 u14 14) u127 127),Z512,Z512⟩,⟨Z1391,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1391,Z1391⟩,⟨(R Z2501 u110 110),Z6713,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3632,(R Z7288 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R Z703 u110 110),(R Z5045 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1637,Z5501,Z1637,Z1637⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6836 u24 24),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3880,(R Z7526 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4311 u90 90) u127 127),(R (R Z7739 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z917,(R Z5178 u84 84),Z917,Z917⟩,⟨(R u117 Z1905 117),(R (R Z5661 u38 38) u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3119,Z7003,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z324 71),(R Z4602 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5297 u48 48) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5868 u127 127),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3446,Z7166,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4955 u14 14) u38 38),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1476,(R Z5410 u90 90),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6738 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3690,(R Z7412 u24 24),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5073 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5530 u100 100),Z1659,Z1659⟩,⟨(R u126 Z2816 126),(R Z6854 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z4059 u14 14) u90 90),(R Z7581 u24 24),(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4380 u38 38),(R Z7760 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),Z5208,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u110 110),(R Z5696 u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7051 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4675,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5325 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6202,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3512,(R Z7217 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4980 u14 14) u38 38),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1547 u90 90),Z5437,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2612,Z6758,Z2612,Z2612⟩,⟨Z3775,(R (R Z7451 u28 28) u52 52),Z3775,Z3775⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5094 u45 45) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1712,(R Z5567 u48 48),Z1712,Z1712⟩,⟨(R u57 Z2939 57),Z6884,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4103 u14 14),Z7607,(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4199,(R (R Z7693 u24 24) u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5122 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5603 u38 38),Z1790,Z1790⟩,⟨(R u57 Z3019 57),Z6920,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4471 u38 38) u100 100),(R Z7806 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5240 u48 48),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5752 u38 38) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R Z7121 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4919 u14 14) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1375,Z1375⟩,⟨(R (R Z2452 u107 107) u127 127),Z6602,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3593,Z7267,Z3593,Z3593⟩⟩,⟨⟨Z651,(R (R (R Z5011 u14 14) u38 38) u127 127),Z651,Z651⟩,⟨Z1591,(R Z5479 u107 107),Z1591,Z1591⟩,⟨Z2656,Z6811,Z2656,Z2656⟩,⟨Z3840,(R Z7491 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4259 u90 90),(R (R Z7716 u24 24) u52 52),(R u65 Z32 65)⟩,⟨Z880,(R (R (R Z5158 u48 48) u84 84) u107 107),Z880,Z880⟩,⟨Z1836,(R (R Z5637 u48 48) u127 127),Z1836,Z1836⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6983 u24 24),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4518 u38 38) u107 107),Z7845,Z296⟩,⟨Z1121,(R Z5266 u38 38),Z1121,Z1121⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5826 u45 45),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3412,Z7151,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4940 u14 14) u90 90) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1427,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1427,Z1427⟩,⟨(R Z2506 u110 110),(R Z6720 u24 24),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3645,(R Z7346 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5056 u14 14) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5510 u38 38),Z1643,Z1643⟩,⟨(R u117 Z2758 117),(R Z6841 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3884,(R Z7544 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4334 u107 107),(R Z7745 u28 28),(R u65 Z65 65)⟩,⟨Z922,(R Z5193 u90 90),Z922,Z922⟩,⟨Z1951,(R (R Z5674 u100 100) u107 107),Z1951,Z1951⟩,⟨(R u126 Z3200 126),Z7017,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4619 u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5305,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2202,(R Z5986 u24 24),Z2202,Z2202⟩,⟨Z3471,Z7179,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z583 76),(R Z4961 u14 14),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1490,(R Z5420 u38 38),Z1490,Z1490⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6742,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3707,Z7418,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5536 u38 38),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2831 56),Z6864,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4068 u14 14),(R Z7588 u28 28),(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩⟩,⟨⟨⟨Z141,Z4403,(R (R Z7764 u28 28) u52 52),Z141⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5214 u45 45),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R (R Z5707 u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,Z7079,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z368 71),Z4703,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5329 u38 38) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z6322,Z2334,Z2334⟩,⟨Z3522,(R Z7241 u24 24),Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z4985 u14 14),Z599,Z599⟩,⟨Z1556,(R (R Z5443 u38 38) u100 100),Z1556,Z1556⟩,⟨(R Z2634 u52 52),(R Z6762 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,Z7463,Z3783,Z3783⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5101 u84 84) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨(R u57 Z2947 57),Z6888,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4119 u14 14) u127 127),(R Z7616 u52 52),(R (R Z4119 u14 14) u127 127),(R (R Z4119 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4208 u100 100),(R Z7697 u24 24),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5619 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3029 57),Z6939,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4480 u100 100) u107 107),Z7812,(R (R Z269 u14 14) u38 38)⟩,⟨Z1105,(R Z5246 u127 127),Z1105,Z1105⟩,⟨Z2024,(R (R Z5796 u48 48) u107 107),Z2024,Z2024⟩,⟨Z3372,(R (R Z7126 u24 24) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4923 u14 14),Z440,Z440⟩,⟨Z1379,(R (R Z5361 u90 90) u100 100),Z1379,Z1379⟩,⟨Z2487,Z6634,Z2487,Z2487⟩,⟨Z3610,Z7274,Z3610,Z3610⟩⟩,⟨⟨Z683,(R (R Z5030 u14 14) u45 45),Z683,Z683⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5483 u45 45),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2660,(R Z6819 u28 28),Z2660,Z2660⟩,⟨Z3860,(R Z7514 u24 24),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4266 u90 90) u100 100),(R (R Z7725 u24 24) u52 52),(R u1 Z36 1)⟩,⟨Z897,(R (R Z5166 u45 45) u84 84),Z897,Z897⟩,⟨(R Z1844 u52 52),Z5645,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3103,(R Z6989 u24 24),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z306 7),(R Z4531 u38 38),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z5283 u107 107),Z1126,Z1126⟩,⟨(R u57 Z2099 57),(R (R Z5837 u45 45) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩,⟨⟨Z531,(R (R (R Z4945 u14 14) u48 48) u90 90),Z531,Z531⟩,⟨Z1447,(R (R (R Z5396 u45 45) u90 90) u127 127),Z1447,Z1447⟩,⟨(R u57 Z2521 57),Z6725,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3654,(R (R Z7360 u28 28) u52 52),Z3654,Z3654⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5061 u84 84) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1651,Z5515,Z1651,Z1651⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6845 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨(R Z3927 u100 100),(R Z7555 u52 52),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4347,(R Z7750 u28 28),(R u65 Z69 65)⟩,⟨Z935,(R (R Z5197 u38 38) u90 90),Z935,Z935⟩,⟨Z1957,(R (R Z5681 u45 45) u100 100),Z1957,Z1957⟩,⟨(R u126 Z3206 126),(R Z7029 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4644 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5314 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z6006,Z2210,Z2210⟩,⟨Z3495,(R Z7191 u24 24),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4967 u14 14) u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1498 u125 125),Z5425,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2589,(R Z6746 u52 52),Z2589,Z2589⟩,⟨Z3716,(R Z7437 u24 24),Z3716,Z3716⟩⟩,⟨⟨Z758,(R (R Z5082 u84 84) u90 90),Z758,Z758⟩,⟨(R u65 Z1692 65),(R (R Z5552 u48 48) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2851 u53 53),Z6871,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R (R Z4079 u14 14) u38 38),(R Z7592 u28 28),(R (R Z4079 u14 14) u38 38),(R (R Z4079 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4427 u38 38),Z7772,(R Z163 u12 12)⟩,⟨(R Z1046 u53 53),(R Z5223 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),(R (R (R Z5725 u38 38) u45 45) u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,Z7088,Z3322,Z3322⟩⟩,⟨⟨Z387,(R (R Z4904 u14 14) u84 84),Z387,Z387⟩,⟨Z1341,(R Z5335 u90 90),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),Z6374,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3530,(R (R Z7246 u24 24) u52 52),Z3530,Z3530⟩⟩,⟨⟨Z628,(R (R (R Z4991 u14 14) u38 38) u100 100),Z628,Z628⟩,⟨Z1560,(R Z5449 u100 100),Z1560,Z1560⟩,⟨Z2640,Z6773,Z2640,Z2640⟩,⟨Z3789,Z7470,Z3789,Z3789⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5107 u45 45) u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5586 u127 127),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4140 u84 84),Z7629,(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4162 u48 48) u84 84),(R Z7643 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5114 u84 84) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1768,(R Z5593 u100 100),Z1768,Z1768⟩,⟨(R u121 Z2961 121),Z6897,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z194,Z4447,(R Z7780 u52 52),Z194⟩,⟨(R u117 Z1067 117),Z5230,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),(R (R Z5733 u38 38) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3328,(R Z7097 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R Z5343 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u48 48),(R (R Z6494 u24 24) u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3566,(R Z7253 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z638,(R (R Z5000 u14 14) u100 100),Z638,Z638⟩,⟨Z1569,(R (R Z5457 u38 38) u48 48),Z1569,Z1569⟩,⟨Z2646,Z6786,Z2646,Z2646⟩,⟨Z3827,Z7480,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4231,(R Z7707 u24 24),(R u65 Z25 65)⟩,⟨Z866,(R (R Z5136 u84 84) u100 100),Z866,Z866⟩,⟨Z1822,(R Z5626 u45 45),Z1822,Z1822⟩,⟨(R u57 Z3034 57),(R Z6961 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z289,(R Z4494 u100 100),Z7826,Z289⟩,⟨Z1110,(R Z5252 u100 100),Z1110,Z1110⟩,⟨Z2058,(R Z5805 u107 107),Z2058,Z2058⟩,⟨Z3380,Z7138,Z3380,Z3380⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4930 u14 14) u48 48),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1388,(R (R Z5368 u38 38) u90 90),Z1388,Z1388⟩,⟨Z2498,(R Z6694 u52 52),Z2498,Z2498⟩,⟨Z3617,Z7284,Z3617,Z3617⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5040 u14 14) u48 48),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5493 u48 48) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6833 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3866,(R Z7522 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4291 u90 90),(R Z7734 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5173 u48 48) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R (R (R Z5656 u38 38) u48 48) u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3115,(R Z6997 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4595 u48 48) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5292 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5852 u48 48) u127 127),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3441,Z7163,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z576 76),(R Z4952 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5403 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6734,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3666,Z7404,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z733 71),(R Z5068 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R (R Z5524 u45 45) u100 100),Z1656,Z1656⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6851,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨(R (R Z4051 u14 14) u84 84),Z7563,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4374 u100 100),(R Z7756 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5203 u90 90),Z958,Z958⟩,⟨Z1969,(R (R Z5691 u48 48) u100 100),Z1969,Z1969⟩,⟨(R (R Z3233 u61 61) u64 64),Z7045,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4655 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R Z5320 u48 48) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2245 42),Z6138,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3505,(R Z7205 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z592 76),(R Z4977 u14 14),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1541 126),(R Z5434 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2608,(R Z6754 u28 28),Z2608,Z2608⟩,⟨Z3756,(R Z7446 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z785 76),(R Z5089 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1701 65),(R Z5564 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6879 u52 52),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨(R (R Z4092 u14 14) u45 45),Z7601,(R (R Z4092 u14 14) u45 45),(R (R Z4092 u14 14) u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4187 u84 84) u127 127),(R (R Z7689 u24 24) u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z5119 u45 45) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1787,(R (R Z5600 u38 38) u45 45),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6906 u24 24),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4467 u127 127),Z7798,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5236 u38 38),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u71 Z2013 71),(R (R Z5742 u38 38) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3341,(R Z7105 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4914 u14 14) u48 48) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R Z5350 u90 90),Z1372,Z1372⟩,⟨(R Z2449 u107 107),(R Z6550 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3575,Z7260,Z3575,Z3575⟩⟩,⟨⟨Z647,(R (R Z5006 u14 14) u38 38),Z647,Z647⟩,⟨Z1580,(R (R Z5463 u38 38) u127 127),Z1580,Z1580⟩,⟨Z2651,(R Z6804 u52 52),Z2651,Z2651⟩,⟨Z3832,Z7485,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4248,(R Z7713 u24 24),(R u65 Z29 65)⟩,⟨Z877,(R (R Z5142 u38 38) u84 84),Z877,Z877⟩,⟨Z1829,(R Z5632 u48 48),Z1829,Z1829⟩,⟨(R (R Z3069 u107 107) u127 127),Z6968,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4509 u100 100) u127 127),(R Z7838 u52 52),Z293⟩,⟨Z1116,(R (R Z5261 u38 38) u48 48),Z1116,Z1116⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5821 u45 45) u48 48),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3386,Z7148,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4937 u14 14) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,(R (R Z5385 u90 90) u107 107),Z1392,Z1392⟩,⟨(R Z2502 u110 110),Z6714,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3635,(R Z7290 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5046 u14 14) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1639,(R Z5502 u127 127),Z1639,Z1639⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6837 u24 24) u52 52),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3881,(R (R Z7529 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4312 u90 90) u127 127),(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨Z918,(R Z5181 u84 84),Z918,Z918⟩,⟨(R u117 Z1911 117),(R (R (R Z5662 u38 38) u100 100) u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3120,Z7006,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z326 71),(R Z4603 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5298,Z1222,Z1222⟩,⟨Z2194,Z5954,Z2194,Z2194⟩,⟨Z3449,Z7167,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4958 u14 14) u45 45),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1478,(R (R Z5411 u90 90) u127 127),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,(R Z7413 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5074 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R Z5531 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),Z6856,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4063 u14 14),(R Z7583 u24 24),(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u107 107),(R (R Z7761 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u87 87),Z5209,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1975 u110 110),(R (R Z5697 u100 100) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7066 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4687,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R (R Z5326 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2287 76),Z6206,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3515,Z7220,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4982 u14 14) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,⟨Z3776,Z7454,Z3776,Z3776⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5095 u48 48) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u42 Z1714 42),(R Z5570 u48 48),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u57 Z2941 57),Z6885,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4114 u14 14),Z7609,(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4203,(R (R Z7694 u24 24) u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z5125 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5606 u38 38),Z1791,Z1791⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4477 u100 100) u107 107),Z7808,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z5241,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R Z5791 u45 45) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,(R Z7122 u24 24),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1376,(R (R (R Z5355 u45 45) u90 90) u100 100),Z1376,Z1376⟩,⟨(R (R Z2453 u107 107) u127 127),Z6610,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3594,Z7268,Z3594,Z3594⟩⟩,⟨⟨Z679,(R (R (R Z5021 u14 14) u45 45) u107 107),Z679,Z679⟩,⟨(R Z1600 u87 87),(R (R Z5480 u107 107) u127 127),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2657,Z6813,Z2657,Z2657⟩,⟨Z3854,(R Z7499 u52 52),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4260 u90 90),(R Z7717 u24 24),(R u65 Z33 65)⟩,⟨Z881,(R (R Z5159 u84 84) u107 107),Z881,Z881⟩,⟨(R Z1839 u52 52),Z5638,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6984 u24 24),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z298,(R (R Z4523 u38 38) u45 45),Z7847,Z298⟩,⟨Z1123,(R (R Z5267 u38 38) u127 127),Z1123,Z1123⟩,⟨Z2083,(R (R Z5827 u45 45) u127 127),Z2083,Z2083⟩,⟨Z3413,Z7152,Z3413,Z3413⟩⟩,⟨⟨Z519,(R (R (R Z4941 u14 14) u38 38) u90 90),Z519,Z519⟩,⟨(R u76 Z1430 76),(R (R Z5391 u45 45) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2507,(R Z6721 u28 28),Z2507,Z2507⟩,⟨Z3647,(R Z7355 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z713 7),(R Z5058 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R Z5512 u107 107),Z1646,Z1646⟩,⟨(R u117 Z2761 117),(R Z6842 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3886,Z7547,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4335 u107 107),(R (R Z7746 u28 28) u52 52),(R u65 Z66 65)⟩,⟨Z924,(R Z5194 u90 90),Z924,Z924⟩,⟨Z1953,(R (R Z5675 u100 100) u107 107),Z1953,Z1953⟩,⟨(R u126 Z3201 126),Z7018,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4627 u45 45),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5306 u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2204,(R Z5990 u28 28),Z2204,Z2204⟩,⟨Z3472,Z7183,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z584 76),(R Z4964 u14 14),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1495 u125 125),(R Z5422 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6743,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3708,(R (R Z7434 u24 24) u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),(R Z5537 u38 38),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 Z2832 56),Z6865,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨(R Z4071 u14 14),(R Z7589 u28 28),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨Z157,Z4415,(R Z7765 u28 28),Z157⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5216,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R (R (R Z5718 u38 38) u48 48) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R Z7080 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z369 71),(R Z4706 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5332 u45 45) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6330,Z2336,Z2336⟩,⟨Z3524,(R Z7243 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R Z620 u14 14),(R Z4986 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1557,(R (R Z5445 u100 100) u107 107),Z1557,Z1557⟩,⟨(R Z2635 u52 52),Z6764,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,(R Z7466 u52 52),Z3784,Z3784⟩⟩,⟨⟨Z798,(R Z5102 u84 84),Z798,Z798⟩,⟨Z1757,(R Z5576 u127 127),Z1757,Z1757⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4120 u14 14) u127 127),Z7623,(R (R Z4120 u14 14) u127 127),(R (R Z4120 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4209 u38 38),(R Z7698 u24 24),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5130 u45 45) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5620 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3030 57),Z6941,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4482 u45 45) u100 100),(R Z7813 u52 52),(R Z270 u38 38)⟩,⟨Z1106,(R (R Z5247 u38 38) u100 100),Z1106,Z1106⟩,⟨Z2030,(R (R Z5797 u48 48) u107 107),Z2030,Z2030⟩,⟨Z3373,(R Z7128 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u42 Z450 42),(R Z4924 u14 14),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1381,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1381,Z1381⟩,⟨Z2488,Z6638,Z2488,Z2488⟩,⟨Z3613,Z7275,Z3613,Z3613⟩⟩,⟨⟨Z684,(R (R Z5034 u14 14) u45 45),Z684,Z684⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5486 u45 45),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2661,(R (R Z6829 u24 24) u28 28),Z2661,Z2661⟩,⟨Z3861,(R Z7515 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4271 u38 38) u90 90),(R Z7727 u24 24),(R u1 Z37 1)⟩,⟨Z909,(R (R Z5167 u45 45) u84 84),Z909,Z909⟩,⟨Z1871,(R Z5646 u127 127),Z1871,Z1871⟩,⟨Z3104,(R (R Z6990 u24 24) u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z314 7),(R Z4535 u38 38),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5285 u45 45) u48 48),Z1127,Z1127⟩,⟨(R u121 Z2126 121),(R Z5841 u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7156 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4946 u14 14) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,(R (R Z5397 u48 48) u90 90),Z1461,Z1461⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,Z7367,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5062 u38 38) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,Z5516,Z1652,Z1652⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z6846 u28 28) u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨(R Z3931 u38 38),Z7557,(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4351,(R Z7751 u28 28),(R u65 Z70 65)⟩,⟨Z938,(R (R Z5199 u90 90) u107 107),Z938,Z938⟩,⟨Z1960,(R (R Z5682 u45 45) u100 100),Z1960,Z1960⟩,⟨(R u126 Z3208 126),Z7030,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4645 u45 45) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R Z5315 u90 90) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6014,Z2212,Z2212⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4968 u14 14) u38 38),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1499 u125 125),Z5426,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2598,Z6747,Z2598,Z2598⟩,⟨Z3718,(R Z7439 u24 24),Z3718,Z3718⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z5083 u84 84) u90 90),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1694 65),(R Z5554 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2863 117),Z6874,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R (R Z4080 u14 14) u38 38),(R Z7593 u28 28),(R (R Z4080 u14 14) u38 38),(R (R Z4080 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨Z164,(R Z4434 u107 107),Z7773,Z164⟩,⟨(R Z1049 u53 53),(R Z5224 u38 38),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1992 7),(R (R Z5726 u38 38) u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,Z7090,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,(R Z5338 u90 90),Z1355,Z1355⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6394 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3531,(R Z7247 u24 24),Z3531,Z3531⟩⟩,⟨⟨Z629,(R (R (R Z4993 u14 14) u100 100) u107 107),Z629,Z629⟩,⟨Z1562,(R Z5452 u100 100),Z1562,Z1562⟩,⟨Z2642,Z6780,Z2642,Z2642⟩,⟨Z3822,Z7471,Z3822,Z3822⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5108 u48 48) u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1763 u106 106),(R (R Z5587 u38 38) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2953 121),Z6893,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4142 u84 84) u100 100),(R (R Z7633 u24 24) u28 28),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u84 84),(R (R Z7650 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z5115 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,(R Z5596 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2962 121),Z6898,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4450,Z7787,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u87 87),Z5233,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u71 Z2007 71),(R (R Z5736 u38 38) u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3333,Z7100,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R Z5344 u45 45) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2429,(R (R Z6526 u24 24) u52 52),Z2429,Z2429⟩,⟨Z3568,(R Z7254 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z641,(R (R (R Z5001 u14 14) u100 100) u127 127),Z641,Z641⟩,⟨Z1571,(R Z5458 u38 38),Z1571,Z1571⟩,⟨Z2647,Z6788,Z2647,Z2647⟩,⟨Z3828,(R Z7481 u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4235,(R Z7708 u24 24),(R u65 Z26 65)⟩,⟨Z868,(R (R (R Z5137 u84 84) u100 100) u127 127),Z868,Z868⟩,⟨Z1823,(R Z5627 u45 45),Z1823,Z1823⟩,⟨(R u121 Z3046 121),Z6964,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z290,(R Z4495 u100 100),(R Z7828 u52 52),Z290⟩,⟨Z1113,(R Z5256 u100 100),Z1113,Z1113⟩,⟨Z2071,(R (R Z5810 u107 107) u127 127),Z2071,Z2071⟩,⟨Z3382,(R Z7143 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4931 u14 14),Z493,Z493⟩,⟨Z1389,(R (R Z5371 u38 38) u90 90),Z1389,Z1389⟩,⟨Z2499,(R Z6702 u52 52),Z2499,Z2499⟩,⟨Z3619,(R Z7285 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5041 u14 14) u48 48) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1633,Z5494,Z1633,Z1633⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6834 u24 24),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3868,(R Z7523 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4295 u90 90),(R Z7737 u28 28),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R (R Z5176 u48 48) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R (R Z5657 u38 38) u100 100),Z1902,Z1902⟩,⟨Z3117,(R Z6998 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z320 71),(R Z4598 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5293 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2151 42),Z5855,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3443,Z7164,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z577 76),(R Z4953 u14 14),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1473 u61 61),(R Z5406 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2547 121),Z6735,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,Z7406,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z736 71),(R Z5071 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,(R (R Z5525 u48 48) u100 100),Z1657,Z1657⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6852,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨(R (R Z4052 u14 14) u84 84),(R Z7568 u28 28),(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4375 u100 100),(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5206 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1971 u110 110),(R (R (R Z5692 u48 48) u100 100) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7046,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4666 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5321 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,Z6142,Z2250,Z2250⟩,⟨Z3509,(R Z7213 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4978 u14 14) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1542 126),(R Z5435 u45 45),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2610,Z6756,Z2610,Z2610⟩,⟨Z3757,(R Z7448 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z787,(R (R Z5090 u84 84) u100 100),Z787,Z787⟩,⟨(R u65 Z1703 65),(R (R Z5565 u45 45) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),Z6880,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨(R (R Z4094 u14 14) u48 48),Z7602,(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4191 u90 90),(R (R Z7690 u24 24) u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5120 u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5601 u38 38) u48 48),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6912,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4469 u38 38) u100 100),Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5238 u107 107),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5745 u38 38),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R Z7119 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4915 u14 14) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5351 u90 90) u127 127),Z1373,Z1373⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6562 u28 28) u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3589,Z7261,Z3589,Z3589⟩⟩,⟨⟨Z649,(R (R Z5007 u14 14) u38 38),Z649,Z649⟩,⟨Z1582,(R (R Z5474 u48 48) u107 107),Z1582,Z1582⟩,⟨Z2652,(R Z6807 u24 24),Z2652,Z2652⟩,⟨Z3833,(R Z7486 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4251 u127 127),(R Z7714 u24 24),(R u65 Z30 65)⟩,⟨Z878,(R (R Z5146 u38 38) u84 84),Z878,Z878⟩,⟨Z1831,(R Z5633 u48 48),Z1831,Z1831⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z294,(R (R Z4510 u100 100) u127 127),Z7843,Z294⟩,⟨Z1118,(R Z5262 u38 38),Z1118,Z1118⟩,⟨(R Z2080 u120 120),(R (R (R Z5822 u45 45) u48 48) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3388,Z7149,Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4938 u14 14) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,(R (R Z5388 u90 90) u107 107),Z1393,Z1393⟩,⟨(R Z2503 u110 110),Z6715,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3642,Z7302,Z3642,Z3642⟩⟩,⟨⟨Z705,(R Z5049 u14 14),Z705,Z705⟩,⟨Z1640,(R Z5508 u127 127),Z1640,Z1640⟩,⟨(R u117 Z2746 117),(R Z6839 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3882,Z7532,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4319,(R Z7743 u28 28),(R u65 Z63 65)⟩,⟨Z919,(R (R Z5182 u84 84) u127 127),Z919,Z919⟩,⟨(R u117 Z1914 117),(R (R (R Z5672 u45 45) u100 100) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3121,Z7011,Z3121,Z3121⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5301,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2196,Z5958,Z2196,Z2196⟩,⟨Z3469,(R Z7168 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4959 u14 14) u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1481,(R (R Z5417 u90 90) u127 127),Z1481,Z1481⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,⟨Z3692,Z7415,Z3692,Z3692⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5075 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R Z5534 u38 38) u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z6859,Z2825,Z2825⟩,⟨(R Z4064 u14 14),(R Z7584 u24 24),(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4391 u45 45),(R Z7762 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5210 u100 100),Z973,Z973⟩,⟨(R Z1976 u110 110),(R Z5700 u100 100),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3306 126),Z7075,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4691 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1282 u90 90),(R Z5327 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z6226 u52 52),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3517,(R Z7239 u24 24),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4983 u14 14) u45 45),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1554,Z5441,Z1554,Z1554⟩,⟨Z2625,Z6760,Z2625,Z2625⟩,⟨Z3778,Z7456,Z3778,Z3778⟩⟩,⟨⟨(R u76 Z795 76),(R Z5096 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u42 Z1726 42),(R (R Z5571 u48 48) u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 Z2945 57),Z6886,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4115 u14 14),Z7613,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4205 u100 100),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5126 u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5607 u38 38) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z3021 57),(R Z6935 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z247,(R (R Z4478 u100 100) u107 107),(R Z7810 u52 52),Z247⟩,⟨Z1103,Z5242,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R (R Z5794 u45 45) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,(R Z7123 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4921 u14 14) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1377,(R (R Z5357 u90 90) u100 100),Z1377,Z1377⟩,⟨Z2485,Z6614,Z2485,Z2485⟩,⟨Z3596,(R Z7270 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z680,(R (R Z5024 u14 14) u107 107),Z680,Z680⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5481 u45 45) u48 48),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2658,(R Z6816 u52 52),Z2658,Z2658⟩,⟨Z3858,(R (R Z7512 u24 24) u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4263 u90 90),(R Z7718 u24 24),(R u65 Z34 65)⟩,⟨Z882,(R (R Z5160 u84 84) u107 107),Z882,Z882⟩,⟨(R Z1842 u52 52),Z5641,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6985 u24 24),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4527 u38 38) u48 48),(R Z7849 u52 52),(R u7 Z304 7)⟩,⟨Z1124,(R Z5279 u107 107),Z1124,Z1124⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5830 u45 45),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3415,Z7153,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4943 u14 14) u90 90) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1439 76),(R (R Z5392 u45 45) u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R Z7357 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z714 7),(R Z5059 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5513 u45 45),Z1649,Z1649⟩,⟨(R u117 Z2764 117),(R Z6843 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨(R Z3899 u14 14),Z7548,(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4342 u48 48),(R Z7748 u28 28),(R u65 Z67 65)⟩,⟨Z926,(R Z5195 u90 90),Z926,Z926⟩,⟨Z1954,(R (R Z5678 u100 100) u107 107),Z1954,Z1954⟩,⟨(R u126 Z3203 126),Z7027,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z334,(R Z4631 u45 45),Z334,Z334⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5312 u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2207,Z5998,Z2207,Z2207⟩,⟨Z3475,Z7185,Z3475,Z3475⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4965 u14 14) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1496 u125 125),(R Z5423 u45 45),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6744,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3712,(R Z7435 u24 24),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),(R Z5540 u38 38),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2833 56),Z6866,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R (R Z4074 u14 14) u100 100),(R Z7590 u28 28),(R (R Z4074 u14 14) u100 100),(R (R Z4074 u14 14) u100 100)⟩⟩⟩,⟨⟨⟨Z160,(R Z4419 u127 127),(R (R Z7766 u28 28) u52 52),Z160⟩,⟨Z1023,(R Z5221 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5720 u38 38) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,Z7081,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z370 71),(R Z4707 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5333 u48 48) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2339,(R Z6342 u52 52),Z2339,Z2339⟩,⟨Z3527,(R Z7244 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z4989 u14 14),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1558,(R (R Z5446 u45 45) u100 100),Z1558,Z1558⟩,⟨(R Z2637 u52 52),(R Z6768 u24 24),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,Z7467,Z3786,Z3786⟩⟩,⟨⟨Z799,(R (R Z5103 u84 84) u100 100),Z799,Z799⟩,⟨(R (R Z1759 u100 100) u106 106),Z5579,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u121 Z2949 121),(R Z6890 u24 24),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4130 u84 84),(R Z7625 u52 52),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4211 u38 38),(R Z7701 u24 24),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5131 u48 48) u84 84) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R Z5623 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3031 57),(R Z6948 u24 24),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z286,(R (R Z4486 u48 48) u100 100),Z7823,Z286⟩,⟨Z1107,(R (R Z5249 u100 100) u107 107),Z1107,Z1107⟩,⟨(R u56 Z2036 56),(R (R Z5800 u48 48) u107 107),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3375,(R Z7130 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4925 u14 14) u100 100),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨Z1384,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1384,Z1384⟩,⟨Z2489,(R Z6646 u52 52),Z2489,Z2489⟩,⟨Z3614,(R Z7276 u52 52),Z3614,Z3614⟩⟩,⟨⟨Z686,(R (R (R Z5035 u14 14) u45 45) u127 127),Z686,Z686⟩,⟨Z1606,(R (R Z5487 u45 45) u127 127),Z1606,Z1606⟩,⟨Z2663,(R Z6830 u24 24),Z2663,Z2663⟩,⟨Z3862,(R Z7517 u24 24),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4278 u90 90) u107 107),(R (R Z7728 u24 24) u52 52),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5170 u45 45) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1895 u38 38) u45 45) u53 53),(R Z5652 u127 127),(R (R (R Z1895 u38 38) u45 45) u53 53),(R (R (R Z1895 u38 38) u45 45) u53 53)⟩,⟨Z3106,(R Z6992 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z316 7),(R Z4547 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R Z5286 u45 45),Z1128,Z1128⟩,⟨(R u121 Z2128 121),(R (R Z5842 u48 48) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4947 u14 14) u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5398 u48 48) u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6728,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3661,Z7378,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5064 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1653,Z5519,Z1653,Z1653⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6847 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨(R Z3939 u107 107),(R Z7559 u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,(R (R Z7752 u28 28) u52 52),(R u65 Z71 65)⟩,⟨Z940,(R (R Z5200 u45 45) u90 90),Z940,Z940⟩,⟨Z1962,(R (R Z5685 u45 45) u100 100),Z1962,Z1962⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7032 u52 52),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4650 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R (R Z5316 u38 38) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2213,(R Z6022 u52 52),Z2213,Z2213⟩,⟨Z3500,Z7197,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4971 u14 14) u45 45),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1530 126),Z5429,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2599,Z6748,Z2599,Z2599⟩,⟨Z3722,(R Z7440 u24 24),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5086 u84 84) u90 90),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨(R u65 Z1695 65),(R (R Z5558 u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6875,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R (R Z4086 u14 14) u107 107),(R Z7594 u28 28),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4435 u107 107),Z7777,(R Z165 u12 12)⟩,⟨Z1054,(R Z5227 u45 45),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R Z5730 u38 38) u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,Z7092,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4906 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5339 u90 90) u127 127),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6410 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3534,(R Z7249 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z631,(R (R (R Z4994 u14 14) u45 45) u100 100),Z631,Z631⟩,⟨Z1563,(R (R Z5453 u100 100) u127 127),Z1563,Z1563⟩,⟨Z2643,(R Z6782 u24 24),Z2643,Z2643⟩,⟨Z3823,(R Z7472 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z803 76),(R Z5109 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5589 u100 100) u107 107),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4144 u84 84) u100 100),(R Z7636 u24 24),(R (R Z4144 u84 84) u100 100),(R (R Z4144 u84 84) u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4183 u84 84),Z7668,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z5116 u38 38) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R Z5597 u100 100) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2963 121),(R Z6899 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4451,Z7791,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z5234 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R (R (R Z5737 u38 38) u48 48) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3335,Z7102,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,(R Z5346 u90 90),Z1369,Z1369⟩,⟨Z2431,(R Z6538 u28 28),Z2431,Z2431⟩,⟨Z3570,(R (R Z7255 u28 28) u52 52),Z3570,Z3570⟩⟩,⟨⟨Z644,(R (R (R Z5004 u14 14) u38 38) u45 45),Z644,Z644⟩,⟨Z1578,(R Z5459 u38 38),Z1578,Z1578⟩,⟨Z2648,(R Z6795 u24 24),Z2648,Z2648⟩,⟨Z3829,Z7482,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4246,(R Z7709 u24 24),(R u65 Z27 65)⟩,⟨Z875,(R (R (R Z5140 u38 38) u45 45) u84 84),Z875,Z875⟩,⟨Z1825,(R Z5630 u45 45),Z1825,Z1825⟩,⟨(R u121 Z3048 121),Z6965,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z291,(R Z4506 u100 100),Z7831,Z291⟩,⟨Z1114,(R (R Z5257 u100 100) u127 127),Z1114,Z1114⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R Z5817 u45 45) u48 48),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨Z506,(R Z4935 u14 14),Z506,Z506⟩,⟨Z1390,(R (R (R Z5372 u38 38) u90 90) u127 127),Z1390,Z1390⟩,⟨Z2500,(R Z6710 u52 52),Z2500,Z2500⟩,⟨Z3620,Z7286,Z3620,Z3620⟩⟩,⟨⟨(R Z702 u110 110),(R Z5042 u14 14),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1634,(R Z5498 u127 127),Z1634,Z1634⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6835 u24 24),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3875,(R Z7524 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4307 u90 90),(R Z7738 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5177 u48 48) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1903 117),(R (R Z5658 u38 38) u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3118,(R (R Z6999 u28 28) u52 52),Z3118,Z3118⟩⟩,⟨⟨(R u71 Z322 71),(R Z4599 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5296 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5862 u127 127),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3445,(R Z7165 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4954 u14 14) u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1475,(R (R Z5407 u90 90) u127 127),Z1475,Z1475⟩,⟨(R u121 Z2548 121),(R Z6737 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7409 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5072 u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,(R Z5526 u100 100),Z1658,Z1658⟩,⟨(R u126 Z2815 126),Z6853,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4055 u14 14),(R (R Z7578 u24 24) u28 28),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4379 u38 38),(R Z7759 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5207 u90 90) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1972 u110 110),(R Z5693 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7048,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4670 u48 48) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5322 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2256 42),(R Z6162 u52 52),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3510,(R Z7216 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4979 u14 14) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1546 126),(R Z5436 u48 48),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,Z6757,Z2611,Z2611⟩,⟨Z3763,(R Z7450 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z788,(R (R Z5091 u38 38) u84 84),Z788,Z788⟩,⟨(R u65 Z1704 65),(R Z5566 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z6881 u52 52),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4099 u14 14),(R Z7603 u52 52),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4195,(R (R Z7692 u24 24) u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R Z5121 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5602 u38 38),Z1789,Z1789⟩,⟨Z3018,(R Z6915 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4470 u38 38) u100 100),(R Z7801 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5239 u45 45),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5746 u38 38) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R Z7120 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4916 u14 14) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R (R (R Z5352 u38 38) u90 90) u100 100),Z1374,Z1374⟩,⟨(R Z2451 u127 127),Z6574,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3591,Z7262,Z3591,Z3591⟩⟩,⟨⟨Z650,(R (R Z5010 u14 14) u38 38),Z650,Z650⟩,⟨Z1585,(R Z5476 u107 107),Z1585,Z1585⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩,⟨Z3835,(R Z7490 u24 24),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4255 u90 90),(R Z7715 u24 24),(R u65 Z31 65)⟩,⟨Z879,(R (R (R Z5147 u38 38) u84 84) u127 127),Z879,Z879⟩,⟨Z1833,(R Z5636 u48 48),Z1833,Z1833⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6982 u24 24) u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4511 u100 100) u127 127),(R Z7844 u52 52),Z295⟩,⟨Z1119,(R Z5263 u38 38),Z1119,Z1119⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5823 u45 45),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3390,(R Z7150 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4939 u14 14) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1426 76),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2504 u110 110),Z6719,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3644,(R Z7322 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5050 u14 14) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5509 u100 100),Z1641,Z1641⟩,⟨(R u117 Z2755 117),(R Z6840 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3883,(R Z7537 u52 52),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4322 u100 100),(R Z7744 u28 28),(R u65 Z64 65)⟩,⟨Z921,(R Z5185 u84 84),Z921,Z921⟩,⟨Z1919,(R (R (R Z5673 u48 48) u100 100) u107 107),Z1919,Z1919⟩,⟨Z3123,Z7015,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4618 u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5302 u127 127),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2198,Z5962,Z2198,Z2198⟩,⟨Z3470,(R Z7170 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z582 76),(R Z4960 u14 14),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1487,(R Z5419 u100 100),Z1487,Z1487⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6741,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,Z7416,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1669 1),(R (R Z5535 u38 38) u48 48),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u56 Z2830 56),(R Z6861 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4067 u14 14),(R (R Z7586 u24 24) u52 52),(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4399,(R Z7763 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5211 u38 38),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1977,(R (R Z5701 u100 100) u127 127),Z1977,Z1977⟩,⟨(R (R Z3315 u120 120) u127 127),Z7077,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4702,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1296,(R (R Z5328 u90 90) u100 100),Z1296,Z1296⟩,⟨Z2332,Z6318,Z2332,Z2332⟩,⟨Z3519,(R Z7240 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4984 u14 14) u48 48),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1555,(R Z5442 u127 127),Z1555,Z1555⟩,⟨Z2632,Z6761,Z2632,Z2632⟩,⟨Z3780,Z7461,Z3780,Z3780⟩⟩,⟨⟨(R u76 Z796 76),(R Z5097 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1735 u38 38),Z5572,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2946 57),Z6887,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4117 u14 14) u127 127),Z7614,(R (R Z4117 u14 14) u127 127),(R (R Z4117 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4206 u100 100),(R (R Z7696 u24 24) u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5127 u38 38) u84 84) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u100 100),(R (R Z5618 u48 48) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3022 57),(R Z6936 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4479 u100 100) u107 107),Z7811,(R Z268 u14 14)⟩,⟨Z1104,Z5245,Z1104,Z1104⟩,⟨(R u71 Z2023 71),(R (R (R Z5795 u45 45) u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3359,(R Z7124 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z4922 u14 14),Z436,Z436⟩,⟨Z1378,(R (R Z5358 u90 90) u100 100),Z1378,Z1378⟩,⟨Z2486,(R Z6622 u52 52),Z2486,Z2486⟩,⟨Z3609,Z7273,Z3609,Z3609⟩⟩,⟨⟨Z681,(R (R (R Z5029 u14 14) u45 45) u48 48),Z681,Z681⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5482 u45 45),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2659,(R Z6818 u24 24),Z2659,Z2659⟩,⟨Z3859,(R Z7513 u24 24),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z35,(R Z4264 u90 90),(R Z7723 u24 24),Z35⟩,⟨Z887,(R (R (R Z5165 u45 45) u48 48) u84 84),Z887,Z887⟩,⟨(R Z1843 u52 52),(R Z5642 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3102,(R Z6988 u24 24),Z3102,Z3102⟩⟩,⟨⟨(R u7 Z305 7),(R Z4530 u38 38),(R Z7851 u52 52),(R u7 Z305 7)⟩,⟨Z1125,(R Z5280 u107 107),Z1125,Z1125⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5831 u45 45) u127 127),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4944 u14 14) u45 45) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5395 u45 45) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2516 57),Z6724,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3651,(R Z7359 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R Z5060 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,(R Z5514 u48 48),Z1650,Z1650⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6844 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3915,(R Z7550 u52 52),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4345,(R Z7749 u28 28),(R u65 Z68 65)⟩,⟨Z928,(R (R Z5196 u90 90) u100 100),Z928,Z928⟩,⟨Z1956,(R (R (R Z5679 u100 100) u107 107) u127 127),Z1956,Z1956⟩,⟨(R u126 Z3204 126),Z7028,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4643 u45 45),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5313 u90 90),Z1235,Z1235⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,⟨Z3489,(R Z7186 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z586 76),(R Z4966 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1497 u125 125),(R Z5424 u48 48),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6745,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3713,(R Z7436 u24 24),Z3713,Z3713⟩⟩,⟨⟨Z754,(R (R (R Z5081 u48 48) u84 84) u90 90),Z754,Z754⟩,⟨(R u65 Z1689 65),(R (R Z5541 u38 38) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2834 56),(R Z6867 u52 52),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R (R Z4078 u14 14) u38 38),(R Z7591 u28 28),(R (R Z4078 u14 14) u38 38),(R (R Z4078 u14 14) u38 38)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4422 u100 100),Z7769,(R Z162 u12 12)⟩,⟨Z1044,Z5222,Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R (R (R Z5724 u38 38) u107 107) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3321,(R Z7084 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z386,(R Z4731 u127 127),Z386,Z386⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5334 u90 90),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6370,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3528,(R Z7245 u24 24),Z3528,Z3528⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4990 u14 14) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1559,(R Z5448 u100 100),Z1559,Z1559⟩,⟨(R Z2638 u52 52),Z6772,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3787,Z7469,Z3787,Z3787⟩⟩,⟨⟨Z800,(R (R Z5104 u38 38) u84 84),Z800,Z800⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5580 u127 127),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4139 u84 84),Z7627,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4219 u107 107),(R (R Z7703 u24 24) u52 52),(R u65 Z23 65)⟩,⟨Z859,(R (R Z5132 u84 84) u100 100),Z859,Z859⟩,⟨Z1819,(R (R Z5624 u107 107) u127 127),Z1819,Z1819⟩,⟨(R u57 Z3032 57),Z6954,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R Z4490 u100 100),Z7824,Z287⟩,⟨Z1108,(R (R Z5250 u45 45) u100 100),Z1108,Z1108⟩,⟨(R u56 Z2049 56),(R (R (R Z5801 u48 48) u107 107) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3376,(R Z7132 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4926 u14 14) u38 38),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1385,Z1385⟩,⟨Z2490,(R Z6666 u52 52),Z2490,Z2490⟩,⟨Z3615,Z7277,Z3615,Z3615⟩⟩,⟨⟨Z689,(R (R Z5036 u14 14) u48 48),Z689,Z689⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5488 u48 48),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6831 u24 24),Z2665,Z2665⟩,⟨Z3863,(R Z7518 u24 24),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4283 u45 45) u90 90),(R Z7729 u24 24),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5171 u45 45) u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R (R Z5654 u38 38) u100 100) u107 107),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3107,(R Z6994 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4590 u45 45) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5290 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5845 u48 48),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3428,Z7160,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4950 u14 14) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5401 u48 48) u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,Z7379,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5065 u45 45) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R (R Z5521 u38 38) u100 100),Z1654,Z1654⟩,⟨(R (R u117 Z2771 117) u125 125),Z6848,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3955,Z7561,Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z88,Z4364,(R Z7753 u28 28),Z88⟩,⟨Z941,(R (R Z5201 u48 48) u90 90),Z941,Z941⟩,⟨Z1963,(R (R (R Z5686 u45 45) u100 100) u127 127),Z1963,Z1963⟩,⟨Z3231,(R Z7034 u52 52),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z341 7),(R Z4651 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R (R Z5318 u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3501,(R Z7200 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4972 u14 14) u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1535 126),(R Z5431 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,Z6749,Z2602,Z2602⟩,⟨Z3729,(R (R Z7442 u24 24) u52 52),Z3729,Z3729⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1698 65),(R (R Z5559 u45 45) u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6876 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4087 u14 14) u107 107),(R (R Z7595 u28 28) u52 52),(R (R Z4087 u14 14) u107 107),(R (R Z4087 u14 14) u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4439 u45 45),Z7778,(R Z166 u12 12)⟩,⟨(R u117 Z1056 117),(R Z5228 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),(R (R (R Z5731 u38 38) u45 45) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3325,(R Z7093 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4907 u14 14) u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1361,(R (R Z5340 u90 90) u100 100),Z1361,Z1361⟩,⟨Z2401,Z6422,Z2401,Z2401⟩,⟨Z3563,(R Z7250 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z632,(R (R Z4996 u14 14) u100 100),Z632,Z632⟩,⟨Z1564,(R (R Z5455 u38 38) u107 107),Z1564,Z1564⟩,⟨Z2644,(R Z6783 u28 28),Z2644,Z2644⟩,⟨Z3824,Z7473,Z3824,Z3824⟩⟩,⟨⟨Z804,(R Z5110 u84 84),Z804,Z804⟩,⟨Z1765,(R (R Z5590 u45 45) u100 100),Z1765,Z1765⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7639 u24 24),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36582 ok36582)
