import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s28824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918820090991050763) (lf 57349) (lf 57349)) (node (lf 1008894837821505680) (lf 1116978477548617756) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14564237449) (lf 1035947769519194202) (lf 14564237449) (lf 14564237449)) (lf 2023635)) (node (node (lf 79174032212100) (lf 136348770959412) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 1035947767908483112) (lf 11611234467) (lf 11611234467)) (node (lf 14027448525) (lf 7969786148149640167432) (lf 14027448525) (lf 14027448525)) (lf 3547567)) (node (node (lf 14026940553) (lf 1117012562409111559) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 1008911876090232884) (lf 12282388627) (lf 12282388627)) (node (lf 6510305311) (lf 6051252714582900473878) (lf 6510305311) (lf 6510305311)) (lf 3375413)) (node (node (lf 1286173) (lf 981890277923356696) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 105561572687936) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016421) (lf 936849888703545382) (lf 8121016421) (lf 8121016421)) (lf 3506533))) (node (node (node (lf 1335429) (lf 85770967695388) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 94563771711528) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 1117018060370149476) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8523800631)) (node (node (lf 95118293082253) (lf 1035933476472012864) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 136347495776296) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 7010429357724455305228) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 12013756563) (lf 123153758814219) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 123152416636980) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944727638820388896) (lf 936849887629803542) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3506497)) (node (node (lf 86322065875085) (lf 7114244120) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 981896874993303628) (lf 4765294659) (lf 4765294659)) (node (lf 7315742797) (lf 972878686393663536) (lf 7315742797) (lf 7315742797)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 123154631229480) (lf 2483101701) (lf 2483101701)) (node (lf 125355399856260) (lf 864791188308672552) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724082829) (lf 7453115184498247565320) (lf 114912724082829) (lf 114912724082829)) (lf 140754200232120)) (node (node (lf 385055) (lf 1035940071326973963) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 7969687071156861091852) (lf 1777753) (lf 1777753)) (lf 3162395)) (node (node (lf 84023517438318590189256710) (lf 126452293746699) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 8486421108292781178934) (lf 16644513974) (lf 16644513974)) (node (lf 15369789635) (lf 6125057710773940551712) (lf 15369789635) (lf 15369789635)) (lf 3260747)) (node (node (lf 253979) (lf 126452293746712) (lf 253979) (lf 253979)) (node (lf 1459221259950268420) (lf 1117004865827848268) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7449927727) (lf 1071975470918910040) (lf 7449927727) (lf 7449927727)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375686) (lf 112155958018088) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449747535) (lf 6125057697579801018376) (lf 7449747535) (lf 7449747535)) (lf 17248821441)) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 35737416605737) (lf 8412724198492798189612) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584816600607743361050) (lf 828744804740546580) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211559)) (node (node (lf 48929945329673) (lf 125351036780568) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 1008906380545622070) (lf 12684992669) (lf 12684992669)) (node (lf 7449927719) (lf 7969786163542802956324) (lf 7449927719) (lf 7449927719)) (lf 3359067)) (node (node (lf 35736342732817) (lf 1026906483658752028) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027664488512300269574) (lf 1117018059967332438) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 663601) (lf 123154631229464)))) (node (node (node (node (lf 548869) (lf 85771235803164) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 114362498449544) (lf 1026943867457142880) (lf 114362498449544) (lf 114362498449544)) (lf 1728691)) (node (node (lf 352267) (lf 981884780365135883) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1026943867054456872) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432081) (lf 1071957875511640072) (lf 14027432081) (lf 14027432081)) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 119855223881739) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461703188) (lf 1117004865827602484) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8523620431) (lf 6493992586751244533782) (lf 8523620431) (lf 8523620431)) (lf 3522869)) (node (node (lf 15944730714125) (lf 1116998268757737496) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 981890278997311552) (lf 106115691323553) (lf 106115691323553)) (node (lf 991333) (lf 8781505954281794551846) (lf 991333) (lf 991333)) (lf 3457387))) (node (node (node (lf 1335431) (lf 3489988619) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 675614719150833672) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130791)) (node (node (lf 112711552835717) (lf 1116998268757737483) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 1008900880973856812) (lf 97318390243469) (lf 97318390243469)) (node (lf 14161584277) (lf 7674512144379207122956) (lf 14161584277) (lf 14161584277)) (lf 3178773)) (node (node (lf 29138736029715) (lf 125351439925259) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015642742935) (lf 1117018059967332404) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345375905) (lf 7969849206241004863510) (lf 141302345375905) (lf 141302345375905)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 1026940568519524376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 112158642454604) (lf 13356277955) (lf 13356277955)) (node (lf 892973) (lf 8781623053369664536624) (lf 892973) (lf 892973)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 126450682626059) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 1008906378532012072) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724033677) (lf 6051207670890045292552) (lf 114912724033677) (lf 114912724033677)) (lf 1007725)) (node (node (lf 1187979) (lf 1117004865827602443) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 918828889097732140) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 7969714092754625363980) (lf 66526963769369) (lf 66526963769369)) (lf 3375389)) (node (node (lf 86871553228934) (lf 8456585227) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819194011) (lf 1026920777310191670) (lf 12819194011) (lf 12819194011)) (node (lf 1035953273856082082) (lf 936849888300892192) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490125)) (node (node (lf 10805829787) (lf 918820090991149084) (lf 10805829787) (lf 10805829787)) (node (lf 13758931139) (lf 1026940568519524438) (lf 13758931139) (lf 13758931139)) (node (lf 16040902862) (lf 8781623065464292442182) (lf 16040902862) (lf 16040902862)) (lf 2684551179))) (node (node (node (lf 319495) (lf 94566456066059) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 1035940071326973992) (lf 2751782949) (lf 2751782949)) (node (lf 647239) (lf 7969732104954111623176) (lf 647239) (lf 647239)) (lf 3195139)) (node (node (lf 3288473609) (lf 8456421387) (lf 3288473609) (lf 3288473609)) (node (lf 4362477585) (lf 1008900882987483180) (lf 4362477585) (lf 4362477585)) (node (lf 14698496154) (lf 8781343814799604269076) (lf 14698496154) (lf 14698496154)) (lf 3326247)) (node (node (lf 10404098780955983101962) (lf 864785690750451736) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823350956063) (lf 1035927976967716918) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407143526567) (lf 972878685588357156) (lf 131407143526567) (lf 131407143526567)) (lf 3277149)) (node (node (lf 87045020344130017658339344) (lf 8264961085922410414108) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 136347495776342) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 958547) (lf 126450682494987)))) (node (node (node (node (lf 548875) (lf 1008892087766876188) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 9150611967044938924060) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1035951068054077536) (lf 1663051) (lf 1663051)) (lf 958517)) (node (node (lf 1400971) (lf 1116992772206690358) (lf 1400971) (lf 1400971)) (node (lf 59926403915789) (lf 123153758814248) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 5534689831825006821388) (lf 1728595) (lf 1728595)) (lf 3178765)) (node (node (lf 1812127763) (lf 1026943869671735392) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 7114244148) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153246644708950046) (lf 7305658333195195957270) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3244351)) (node (node (lf 51129505521677) (lf 1026932871938015256) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557105825) (lf 8486511185782886891584) (lf 106115557105825) (lf 106115557105825)) (node (lf 61030076604459) (lf 8781541983078813581350) (lf 61030076604459) (lf 61030076604459)) (lf 3457393))) (node (node (node (lf 1597579) (lf 105557411561483) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 5771788328) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 666609718919331852) (lf 44535388921869) (lf 44535388921869)) (lf 2039929)) (node (node (lf 7527046280383705464964) (lf 112159246434380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 8264961094718503436332) (lf 103915460010125) (lf 103915460010125)) (node (lf 118761350267028) (lf 6051207673089068548108) (lf 118761350267028) (lf 118761350267028)) (lf 3162391)) (node (node (lf 10182728842672787832836) (lf 125352782102539) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 136347495776308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589553824) (lf 6272613645666841002010) (lf 140752589553824) (lf 140752589553824)) (lf 3211591)) (node (node (lf 846764701413179532) (lf 1026943867054456856) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624729795) (lf 1008918473831350348) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 1071961177267748926) (lf 15906676941) (lf 15906676941)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 136347495235595) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 1116992771199516712) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 936861435992506508) (lf 7674521149379438624776) (lf 936861435992506508) (lf 936861435992506508)) (lf 2105581)) (node (node (lf 1302667) (lf 123151745466379) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1116987273641639980) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297240) (lf 7305658327697637818380) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3522845)) (node (node (lf 18143619768341) (lf 1026906483658555416) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466222497946) (lf 8265123229802647207990) (lf 104466222497946) (lf 104466222497946)) (node (lf 130307497435301) (lf 828753601907441700) (lf 130307497435301) (lf 130307497435301)) (lf 3244369)) (node (node (lf 12819095707) (lf 1035913683047612444) (lf 12819095707) (lf 12819095707)) (node (lf 13758931077) (lf 119855223881814) (lf 13758931077) (lf 13758931077)) (lf 16040902862) (lf 100064618266648))) (node (node (node (lf 1368199) (lf 119852807651339) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 119852807929896) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 7305658325498614562824) (lf 14027448519) (lf 14027448519)) (lf 3285391)) (node (node (lf 5436219409) (lf 1008926172627337306) (lf 5436219409) (lf 5436219409)) (node (lf 12886352044) (lf 9150620983040286703660) (lf 12886352044) (lf 12886352044)) (node (lf 6241869853) (lf 828750302298767380) (lf 6241869853) (lf 6241869853)) (lf 3375405)) (node (node (lf 10671595675) (lf 5771788312) (lf 10671595675) (lf 10671595675)) (node (lf 12953575583) (lf 1116992771602710582) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 7305676356389798494246) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 106113677910173) (lf 8265006121918684200988) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027382981) (lf 8486511200076538052698) (lf 14027382981) (lf 14027382981)) (lf 974899) (lf 9060728856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685531148316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 85770363551772) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150621013826612281444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121147479)) (node (node (lf 80999653353768227677749252) (lf 918839882200645643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 125352782102568) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107586579) (lf 6124985642184786214924) (lf 6107586579) (lf 6107586579)) (lf 3326221)) (node (node (lf 14161191059) (lf 123152416636939) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091763) (lf 1026940568519524404) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288977) (lf 7305703369191469744150) (lf 6510288977) (lf 6510288977)) (lf 3375425)) (node (node (lf 10478164982626875817996) (lf 119852807929880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595545760) (lf 9150620994035402981440) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 109412288167125515646877738) (lf 8781541985277836836906) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 9060401192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 126450682724392) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947084) (lf 5534653800828964536328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140754200477912)) (node (node (lf 253969) (lf 1008918476045942860) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 8043645201829859950636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973401623) (lf 7453160222693544607756) (lf 5973401623) (lf 5973401623)) (lf 3293463)) (node (node (lf 85771907383428) (lf 1117019160485757030) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 828753601236353050) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 4228128799) (lf 125351439925272) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 9150611993433217990732) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1071965575314260038) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 10000375941) (lf 9329164328) (lf 10000375941) (lf 10000375941)) (node (lf 127005875298467) (lf 1008911876090232872) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695823) (lf 6051252706886319079432) (lf 1695823) (lf 1695823)) (lf 8523735103)) (node (node (lf 1695903) (lf 126450683002891) (lf 1695903) (lf 1695903)) (node (lf 35737416622125) (lf 8486484153190006341676) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950553) (lf 8781442889593360089100) (lf 16711950553) (lf 16711950553)) (lf 3277089)) (node (node (lf 48930482233367) (lf 100059182333976) (lf 48930482233367) (lf 48930482233367)) (node (lf 1548461) (lf 981884782781349942) (lf 1548461) (lf 1548461)) (node (lf 1062975421309026468) (lf 828759099465662500) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178841)) (node (node (lf 35736342749213) (lf 774704904928591900) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369609413) (lf 1117015860944044118) (lf 15369609413) (lf 15369609413)) (lf 909393) (lf 9060401176))) (node (node (node (lf 9739988966106397196292) (lf 125353654517812) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 136347495612456) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 7305676339897124077576) (lf 16040714439) (lf 16040714439)) (lf 3350935)) (node (node (lf 11879456909) (lf 1035947767908483083) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 981884780365135924) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406604316) (lf 7969759133148945661972) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3522861)) (node (node (lf 10671579283) (lf 981884780365135896) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 981890277923536960) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 855785095410728998) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 123705863938193) (lf 918820093004709916) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027382921) (lf 1026940568922259546) (lf 14027382921) (lf 14027382921)) (lf 811059) (lf 85771235426332))))) (node (node (node (node (node (lf 90117) (lf 918820095219302428) (lf 90117) (lf 90117)) (node (lf 1008911880453079196) (lf 8412697168098940895260) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564335753) (lf 1117012562409242714) (lf 14564335753) (lf 14564335753)) (lf 2023603)) (node (node (lf 1138699) (lf 9060728884) (lf 1138699) (lf 1138699)) (node (lf 94569476931722) (lf 119853881704488) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573325) (lf 855785093397463048) (lf 123709085573325) (lf 123709085573325)) (lf 3383707)) (node (node (lf 11879587985) (lf 1117012562409111563) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 1116998268757737524) (lf 1466531) (lf 1466531)) (node (lf 6510272591) (lf 828750302432985110) (lf 6510272591) (lf 6510272591)) (lf 3391797)) (node (node (lf 18143888236565) (lf 1008911876090232856) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 8265123235300205346880) (lf 106115691421857) (lf 106115691421857)) (node (lf 6913040425) (lf 972878685722574886) (lf 6913040425) (lf 6913040425)) (lf 3359083))) (node (node (node (lf 1597573) (lf 85770362912779) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 981879282806915112) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1117019159479009382) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798679)) (node (node (lf 112711552868493) (lf 1035933476740448320) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8456585256) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 7231790286609372577804) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 14161240211) (lf 123154631475296) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 1117015860944044084) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345441489) (lf 972878684648833046) (lf 141302345441489) (lf 141302345441489)) (lf 3522881)) (node (node (lf 88521223348365) (lf 136347495612440) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1008918473160179788) (lf 5033730115) (lf 5033730115)) (node (lf 7315742765) (lf 1071957878195994672) (lf 7315742765) (lf 7315742765)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 125353386082344) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 918834384642424872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 5903624711100845686792) (lf 112713566560397) (lf 112713566560397)) (lf 1040507)) (node (node (lf 647199) (lf 1035940073810214988) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 864785694911365164) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 8781343810401557757964) (lf 66526963769431) (lf 66526963769431)) (lf 3195163)) (node (node (lf 84023517546408279848181766) (lf 126453166358630) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644571321) (lf 9150503894947532996662) (lf 16644571321) (lf 16644571321)) (node (lf 15369789603) (lf 7969732118148251156512) (lf 15369789603) (lf 15369789603)) (lf 3293515)) (node (node (lf 4228112407) (lf 136347495776280) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 112158642618444) (lf 13758931139) (lf 13758931139)) (node (lf 8523735087) (lf 7969885257028256448574) (lf 8523735087) (lf 8523735087)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 94567328989228) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 981896874993221672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 6272631650169745866760) (lf 5302214727) (lf 5302214727)) (lf 141303889002688)) (node (node (lf 3288473613) (lf 136347495612427) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 8486511174787770613804) (lf 3288703017) (lf 3288703017)) (node (lf 120410684874907) (lf 5903651739295679725588) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 48930482233353) (lf 126450682626072) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 855785095276511268) (lf 6912794663) (lf 6912794663)) (lf 3440987)) (node (node (lf 53330676293661) (lf 1116978477548339228) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 125352782102614) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1657385143260282928) (lf 125353386082328)))) (node (node (node (node (lf 548871) (lf 981870486713761803) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 1008892085552283676) (lf 2617548835) (lf 2617548835)) (node (lf 118760544960648) (lf 9150612004428334268512) (lf 118760544960648) (lf 118760544960648)) (lf 135255098540210)) (node (node (lf 614411) (lf 1008906378532012043) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1035951066443415592) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556881) (lf 8781505937789120135176) (lf 123709085556881) (lf 123709085556881)) (lf 3260681)) (node (node (lf 1204243) (lf 119856096591962) (lf 1204243) (lf 1204243)) (node (lf 11363716796102272647188) (lf 119852807929908) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8523620383) (lf 828752501456273430) (lf 8523620383) (lf 8523620383)) (lf 3359031)) (node (node (lf 51129237069837) (lf 112155958018072) (lf 51129237069837) (lf 51129237069837)) (node (lf 141300197744801) (lf 9150566950839874437184) (lf 141300197744801) (lf 141300197744801)) (node (lf 827433) (lf 7453376409769309945894) (lf 827433) (lf 827433)) (lf 3506539))) (node (node (node (lf 1597575) (lf 9328558120) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 94566456066088) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 747672312786239496) (lf 1679437) (lf 1679437)) (lf 16712130743)) (node (node (lf 112711552966797) (lf 1116998270033264704) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 1026915279751774252) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564237461) (lf 7969660049559096819724) (lf 14564237461) (lf 14564237461)) (lf 3195157)) (node (node (lf 29139004465171) (lf 125353654567012) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 125352782102580) (lf 135801968320663) (lf 135801968320663)) (node (lf 140752589619408) (lf 7969876227838769135638) (lf 140752589619408) (lf 140752589619408)) (lf 3227973)) (node (node (lf 846764701413228692) (lf 119853881704472) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713411) (lf 9150566957436944203852) (lf 13624713411) (lf 13624713411)) (node (lf 7315693645) (lf 891817192172601406) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 126453166161960) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 1026920777309929512) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323533) (lf 6493929528659879837704) (lf 130306155323533) (lf 130306155323533)) (lf 1007709)) (node (node (lf 1187975) (lf 112158642372619) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 1549291054346977304) (lf 6493992581253686394892) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3440925)) (node (node (lf 100065692762246) (lf 136348502573176) (lf 100065692762246) (lf 100065692762246)) (node (lf 12013887643) (lf 1035927976699150390) (lf 12013887643) (lf 12013887643)) (node (lf 1876069) (lf 972878685319921696) (lf 1876069) (lf 1876069)) (lf 3539277)) (node (node (lf 10805829783) (lf 981870486713860124) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 1035947767908483158) (lf 15369543875) (lf 15369543875)) (lf 1958118) (lf 9328459800))) (node (node (node (lf 581639) (lf 100064618266676) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 112157300195368) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 6272640657369000624136) (lf 7449731143) (lf 7449731143)) (lf 3219847)) (node (node (lf 5435957257) (lf 9329164374) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 1026915280154820652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410617757850) (lf 6125039689778361270292) (lf 120410617757850) (lf 120410617757850)) (lf 3162411)) (node (node (lf 85232590831888008332066826) (lf 981879282806915096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 9150620988537844842550) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 127008828350631) (lf 1071957877390688292) (lf 127008828350631) (lf 127008828350631)) (lf 3162463)) (node (node (lf 87046200935750735069642768) (lf 8412535038512355262492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 8456585302) (lf 15503777987) (lf 15503777987)) (lf 1007735) (lf 126453166161944)))) (node (node (node (node (lf 286739) (lf 1026906483658555403) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 1026906485403975708) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 1117015860944126048) (lf 58829979623499) (lf 58829979623499)) (lf 2023543)) (node (node (lf 1663115) (lf 1116992771199516683) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 1035953265466703912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107619411) (lf 5682263784414951669772) (lf 6107619411) (lf 6107619411)) (lf 3195149)) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 136347495612468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357932333383710) (lf 7969741119849947774998) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3277119)) (node (node (lf 51129237020685) (lf 1035940071326973976) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115288670369) (lf 1008911878103760960) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288176133265261609034) (lf 8781559997477323096102) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3482023))) (node (node (node (lf 1335443) (lf 105562444922920) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 119852807651368) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 720658412006014998) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264583256)) (node (node (lf 7527046286980976582794) (lf 981896874993221643) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 8412535047308448284716) (lf 130303739076749) (lf 130303739076749)) (node (lf 14094467220) (lf 6272568601973985820684) (lf 14094467220) (lf 14094467220)) (lf 3211543)) (node (node (lf 10182836929063844724740) (lf 125353654730852) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076626847213796245654) (lf 8456585268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214162190496) (lf 7969714100451206758426) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3227975)) (node (node (lf 1302559) (lf 1117015860944044056) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 936856486981271620) (lf 15906676909) (lf 15906676909)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 136348770959400) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 100064014286888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697804) (lf 7969669054559328321544) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2105533)) (node (node (lf 1695883) (lf 125353386082390) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 94566456410156) (lf 7449600047) (lf 7449600047)) (node (lf 1843417) (lf 7453250294686092181516) (lf 1843417) (lf 1843417)) (lf 3178785)) (node (node (lf 13745439023113) (lf 1116978477548142616) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366039781530) (lf 8412697182392592056374) (lf 103366039781530) (lf 103366039781530)) (node (lf 129757741859012) (lf 7969741127546529169444) (lf 129757741859012) (lf 129757741859012)) (lf 3260753)) (node (node (lf 12819095703) (lf 1116978477548240924) (lf 12819095703) (lf 12819095703)) (node (lf 1876165) (lf 1026943867054456918) (lf 1876165) (lf 1876165)) (lf 16040902862) (lf 100064886702104))) (node (node (node (lf 1630343) (lf 119856096297012) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 123151745466408) (lf 3288670245) (lf 3288670245)) (node (lf 16040730831) (lf 7453232278088559411208) (lf 16040730831) (lf 16040730831)) (lf 3293443)) (node (node (lf 82209907429036952849055752) (lf 1026940568519524359) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879678096) (lf 1116987273641803820) (lf 11879678096) (lf 11879678096)) (node (lf 6510321741) (lf 7969714097152671875092) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 10537361555) (lf 123151745187864) (lf 10537361555) (lf 10537361555)) (node (lf 12819292319) (lf 8043699256020504772672) (lf 12819292319) (lf 12819292319)) (node (lf 1108016365720846534) (lf 8781415882289246978086) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163)) (node (node (lf 123705863954589) (lf 8412580074508629049372) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564253893) (lf 1008926170412744794) (lf 14564253893) (lf 14564253893)) (lf 1007715) (lf 8455913483)))) (node (node (node (node (lf 1106053) (lf 85769020735499) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1116978477951549468) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1035953267077333092) (lf 120410416455883) (lf 120410416455883)) (lf 8121147447)) (node (node (lf 81000833945388945089052676) (lf 105562176667712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786243596) (lf 126450951569448) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 6272559594774731063308) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 10403111059) (lf 1117015860944044039) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 1117012562409111604) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288929) (lf 7969786155846221561878) (lf 6510288929) (lf 6510288929)) (lf 3408193)) (node (node (lf 10478164980977407000588) (lf 123151745466392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933595480224) (lf 1116998268758081600) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941613) (lf 855785096081817648) (lf 1941613) (lf 1941613)) (lf 3424627))) (node (node (node (lf 1089541) (lf 9328836648) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 7113965608) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939107644646129676) (lf 6051162634893771505672) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140754200477880)) (node (node (lf 385041) (lf 1026932871938015239) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 8265006130714777223212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106488855) (lf 7969669056758351577100) (lf 48934106488855) (lf 48934106488855)) (lf 3326231)) (node (node (lf 1237015) (lf 1117019159478976523) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 8043699250522946633782) (lf 12886417590) (lf 12886417590)) (node (lf 7181459523) (lf 8781442897289941483546) (lf 7181459523) (lf 7181459523)) (lf 3162443)) (node (node (lf 270367) (lf 1117018059967332376) (lf 270367) (lf 270367)) (node (lf 1459208065340948484) (lf 1026932873683042380) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7449960551) (lf 972888582535184458) (lf 7449960551) (lf 7449960551)) (lf 3539325))) (node (node (node (lf 11074117765) (lf 94561490010123) (lf 11074117765) (lf 11074117765)) (node (lf 100066766635142) (lf 1026926274868150312) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465227) (lf 6125039683181291503624) (lf 5436465227) (lf 5436465227)) (lf 14093884496544902529086)) (node (node (lf 927828394321723526) (lf 126453166162006) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 35737416622121) (lf 981879283881033772) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794139) (lf 936849886958714892) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 48929945346057) (lf 105557411561496) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548445) (lf 8412724203990356328502) (lf 1548445) (lf 1548445)) (node (lf 129757741613220) (lf 7010555471708161441828) (lf 129757741613220) (lf 129757741613220)) (lf 3227993)) (node (node (lf 18143888220177) (lf 9150359765465805717532) (lf 18143888220177) (lf 18143888220177)) (node (lf 13758931077) (lf 123153758814294) (lf 13758931077) (lf 13758931077)) (lf 909361) (lf 9328836632))) (node (node (node (lf 9740061023700435124228) (lf 126453166161972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994466657705893576714) (lf 8456421416) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 7969759126551875895304) (lf 1712209) (lf 1712209)) (lf 3449251)) (node (node (lf 14026940557) (lf 1035947770391609434) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1026920777309929524) (lf 3691421747) (lf 3691421747)) (node (lf 6510305367) (lf 936849887495585812) (lf 6510305367) (lf 6510305367)) (lf 3178801)) (node (node (lf 14698143899) (lf 1008906378532012056) (lf 14698143899) (lf 14698143899)) (node (lf 175926223028272) (lf 1008911876090413120) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720617126) (lf 882806693175001126) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391845)) (node (node (lf 123708011454621) (lf 9150503880653881835548) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564253833) (lf 9150612001129799385178) (lf 14564253833) (lf 14564253833)) (lf 679987) (lf 774704900767711243))))) (node (node (node (node (node (lf 155653) (lf 85770967367708) (lf 155653) (lf 155653)) (node (lf 1008911880453079184) (lf 981870487788011548) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 118761216065732) (lf 119855224012890) (lf 118761216065732) (lf 118761216065732)) (lf 1859795)) (node (node (lf 106507) (lf 8456142859) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 1117012562409111592) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 936849886690279432) (lf 15101206735) (lf 15101206735)) (lf 3178761)) (node (node (lf 14027071633) (lf 1117012563684425818) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 1008918473160097844) (lf 1466515) (lf 1466515)) (node (lf 8523620439) (lf 7969714098252183502870) (lf 8523620439) (lf 8523620439)) (lf 3424565)) (node (node (lf 18143888236557) (lf 1026926274868150296) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 8412697187890150195264) (lf 106115691389105) (lf 106115691389105)) (node (lf 991335) (lf 1071957877524906022) (lf 991335) (lf 991335)) (lf 3391851))) (node (node (node (lf 1138823) (lf 94560953106443) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 1008900880973791272) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1117019159881777254) (lf 981897982156300426) (lf 981897982156300426)) (lf 7986798647)) (node (node (lf 95118293049477) (lf 105560230330379) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 136347898544168) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564352197) (lf 7305577262904345001996) (lf 14564352197) (lf 14564352197)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 1035953265466703883) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 123153758814260) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622460577) (lf 1071957876451164182) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 103914654638229) (lf 8456421400) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033746499) (lf 1026932871938097228) (lf 5033746499) (lf 5033746499)) (node (lf 893029) (lf 7969885249331675054128) (lf 893029) (lf 893029)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 125353654517800) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642884) (lf 100061329932328) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871693) (lf 828743704423596040) (lf 130305886871693) (lf 130305886871693)) (lf 1007723)) (node (node (lf 647215) (lf 112157300195339) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 8412634126500250615852) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348761) (lf 6272613637970259607564) (lf 53332287348761) (lf 53332287348761)) (lf 3244315)) (node (node (lf 84023517546408279781031942) (lf 136347495776267) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819259563) (lf 981884780365398070) (lf 12819259563) (lf 12819259563)) (node (lf 15504007363) (lf 6494001599448057430048) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 253975) (lf 8456585240) (lf 253975) (lf 253975)) (node (lf 1614019) (lf 1117004866230616140) (lf 1614019) (lf 1614019)) (node (lf 69826438324327) (lf 8781541996272953114686) (lf 69826438324327) (lf 69826438324327)) (lf 3473791))) (node (node (node (lf 73735) (lf 1116987273641295883) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 1008918473160097832) (lf 26940786663461) (lf 26940786663461)) (node (lf 647243) (lf 6493992579054663139336) (lf 647243) (lf 647243)) (lf 3162371)) (node (node (lf 5435957261) (lf 136348770959446) (lf 5435957261) (lf 5435957261)) (node (lf 4362477613) (lf 1008900881645305900) (lf 4362477613) (lf 4362477613)) (node (lf 14698561738) (lf 6272586620770541846548) (lf 14698561738) (lf 14698561738)) (lf 3260711)) (node (node (lf 10330573015638421454868) (lf 136347495235608) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823350956087) (lf 9150611981338590085174) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 891813892295540772) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 53328528744465) (lf 7527091322972686172188) (lf 53328528744465) (lf 53328528744465)) (node (lf 12027736550504384708614) (lf 1117019159478976598) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 974965) (lf 125353654517784)))) (node (node (node (node (lf 155659) (lf 981870490002604060) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 118761216065672) (lf 1026943868799320160) (lf 118761216065672) (lf 118761216065672)) (lf 991349)) (node (node (lf 1155211) (lf 1008906381418037302) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 123152416636968) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 7453376393276635529224) (lf 15101206673) (lf 15101206673)) (lf 3293449)) (node (node (lf 1543675923) (lf 1026943867054456839) (lf 1543675923) (lf 1543675923)) (node (lf 1387172460461588500) (lf 123151745466420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8523571287) (lf 7969732112650693017622) (lf 8523571287) (lf 8523571287)) (lf 3424567)) (node (node (lf 18143888187405) (lf 981896874993221656) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 981890280339488832) (lf 106115557171377) (lf 106115557171377)) (node (lf 8120999977) (lf 7674737338654227218470) (lf 8120999977) (lf 8120999977)) (lf 3539307))) (node (node (node (lf 1204363) (lf 100059182333963) (lf 1204363) (lf 1204363)) (node (lf 55528357437477) (lf 100059182432296) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 891787500862357512) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943)) (node (node (lf 6346382602072256233604) (lf 105562176995392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 1116987273641361452) (lf 103915728511117) (lf 103915728511117)) (node (lf 14497235140) (lf 8781316788803793485836) (lf 14497235140) (lf 14497235140)) (lf 3227925)) (node (node (lf 29139004497941) (lf 1117018059967332363) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 126450951569460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709555343520) (lf 7969885235038023893014) (lf 123709555343520) (lf 123709555343520)) (lf 3342661)) (node (node (lf 846764701413228684) (lf 1117012562409111576) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 981896877409255500) (lf 14161584323) (lf 14161584323)) (node (lf 7315693613) (lf 936853188446388286) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 9329000488) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 1035927976698888232) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 828744803935240200) (lf 130305886822541) (lf 130305886822541)) (lf 893021)) (node (node (lf 1302673) (lf 119855827861590) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 981879282807259180) (lf 7449468971) (lf 7449468971)) (node (lf 1549304248486510616) (lf 7969732107153134878732) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3473693)) (node (node (lf 100066162565254) (lf 136347898544139) (lf 100066162565254) (lf 100066162565254)) (node (lf 104466222563498) (lf 1116992771199778870) (lf 104466222563498) (lf 104466222563498)) (node (lf 6778560549) (lf 8781587015776552484896) (lf 6778560549) (lf 6778560549)) (lf 3178833)) (node (node (lf 12819112095) (lf 1008892084880736284) (lf 12819112095) (lf 12819112095)) (node (lf 1679557) (lf 119853881704534) (lf 1679557) (lf 1679557)) (lf 16040902862) (lf 94560952975371))) (node (node (node (lf 1122439) (lf 112159514787892) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 1117004865827602472) (lf 3288670247) (lf 3288670247)) (node (lf 909391) (lf 6494001586253917896712) (lf 909391) (lf 909391)) (lf 3252619)) (node (node (lf 3288604689) (lf 1008926169741606919) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 6272613642368306118676) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 10404368998033136959498) (lf 94565113888792) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 96114251527134608588390430) (lf 1035927978309894198) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805726941383) (lf 7969930278730879074340) (lf 135805726941383) (lf 135805726941383)) (lf 3211615)) (node (node (lf 87046201075363972919820304) (lf 9150404801462079504412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843527) (lf 136347898544214) (lf 15503843527) (lf 15503843527)) (lf 974947) (lf 136348502523928)))) (node (node (node (node (lf 548883) (lf 1026906486276390940) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 9150620974244193681436) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 123153758896224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523817079)) (node (node (lf 1155085) (lf 1116992772475125814) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 125351439925288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839151171) (lf 5903624713299868942348) (lf 5839151171) (lf 5839151171)) (lf 3244301)) (node (node (lf 10403094675) (lf 1035951066443415563) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8456421428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 6494019608349008805910) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 10477894764999764770828) (lf 112157300195352) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197695665) (lf 9150611986836148224064) (lf 141300197695665) (lf 141300197695665)) (node (lf 109412288176133265261609002) (lf 8781623047872106397734) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539313))) (node (node (node (lf 1597587) (lf 112155286634507) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 123151745187880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 972867687720615972) (lf 44535388872717) (lf 44535388872717)) (lf 141303956299961)) (node (node (lf 139275) (lf 981896878281670732) (lf 139275) (lf 139275)) (node (lf 6936768500368374268044) (lf 9150404810258172526636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14497120404) (lf 6493929530858903093260) (lf 14497120404) (lf 14497120404)) (lf 3227927)) (node (node (lf 10537312403) (lf 126450951569419) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 136347898544180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 6493992588950267789338) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 2214846491) (lf 123153758814232) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1008918475173527628) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 936857586492899398) (lf 15906480301) (lf 15906480301)) (lf 3441021))) (node (node (node (lf 11074084997) (lf 9060728872) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 105558888153128) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062962225558880396) (lf 6493947543058389352456) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941693)) (node (node (lf 1302663) (lf 125353654517846) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 7969759128750899150860) (lf 16711950553) (lf 16711950553)) (lf 3211553)) (node (node (lf 48929945346069) (lf 94560953106456) (lf 48929945346069) (lf 48929945346069)) (node (lf 104465551409306) (lf 981884781439172662) (lf 104465551409306) (lf 104465551409306)) (node (lf 129757741858980) (lf 6494019616045590200356) (lf 129757741858980) (lf 129757741858980)) (lf 3342673)) (node (node (lf 855771900802187414) (lf 85770363011100) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613957) (lf 1035951066443415638) (lf 1613957) (lf 1613957)) (lf 7449976913) (lf 105562176487448))) (node (node (node (lf 1122313) (lf 123154631229492) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 125351037157416) (lf 2751766537) (lf 2751766537)) (node (lf 13893198023) (lf 8781397851398063046664) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 9731940489) (lf 1026940568519524363) (lf 9731940489) (lf 9731940489)) (node (lf 105564995944592) (lf 94566456573996) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321693) (lf 8781370836397368541204) (lf 6510321693) (lf 6510321693)) (lf 3440941)) (node (node (lf 120407060603027) (lf 125351036878872) (lf 120407060603027) (lf 120407060603027)) (node (lf 105565935550622) (lf 8265060184905422045248) (lf 105565935550622) (lf 105565935550622)) (node (lf 1108016365720846502) (lf 828759099599880230) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687)) (node (node (lf 123708011454623) (lf 9150449837458353291292) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277897) (lf 9150593986731289870426) (lf 13356277897) (lf 13356277897)) (lf 1007667) (lf 9329164312)))) (node (node (node (node (lf 1138821) (lf 1116978477548142603) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 819749693805658152) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1117018059967381604) (lf 120410282221763) (lf 120410282221763)) (lf 8523800679)) (node (node (lf 81000834017446539126980612) (lf 981890277923356683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1117019159478976552) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 6493920523659648335884) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 119855223881780) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510223393) (lf 8781442895090918227990) (lf 6510223393) (lf 6510223393)) (lf 3440961)) (node (node (lf 88521223397525) (lf 125351037157400) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602263833815416992) (lf 105561572851776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 893035) (lf 891813893100847152) (lf 893035) (lf 893035)) (lf 3252619))) (node (node (node (lf 872488965) (lf 119856096297000) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 136347495333928) (lf 125355869642914) (lf 125355869642914)) (node (lf 100344827939109294114897932) (lf 6272523563778688778248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1153058410315055288)) (node (node (lf 647185) (lf 1026932871938015243) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 8412580083304722071596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839052823) (lf 6272586616372495335436) (lf 5839052823) (lf 5839052823)) (lf 3408153)) (node (node (lf 47832447000599) (lf 1117019160754192486) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 8265060179407863906358) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181459491) (lf 936849887898239002) (lf 7181459491) (lf 7181459491)) (lf 3195211)) (node (node (lf 2080595991) (lf 125352782102552) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512599404548) (lf 1035940071595622476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8523735147) (lf 972891881070067792) (lf 8523735147) (lf 8523735147)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 864785690750451723) (lf 13221601413) (lf 13221601413)) (node (lf 126455045701766) (lf 1116998268757737512) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 6493974564656153624584) (lf 5436465223) (lf 5436465223)) (lf 17249018081)) (node (node (lf 1187857) (lf 7114244107) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 9150566939844758159404) (lf 3288719401) (lf 3288719401)) (node (lf 6241869899) (lf 7453340366678639755276) (lf 6241869899) (lf 6241869899)) (lf 3195173)) (node (node (lf 18143619751945) (lf 5771690008) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 8486511180285328752694) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 7305703376888051138596) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 35736342732825) (lf 918820090991247388) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543813) (lf 1035953265466703958) (lf 15369543813) (lf 15369543813)) (lf 7449747505) (lf 119852807421963))) (node (node (node (lf 9740061028098481635332) (lf 7113965579) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 1008926169741606952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 828759097586614280) (lf 6510223437) (lf 6510223437)) (lf 3482023)) (node (node (lf 10805715081) (lf 119853881704459) (lf 10805715081) (lf 10805715081)) (node (lf 1499315) (lf 1116992771199516724) (lf 1499315) (lf 1499315)) (node (lf 6510305359) (lf 972878684514615316) (lf 6510305359) (lf 6510305359)) (lf 3211569)) (node (node (lf 14698111123) (lf 1026920777309929496) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 1026926274868330560) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 891813892429758502) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 123708011454609) (lf 1026906483659030556) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564335813) (lf 1026940570264436826) (lf 14564335813) (lf 14564335813)) (lf 111830139851395718072385586) (lf 819740903148535836))))) (node (node (node (node (node (lf 286725) (lf 85767678558219) (lf 286725) (lf 286725)) (node (lf 1008911880453062800) (lf 9150566931048665137180) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 972891882010476680) (lf 1117012562812010586) (lf 972891882010476680) (lf 972891882010476680)) (lf 1859763)) (node (node (lf 221195) (lf 100064618528822) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 119855223881768) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 972878683709308936) (lf 15101206733) (lf 15101206733)) (lf 3211529)) (node (node (lf 14027202705) (lf 119855828156506) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 1026932871938015284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510272543) (lf 6272631657866327261206) (lf 6510272543) (lf 6510272543)) (lf 3473717)) (node (node (lf 51129505521691) (lf 105560230330392) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691389089) (lf 8486484164185122619456) (lf 106115691389089) (lf 106115691389089)) (node (lf 843817) (lf 7305766428382346068006) (lf 843817) (lf 843817)) (lf 3441003))) (node (node (node (lf 1204359) (lf 94567328481320) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1026915279751708712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 136347898544234) (lf 981896882577490058) (lf 981896882577490058)) (lf 7986667575)) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 819749693805723692) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564352149) (lf 7453151215494289850380) (lf 14564352149) (lf 14564352149)) (lf 3457297)) (node (node (lf 1220629) (lf 1035953267949748324) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 125351439925300) (lf 100617327796375) (lf 100617327796375)) (node (lf 141302345441441) (lf 7305766419586253045782) (lf 141302345441441) (lf 141302345441441)) (lf 3178821)) (node (node (lf 103914654638221) (lf 1008926169741606936) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570650179) (lf 1117004865827684428) (lf 5570650179) (lf 5570650179)) (node (lf 893005) (lf 8781541988576371720240) (lf 893005) (lf 893005)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 126452897726504) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 981884780365135912) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 5682272789415183171592) (lf 130306155323589) (lf 130306155323589)) (lf 1007707)) (node (node (lf 81605370723245044590002182) (lf 112159515033676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8486421102795223040044) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882073) (lf 7453205258689818394636) (lf 66526426882073) (lf 66526426882073)) (lf 3277083)) (node (node (lf 819742003734659206) (lf 136348770959466) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819259547) (lf 1008906378532274230) (lf 12819259547) (lf 12819259547)) (node (lf 15504007331) (lf 828753601639006240) (lf 15504007331) (lf 15504007331)) (lf 3457357)) (node (node (lf 516127) (lf 136347898544152) (lf 516127) (lf 516127)) (node (lf 15369543875) (lf 1008926169741606998) (lf 15369543875) (lf 15369543875)) (node (lf 61030076833839) (lf 8781560015069509140550) (lf 61030076833839) (lf 61030076833839)) (lf 3539327))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 828752500516749320) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 2214731785) (lf 9060728918) (lf 2214731785) (lf 2214731785)) (node (lf 4362477609) (lf 9150593961442522431532) (lf 4362477609) (lf 4362477609)) (node (lf 14698561690) (lf 7969687075554907602964) (lf 14698561690) (lf 14698561690)) (lf 3309863)) (node (node (lf 1269787) (lf 8456044568) (lf 1269787) (lf 1269787)) (node (lf 69823350956079) (lf 1026920779055136822) (lf 69823350956079) (lf 69823350956079)) (node (lf 131407143526599) (lf 936849888569327652) (lf 131407143526599) (lf 131407143526599)) (lf 3490139)) (node (node (lf 53330676293657) (lf 8043600157037493141532) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736550504854511622) (lf 126452293746774) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 958563) (lf 126452897726488)))) (node (node (node (node (lf 286731) (lf 1008892084880637963) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 118761216049288) (lf 9150621011627589025888) (lf 118761216049288) (lf 118761216049288)) (lf 958565)) (node (node (lf 1269899) (lf 1035927979182309430) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 1117015860944044072) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322190992) (lf 8781541966586139164680) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326217)) (node (node (lf 1812111379) (lf 1026943867054456843) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 125351037157428) (lf 1499191) (lf 1499191)) (node (lf 8523538511) (lf 828753600967917590) (lf 8523538511) (lf 8523538511)) (lf 3522871)) (node (node (lf 51129505521685) (lf 1008918473160097816) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557171361) (lf 8412724209487914467392) (lf 106115557171361) (lf 106115557171361)) (node (lf 991273) (lf 7969885243834116915238) (lf 991273) (lf 991273)) (lf 3285391))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 1335435) (lf 1335435)) (node (lf 55528894308389) (lf 112155286732840) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140427) (lf 666609718516678668) (lf 51132727140427) (lf 51132727140427)) (lf 136356019617974)) (node (node (lf 7526974222789667537028) (lf 105561572507659) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 94566456131628) (lf 130304007577741) (lf 130304007577741)) (node (lf 14497235092) (lf 5682272791614206427148) (lf 14497235092) (lf 14497235092)) (lf 3326229)) (node (node (lf 29139004465157) (lf 1117018061242564708) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 1117019159478976564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140752589619360) (lf 7969930271034297679894) (lf 140752589619360) (lf 140752589619360)) (lf 3162439)) (node (node (lf 846763051944411276) (lf 119855223881752) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 8412724216084984234060) (lf 15235326147) (lf 15235326147)) (node (lf 7315497005) (lf 972881985465417790) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 100062672109608) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027697860) (lf 7453160220494521352200) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1711434936395595868)) (node (node (lf 1695889) (lf 119852807929867) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1008900880974135340) (lf 4228243495) (lf 4228243495)) (node (lf 12691900407449987498008) (lf 828753600296828940) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3490077)) (node (node (lf 819742003734659206) (lf 136348771008632) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466222563482) (lf 100064014549046) (lf 104466222563482) (lf 104466222563482)) (node (lf 107598678076771388835266596) (lf 6494001601647080685604) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211601)) (node (node (lf 10671579287) (lf 1026906483658653724) (lf 10671579287) (lf 10671579287)) (node (lf 15369609413) (lf 1117012562409111638) (lf 15369609413) (lf 15369609413)) (lf 1958094) (lf 9328558104))) (node (node (node (lf 1237127) (lf 9060401204) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 112158642372648) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 828753600028393480) (lf 14027448523) (lf 14027448523)) (lf 3260675)) (node (node (lf 5436088337) (lf 1008926169741606923) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944592) (lf 1026915281496997932) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869901) (lf 6493974571253223391252) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 87421711769747) (lf 1116987273641295896) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575607) (lf 1116992771199942710) (lf 12953575607) (lf 12953575607)) (node (lf 135805726941351) (lf 828755801064947750) (lf 135805726941351) (lf 135805726941351)) (lf 3244383)) (node (node (lf 87046201075363972919787536) (lf 8043645193033766928412) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177349128326) (lf 8412724223781565628506) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931) (lf 136347495104523)))) (node (node (node (node (lf 548899) (lf 1035913683047514123) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1116978477548781596) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1117015861346893920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8121147495)) (node (node (lf 42334217805837) (lf 100064618856502) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292748) (lf 1117018059967332392) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586627) (lf 6051198665889813790732) (lf 6107586627) (lf 6107586627)) (lf 3260685)) (node (node (lf 12013707411) (lf 1035951068926492768) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1008926169741606964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321745) (lf 7969759134248457289750) (lf 6510321745) (lf 6510321745)) (lf 3350935)) (node (node (lf 10478164982626875818004) (lf 1117004865827602456) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 141300197630113) (lf 1026926276613275712) (lf 141300197630113) (lf 141300197630113)) (node (lf 109412288176133265261412394) (lf 7969786166841337839658) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359091))) (node (node (node (lf 1597603) (lf 112159514787880) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 125351036878888) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947140) (lf 5460866824533992112136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303956054201)) (node (node (lf 139271) (lf 1008918473160097803) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 864785692227010604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973401671) (lf 828744804203675660) (lf 5973401671) (lf 5973401671)) (lf 3277079)) (node (node (lf 10537312389) (lf 126453166194790) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 7969732114849716273178) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 2214846487) (lf 1035953265466703896) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1026932872340865100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307430383788) (lf 972886383511928902) (lf 130307430383788) (lf 130307430383788)) (lf 3473789))) (node (node (node (lf 13221568645) (lf 8456044555) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 981890277923356712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062963875027648652) (lf 7305604282303086018568) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17181802684)) (node (node (lf 1695879) (lf 126452897726550) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 8412697176895033917484) (lf 26941189365801) (lf 26941189365801)) (node (lf 2040025) (lf 7969786150348663422988) (lf 2040025) (lf 2040025)) (lf 3244321)) (node (node (lf 18143619768329) (lf 3489988632) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581245) (lf 9150566945342316298294) (lf 1581245) (lf 1581245)) (node (lf 125909249589412) (lf 7969759141945038684196) (lf 125909249589412) (lf 125909249589412)) (lf 3359063)) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 123152416637014) (lf 15369543813) (lf 15369543813)) (lf 7449976881) (lf 112155286503435))) (node (node (node (lf 79790579942186610048679940) (lf 125351036878859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 126450683002920) (lf 3288670217) (lf 3288670217)) (node (lf 16040714443) (lf 6494019600652427411464) (lf 16040714443) (lf 16040714443)) (lf 3326211)) (node (node (lf 10805715085) (lf 1026940571136852058) (lf 10805715085) (lf 10805715085)) (node (lf 12886352016) (lf 1116987274044571692) (lf 12886352016) (lf 12886352016)) (node (lf 6241755165) (lf 828753600833699860) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 14698127515) (lf 136347495333912) (lf 14698127515) (lf 14698127515)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 7305703377987562766374) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145)) (node (node (lf 106113677893777) (lf 8412634117704157593628) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564335815) (lf 1008926171754922074) (lf 14564335815) (lf 14564335815)) (lf 811091) (lf 85764591550475)))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 918828887084204072) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 125352782151780) (lf 120410416439491) (lf 120410416439491)) (lf 8523800663)) (node (node (lf 81000834017453136398098442) (lf 1008911876090232843) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292621) (lf 126452293746728) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728659) (lf 828743704692031500) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 14161207443) (lf 123154363039840) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1026943867054456884) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287299617) (lf 855785094336987158) (lf 53332287299617) (lf 53332287299617)) (lf 3473729)) (node (node (lf 88521223397517) (lf 126450683002904) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1116998269160849472) (lf 1597507) (lf 1597507)) (node (lf 7315742821) (lf 936849889374634032) (lf 7315742821) (lf 7315742821)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 8456142888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 6493884492663606050824) (lf 114912724082885) (lf 114912724082885)) (lf 136905708208312)) (node (node (lf 385035) (lf 1026932874555457612) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 8486367059599694495788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 103367511405016791359471638) (lf 7453178237092054122508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490073)) (node (node (lf 84022336846697872777953286) (lf 126452897923174) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 8412634131997808754742) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 972878684917268506) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 4228112411) (lf 1117019159478976536) (lf 4228112411) (lf 4228112411)) (node (lf 1459221259480481796) (lf 9150621000632472748108) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8523735143) (lf 1071971072872398928) (lf 8523735143) (lf 8523735143)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981061849222) (lf 105561572507688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 663631) (lf 828750301493461000) (lf 663631) (lf 663631)) (lf 17249018049)) (node (node (lf 1140957193) (lf 136347495612423) (lf 1140957193) (lf 1140957193)) (node (lf 4362477615) (lf 981879285223211052) (lf 4362477615) (lf 4362477615)) (node (lf 6107521051) (lf 8781559983183671934988) (lf 6107521051) (lf 6107521051)) (lf 3162407)) (node (node (lf 48930482233365) (lf 123151745089560) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953559197) (lf 9150593966940080570422) (lf 12953559197) (lf 12953559197)) (node (lf 7449927751) (lf 7453277329477995986980) (lf 7449927751) (lf 7449927751)) (lf 3342681)) (node (node (lf 53328528777241) (lf 1008892084880834588) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 125351439925334) (lf 1630279) (lf 1630279)) (lf 893009) (lf 119856096296984))) (node (node (node (lf 9740061028098951421958) (lf 136347495333899) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 10994736874783114616842) (lf 1026940568519524392) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396644407632502292496) (lf 7674638242969750470664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3514795)) (node (node (lf 11879456905) (lf 119856096428122) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 981890277923356724) (lf 12282388643) (lf 12282388643)) (node (lf 8523620443) (lf 7674755343157132083220) (lf 8523620443) (lf 8523620443)) (lf 3244337)) (node (node (lf 8043492070650799079562) (lf 1116992771199516696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047604256) (lf 1116998268757917760) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 843877) (lf 909828290939273254) (lf 843877) (lf 843877)) (lf 3457381)) (node (node (lf 864779649745649808) (lf 85769021210652) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027366537) (lf 9150621008329054142554) (lf 14027366537) (lf 14027366537)) (lf 2023651) (lf 864776894657298443))))))
set_option maxRecDepth 524288 in
private def p28824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a41888ec487df01cc1f747119cfe1c4238ac7730e293c562828acc8d831eac36046e7804e00cc12d4673803219cc3734ed786ee3b5a789c1150071051e03881cb0642051a788c1cb01b53b6623c8ed88d43015470e40c78d42031a733c05100da399a787c0551bf53b96083847101b50206014802101011b7e36f809c8d6b051c00f8e4c8d3f019406380650d3e1e7435a8ee49e1b196454f4f0b8a0a2f2a772cee5027d3c2639786849e0f1c9439183809e0b1b0c3984f0388f2173a34ec0c70e7a1a72780c505179939ee73d80c69caf0b2472b473d8f5a1cf277fc09101b5109604984248d370194063869b0f561a1403d8007048939f60638e7d02811cce063869b0d3e1eac3ce86850e6601e400483e08853024c2144efd80e2036a77cc1bf010e3be277dc0cf05e5398e1888e629df304441888e9c9def00f404e4ef5819e0bda770c0e908c63b82779c45b00ca0e941f14ef180ca0f8a777c0e908d2158c7704ee99dd2031a776c4770b9d3bae07b80da9dd31a7c344807a8d4b1a940634ee780ca055c0a04ee5861e096a771c6890ea13b8613b866d80ca19b276fc4bd1d393b7634d80c6848b091412847998f661e642fe4edb8d121bfa76cc5710ba53a26032804300f10db60d980cd0cb20db41bb82f69cc7019434687730dce093c00980071cc51a36032868d0d723a2273dce7b04a93b5e32c836c8e271e3c3894e69818e39a40f74ed59cfe1b12335c019018e19ac33446ef8ee61bba0a5c06f02953b4603781131da11cae3ce872a9da701bc768c1cb02911ce638b87389d9f0e1417b4ecd8f3a1cac1e04e158346385236fc6df018d3b2e10b823a8ce3031c33881689d933ad41c04e71842a39c2752c05f1d493b1e34486949d8b044409f4ec389f6303213dc08904f53b061e985529d7f0adc15e80f905ed3af606682f69d7701b40298e4c9c3701b40298e1a9d6703e47594eb982060bda75bc7550e2e1a6274cc08d01f20aa474c4eb58f461c72339c7730ce53ace15482f29d63193c3d087b30f613abe1ec85589d5b033406a8e849d5701bc089814a9d530b9c1bd47a38f4a1e8a351c6a3018d17262ae85c89ca703dc7294ea788e6036a33cc0f50cf13a9610a823a9d47033c2e74ea181b2173a375c7ab0dd51b8e3ce86e29d3f1b5c344c79d0d110536037814c9d3b019c0638e7d02893a6e082852504091a4e3d686929bcb17f43278de50f2d3a6602d80ac9d2f1eb43764e7b9cf61b8a747c1fb073939de0348e8e8dbf1a6c3d586908cf3023402880ac8ceb1ce406386790d49199e36f86e70cce19d434287371ced3a5634f80c68cdb031c34d869f0cce19b434287331cef39dc03d4e938f3a1cca748c6e70ee61cda747c20f04a13a360d181fe9d170e9425e83e89d1301dc002813e9d0f026417586930dfb1eb437e4e8580a60202741c09308de036a740ce7d018d39e673c80c69cff1e7435a4e7d8d6a39ee3ce869e9cf31a84703813e9cef00241f14e53811a068c72946b18f561ac273ac0670082039c0ab8e7380ee39560638e550d0939c6038831d04b51b1e3c786c69cbf397c36f4e6f837a04fa736c7ab0dbd1b0e3d686c28e5f1eac39746718d8619ae3d6869c801705ac36186c70cd619c434e8741018e002c20a4e6b8da607aa734ce550da5399e07a80809ccb044c0a346b78d6e1e3c3724e63827e01dc730c6b11cbf1eac34246d58daa39763d686aa9cb719d43734e598f821e163d98784848b1b9c06386750d4508f611e80210489395e107824e8df70bac06386fb1cab1eac34d4e5380b202b2728c071042a096a3c8c071042a097233ec67d0f21393e011803704751ef632d86838f7a1a0c3d7c7af0c9d393607e80808e1f0f4c25646818d021c3a725c21f0442182a724c4d70c711c0e3d987029c8f126c722c3cd0959390e38e837a9c83126c2574e3f8c56197c19c863c9c7b086c01c4e3b898212ba71cc1e706f91c2e38c87058f7e1c2a33dc70506fa19ec38e4e378f7a1efc3804e358612380e3278e030e0918ce30686328f3704f418a47618f3617f235fc7610f7e1b2233fc67f0d7d38ce3df87609c6307ec29947578f7e1d5a717c34f06a20c0c1414e2d8d9638ae3d287049c5308941414e278b620f642274e2589aa197431c466589320eec00c87270f561992711c62106ca0c4a10cc219042e0d4a710c3531c3f024410b82829c3b01b470dc0ff0101386608b81389be30ec46f84e17812611d41d884289c2b044c09c4e138cba1902708c13900660902707c35906a538361ae86569c17033c06c82009c131cd4703c78f0d6d381606980d70071380e3d287b48437086410d860a9c0303f40e581fe9bff18a431f4dfd81fa072c1004dfb81fa1dae0368080840f1eac3b54203840e03341014df989b219026fbc1031beb0e4c17b4df388fe1cbc3d5874c9be3024c23a84208a5314a432b4def8cc2195a6f6c093075610fc23784209bd7193c1bd87b10f661c6a6f4c3610cad379e1af86569bcb1efc3d74de38c8e168420985968ef71ecc3bd4295852a378632786f70f261eda6efc5b50cad377632384ef082613826edc57104c53766242848d01b5375e3cf8dd58f7e1ef26e9c60d0c32131c3194dd1824605fa6e7c60d0c3618ca6e6c49d093e00e2131c21d04c510de2d384f3086d372e17285a90529) (q (ReplayFast.packedGroup 6 0x22449a48d99f8e23e446c8940a00b16943d75003895a40063028552924b022c04284b51fd20ee41e68925118216ac21d4fff9092135449d4ffd893612b27fdc4d51c8124d67ef89349ff318443534ff78f1a1be46e54ff581f602c27f9c2fb0e120c1a7f8c1d70a5d3fbe2cf8fac9fbf16747ef4fed893612ca7f5c49b07b212ca2cbc5a30f5e1dd42cb4fe987a612d27f3c6610a553f9617d836506293f8e35387830b313f863ba86f091b3143446c4fdf8b7a165a7eec1fb07313f6e36787968e8b1dd43a24fd982ee139a7ebc6150c653f56394874e9fa71e843194fd188fa3f3e2d384389f9b04dc2594fcb8a86150401c4faf89ea3eba7e4c49b09c93f1e0bb8fc58936139a75ac6331d6a0df27e1c1f903e6036a7e0c2e5052d3efe1ac86569093163c4244fbd89a61c3a7ddc7830d4d3ee61b1837c9f6f193c2f586329f6b0d5c32b4fb1811602147d84fad811602247d64fb39d6218ca7d8c47d08713ebe043808503c606627d6c5370b313eae3a386cc9f5301a439b8e931cb63a5400782509dd702347754fa7803e08ea7d2c05d015d3e8e34987309f430e947cfc3e31f3b3c2403d4f9b80ce12f43d58e0902893e660c6809886d70b141bc836a9f2f010c0748f9584ee01ea7c9c2c506f21a8c38a836a9f23038c219804901393e3e02183e31f1b3c2403c4f8b80a202ba7c4c4730b993e1e0e18311027d3e160728049086a02727c1c1cb071208127c0c1d302913dfe08382f29efb00d408b811907de159e2b3856d0c153dee72982af1ee53de626c8342855b394c0d182af055919c604482cb0ce1397e72f82508ee70c443b986b7049d0ab615685291ee6080a7bbc3851ed13dd617b8f73872e0e4432b4f719bf6072c00f81489edf13ec0f54f6d8dc6093a7b5ce5f049d3a4674882529ed3041c17b4f6788be1cea7b2c03302710e361c686569ec700f421a80791ec33b1c04d4f5986ea0d6c7ac4f5f89da19da788c06f1e213d761c48eb89eb7136c0b64f5985fa0d4a7abc37101b53d561d083e09ea7074c0378ea69d233a441f34f5183a639d27a7ce9f03d53d3621a809a9e970c1c381871b06f53d2628f81ea8cdf0504703866e85630acc15886569e8f1cec35286850e7201ec00483e09e8b09443708729077d3d0e25e81449cd71cec7354f41843208ea79fc1411daa05aa1d4c3a907dd3cf6014823a9e7713dc7774f398d1201ea79bc5fd0e013cd602a876a9e67158c798c3a107c53cbe23883ee9e5b0e1c19d4f2b8e46193a15cc47901b50ad615c865505693ca63a6847e9e4f1aac03c4ef983a6053277bc6b11cdd3bc607d844901613bbe32783af8e460df21d6c3af075a182a773c05b056611340584ee583821cea770c0771cc239ba76ec30706261c143804ead80a61daa745c2c304ca3a12743c1131d5a0522742c0e3008e0a343dd4e7b8e921e5a73ac11302910cd60ab8e6e865b0cb430183349c2309543dfce9107c51a7e038869e8017022c00547bb810a3a1a36fc0850dbd091603482448f7301a473d4665892e19923dbc08b1dc11ed61618eee8ccf01ac33347b3836e39d23d8c0eb08fd1eb61678ef88f57119474547a580be38423cec0731dc91e4e0db8ee68f1f11747784789810a3bda03dc06500f501de032807680fb019403e407980ca01e203fc06500fd165e32285968b3319142cc45958c8a16522c9c6450b25153e307854e82d3021c0b4424f80d2093a04ec085013909f6044827c82d7021c0b5416d810e05b21f2c06b07c90f8e03583e28133021404c44178116105a1f0c06b07c10fa603583e887cf01ac1f3425380d2094a12bc06904ad0946034825084ab01a412a414580ce05120a0c0670281050e0338142827f019c09f44158116105204dc0850135027e042809e886f11f421b430b8c220c2a184c61106110c36308830c860f1844183441981161062270c64709c1196e321865a84ff022413f477d80de3a123b0c7a50ec11c363d2870c8ef31e943be47698f661da2379c7b30de51d6e3ce875a8d5b1e74356473b8f563b72392c7ab0e751c8e39287228e131c9438446f98e4a1be2368c7250da11dde3bc87768ecf1de43b347498ef21d22367c7790d9d03ce3c980f28f071e4c3c447478f261d1a3bfc7930efd17f63df85fc8eeb1efc3c147178e2e1dd23afc7170ebd1d5638b87548e5b1c5c39644f98f1e13e23b8c78f0ee11d763c7875c8db31e3c36c46698f5a19a2394c7ad0e511b763d686dc8c9f1eec32747978f72193a3b4c7b10c9d1a9e3db864e8cef1ed432745fd8f2e17f227cc76909f103ce35380f2803319dc00c466f8cde0062334c6690031395e0348e569cdf04440338e6e9e3f06d478f4e498c523922714c0911c513c9602f8e188843024c21040b1811a02c26edc0711bb5096e038825a8847024c21144278126109a12fc07104bd0976038825c84c301c4130428381220a0a0a7c06f029d02be04680ae815b023405640b3811a02ca0a4c06f029137460478dd082ff023c0bf426380e2098a355c6870f5a1aac0984f238b62195a726c06f1c993c860b181ea876f15041db4e6580de399278fc087021e060c0b44f1d8e0e1bde3c986f69e37112c2944f1984023c5c0ff46fd8396053235ac06f03961ad2376c6fd0dd93c5e330835d1bbd39360288e4c9d8b16d42274773837e) (ReplayFast.packedGroup 6 0x2247ef8930906b452c43e85b50b1620d28a5c59b0112021411882990dea38ac37c8611060e17d4327487d8b16209243bc2fd065d20a6414887d05c621dc42d5149895a2216300863890fb21f4414887710b6166c045808501120a5c37887751fbe221243bc5b30b1621da399c733000600447c64e29869e0d541ac8e28a28f085412f42539f3e094a8a2c6070af1450e3048332a283398403c43e587420f92699c0fb0165199e7cf8666999316742d385a5176d33066608cc91a6544fe31186190c3e309289ec62d0a7e15ca89dc0ff05ed44e61a9829d1c4144de10582cf049d3e2e07a8f8a847f085c11f51358c160eb4899c547007144c61d1842d082944be1ba835706a544b610e82829d1b072c07b8e8ca257013c2a683bc9dab3b540b64fd587763f5423f5129840238340ff50ad8aca42b2889c18d2225449e06b85cea24b067c057512389ce10a285bc20b216d44863708250871b0e341a15019a032148288fc27b0dde40fa660c18d0306330288ec1270969446e3008609066d44660e29117897a050288ace411bd9444e1468098a2230b941c0510f834e195a79ec01b1e79443616180c6a2130634884510b8112083c334510981c2026a883c639220b180425751038aa6440630284b2a1ff0a3404e43958a221c5c35d438d872a0e3287ec709061943ee30c86329cef0b2473b50b784ca42da87cc17705fa0d3a87bc5f10611084e3d0870319d9084610982110bf943d639a8e931c0e3a540068140a1e714fc2aa50f1859e398a2bdc703061915de2bd85ff0aed43be358813ea1db16d40558456a07306f481c50eb8f421c0c18350d181aa032c10290d09f3f005c0038f9ea1d3010c03c90e7877a43963948686a1a301bc03690d09f473e8c04d50e38c560ce484050e1a0d609027a5c2fb1e95437e17383809f1f0e847c750dd87420eea86dc3a121b31a1c39483baa1af18a431c50d5990e056462650d199e24344622806f00da434e0a88c4ca1a301bc678806d18bd33c6678815702ba3382678ccf102a6340a0a2c2570d6e0512867c5cf0af543361bd87230f8d432e1368c64a193316c1368c5c9a8b09bc13b8d44a18f0d5c1cd50c584d6099c6ac50c38b66156a860c53f0af142fe00d8029048142f63b590bb8042096a85cc68b0e6a0f84004807886d706e41b550b785860912333c66704a142d614190b385fa42c61ac834ea15f073c0a449fd93fa130c50450ad85a2094279cc47f1e721d42258c023005600c401b8dcd096142ae06c80cf040942a615082f2a14f033c2e850a587561082851ce4b04b542861ad8656a13f137c0b6509d876a182a84dc4ab0819426635387830b251d963c18764a12f1dd4380509582920cda47cc35711f1424e038825d005e036a35fc6bf033138363308e0c9e5f102c797840ea12318ac31c508f89ae3912846c1cd1dfd422e29f85528f031d243c0443d8b5e025c35387470879148e32884570a4612b273dc4f31cf610da844c5bb0a72164a1e3c3c707ae00e2843c36506f9421649e858710a5420e2d98ec18a7e3b02840c65f0c7541fe7158306a0fb0f4c2054e5f9cbe01ea83dc4d50c79248e31285391bc9242e82f892311e21414485492389f6143449147e18fbe13ec3f05079805e096a83bc093011e180427550758b1223da839c4870a65231e2d788c6a0e316a43b4506f86121c243d4863290c71684431506d89ee13c445a506b8b66195a828c08d01220aec15a85b320a141a626984aca0cf1dfc383506585f6418e096830899db0bec1844cc5811a023c0d7487990f208ac118884490f320ac1168878997b024465e8cc5030a06246764cc5997a02340488c9b03063312463c5a3118d204620985929013202427d88108f37189c3cd5061920a417e049808f09d141762098598a0b7023404781aca0b30074017823aa0af124c6ee4d318b16214a672c03d00ed32f60468091011e32f4698818d19c941563c18594a0a7032417b4fa188c63e82828c01d005e0902827cfbb0b294136353867d0bc5412e2ce85a7118d24ae2d2859d125541262d387969d8f00f403c8ec70f11411e06482f2999306246645045843a0972821ce892083398409f429180ba02c2112c6110e061da4148830c8447088c112860aa07f022416086a2a07b040c1c982eea07715941f35039822239f281bc08b08ca1cea81ac2cf038e3a52819c059205d40c60ad8142a05f03e414f80b0a05b187432d502b820640a60e680daa04f14dc2a75025886210b46514eb18c1a3ac46e7502385ca37aa7c6cf8d07c14086655815b1921407e19d863ca03b041407b8ca89f3b11747ce83e6a037137c20a4169837a04440b450198eee1e5a80bc04d0261405608681111925404e225848ea02319a43434e7d80ce39f2807c063007140362a2900b8c5a182a376c2c105d61bb413d500988d6157c1f15007839e046c0a74e81836e3a040a14fff8b2a25061b1893b84f20d3249ac2af124b03e405849159c561c7247cc36f05fa0d3246cc8d9147a162c59448d98b1e162451b48498cbe195a40bc5bd0cb51fa649a878b0fd224d43c5878d0da2021c04288d9102e21240cd81270e9224923f4c8490d9e021446c8817010e06647ff891503be1fa2460c3cd0969212646c8817109224ec27b84f509e2230448a88f909aa391a49ac9410116))) (q (q (ReplayFast.packedGroup 6 0x2e740968986973b13d40cb81df130d268627a86110c861e5c367915f025a14144d0478189ea18445ce8af5183e08c43c08bb122bd1e0609689c48be7184457a8c1f012e08c48fb812709660ee421d87810e8e17cc35351f78c22066c5d8c6cb0da238ac32785f506152b9630886cb0da238ac32785f50611282e60a8bb114162b9432191f6a2bf13d48af49d9941e27649038a16a33b13fc8ce521f846208bc5125185825a07748c2521da43a13bc2768bb2a43b2fd42798baaa4372d5c5c58365180d48668969094a42f110c25a52158c5a151c3055213846208bc51452118a1a13fc5ec520fa41e2fd42788a0ca41f13b427a8a06a337024c8cd80390756115c0d084b2a41b0a0c1a9520b963213b458f516b8c1a45aa902d20509da13cc5d652098c1a3eca903c615046215ea902cbb509de2fda5bacd8104d632125b9cb7316ea13bc5c14b7389da13cc5b952038c322f42900c4ed139527c64f784ed13e146ae32684ad09661304093863323561e828d2c35b234a46a287bc60d0cee38ac25684b30982049c87b91b6a3ef13dc8fb474b9c561de4185874b0a9d20d617d812d106a066a8ffc12719d947f6574822b152145ae8db86770be245aa8fdc22b1511419e8339026a3ef1e5c04b86cf0e9247da8fcc09723ef10ec0cd874b87721d2a555cb07012e2aaa8fad1f513f613cc50651f589ee13d45d95087982e470c60749f7a10e13cc27a89f6a10f2ebc27b8a08960b30342798bba93bf078c84349dd93ba2c1427b89de93bb13cc27a89dca3e7126c8f8c06300be12ca8f7c6111fe547b61b28dea9cb317148e18e59205947ae71591c6a2ef45dc14151e98c0615e28f3c2fd06a947961178f4aa2ef150c8bb51e384b615e27e9c16704f20d4a3ccc2fb0f323f4a8f0c50d17a5477e01b8282a3bb078c8c251db81ee02b284bd097060d0ce617e88f906de18ac19c912d065d47661178a2aa3af0bec31285fca3571c0c3c291ab061147562fc8592a3a70a6c0c88380a0cf419c18651d1a19a462a8e7c6071c41473617e90eb8c5a0cca6e7d0eb1b9d472e89688768f0310ec3c0854ea39308c48e3c2fb060d3eb61ad8faca13b0ecc84e50fda1fa193a8e2c3571091470e29c85c50b253fce7f9864ea3830d5c17e836f069d46fe02d80aea37b078c777518586ca46128ddc5a10b3e2ee267ac229060d33a66748cf5030a32b28dcc4a302fa139a8dbc6111f65403617e900ca36b0ec423a84228f8f101402b840c875f0ebc3e351b385f6124c6f251b185fa0dcc1a650eb85f643aa84cc6450a6e167c84c51af819e10a28d6c1e303ba26c22bdc57b0c6546ae2fc8598a353024c6e684ad095e0eac8d3c1350071469604983ab095600e40b981aea347300c5f4850d184d4686214846f08ad26164c289f2a33f03641ba4f13812612b425783ab1e2546762828bc8a3370f6c7e65199822a04e28cbc3cd027212ca8cac61922ad464e0938308a323122406d4fe380563f8a8c7c65d0cad3b267648632a31b1634551518b8c420d9432d514d82e206b27f1c0d708511d967f185e70bd216643b284e09fc71ebc7f18e33229945c63c1836322e146261e7908aa30f073c08d817ea30b19ec67651818a7e46025ebc50d17ad460e871825b0aed46063148572a2ff1e1c8bece2b061915ee2bd87a0a2f714345ea517980460902795cf2b06fd45de10b85588427084c6e751759fbe16f48b9c78322e31f1432d516f847215628b6c6431f7545ae7158308a2d316fc81651678392036a8b2c22906193a060338e809fc719147f151638b4a193a7ddcfdf0b3a3eea4c2c1df13094586307915aa2bf078c0cb515d87ee15da8adc6450b3e14dc7f151598b4a30728abc4c31f652c9e2d2859d164d3ce60758f38887b13dc21e4671837e19c23ddc0e30f75444e0769112a17303ac85c503580d240d2790c0e71e413e760758f9c9f3707147cd4773859e1dca7bec4791ef938a63038e289f07040c7c150ff808e43fa885c0692215427e0e0909ea02703ec809503b88d640ea7a6c0e51e993e660228f989f63169c7d84f6381ca3d8a13dc2cb04f51eae03587aaa263116c8985109808a4422813c59f204d42be08d90aea1131674844478981be1e226fcc65d1bf1218e2d78862a2a313b427988b292531114153892922a202c28aac4250846126c8a9c3ab096545460108282a29b17dc2704fad82ee139c30483529c5b19444344929819e0a0c01b8422906b38b4184474b824e12ca2cbc8290e9624a42cb88350b36206c4528fad12323ec47d58fae9f5b20d4328859b010e022c04284d30a5614bc23d81d708723eac0cc49299f8e20d4308859b011602147d6914f0d4e4534494514f8c86191c484514d8b2e2464328847b10d13eb62cb88350b363ec43a3861111fa191c353494991ba13ec47e474b9052165c3a589190b3620d47d887470b2e18442cd86a70c8625223a5c8290b2e20d4328859b010e022c04284d30a5614bc23d81d703f610e43a586d10332206a498c231053121a6269852a8b2f166c41a8597011602248a68fad1fbe21a42d98930a29b166c322914b8c223eea2cbc6450c22022c0448597011602140448de1052e177435389298e8e10e241ac6110b36022c04488350b6223143228fbb1fbe232a43ecde1052d20d641a86110b3624a43228fbb0116) (ReplayFast.packedGroup 6 0x104c277916d0d4e1ebc13c87831baa0d341b191aa92770bf449d4bd58c6613048014af58b6242821dad18b06ca43321bfc3b506fe3f1c57a8b3b95be13ec5694af5876a0dfc7e3843789fe3c521dac37f1f8e385c21b86450c2210442d183b523be109423b918115ea4814353878319e92bd632284ff15ea13cc353878323863c2a57ac50517410ed621b837f15ea168c7e3835b0c8a184459d91cb0c9e1c241da84fb180e2d6430d9156876b3f1c1da842707660eac259812719da2d3a1dac35b0b620f641da85590452471c5a74b3b8b461914308841116761a9c32787830e1216f48ef8593084e14d42fc83b3075612cc093830b0452155a59dcfe309e613b48ef8427243a2cec01b802307660eac30a82fb235212cc260812720dd2bd62d18fc71c2e0d6c322861108222bd48d283631dda46045ea86a70f5e1e0c6ea91ab19eb4224600cc0109f62f9a5ead1cb09da385c8c085a3082239647854af5a2ee0bf42d1835b0c8a184420886630cae16c4213803707660eac141900d069a0d8c57a86a70f062f5487b908918492f5672c84ff1e150dfe7e391531f8e10dc1bf91771c2e0d6c32286110822168c8fc86a70f062f5442485b1084a109c23b8037230633d48448c1099eb470c8bd8bf097ab1844322864f0e122f5460b8b610c360bec7d983090982049c7f44bd58c8a18443d78e331baa193c38486a70f060d6c2088bd505f633d48435193a32612ca67ac2fb0b620f641da8cf50ab12f565ea8b50a3f310dc7e3837f1fc60d6c8fc88490b62109c01b802309ae46a28fccfc706b647e48e5d1cb240947e6903822b1f8e47e453e52079f8e10dc1bf917723f22fd45a88bc705f60c1c38487a91ba6269a8fcc4ef23f247f62868ba2a3f33f1c8efc35b239545de47c917723be109a8e5cbb1076b18141da517787b216c48bb88f886ff3f1c1bf915395aa2ba4505c50d159d0dfe7e3835b0c8a184420885a314161a9c3d787831baa38cc1bf8b8317262f562de8fdf2356164c13c83630bee0d440b384e086ff104432286110b46282c35387831f8e1ebc6ea8e1706b60dfc5ea915323fa47e48d55153882242248d2836323563bb48c08c1097ab1914308864f0e12198c5ea865705f616c4843c309084e049c1d9915286ff3f1c50586450c22168c327870906b6471c5ea91cb0c8a18442d186a70dee372c13c87af1c66375432787090f060d6c20882fd06fe46941a9830b06c6059c2fd91ab09c22fda5eac6450c221a9c3c184110cc6195c2d8842707660eac87b9087201a2d7a505c5a31f8e0d6c2088af51e960b945058bd523fa47e41bd871b0e321e146ea90892356481483f8c1097ab0b947e38e1717aa469631582fd0be70d6c2f94bd588220d8c1bd8eed0e361c648c087851baa42246088bd5231316f430f865a9e972e0c5c9850d16f5282e7e38fe308220b945058f4b2312049c09b917d06c60b942d18fc706b6104437a87871b960a6c8448279012a0d3418191a523f2481460885b1211547e61b291c516a146262d191891c56471c8e5cb5116c247162868b46a3130b9437a919705361824181809509660f748d24f4b8b463d2c5a88b6109de396459e8b5d20ff16c48c44a0b86b60bf41bf8a0b069a09e46e58e43a2fa1bd2505c36322fa0b94721437f85fa168c1ad8411024e465c1bf834d04f2372c37887750b3217e483f437f85ca168c70b835b08220d8c776918114160dfc38d87190f0a37548448c11235716f42c985ed0cb5282e09382e50b46075c0d8809514160a6a8cbc2e506b61bd438e8dcb053609e404a834d03620d8c0eb837e95eb3f8c20886630cae16c490e8425084e48145b98615019e11dc01b802307660eac2de82e501620bd48d484b3235633642608127051615ea50cc6430c8e3012505c6f70e3e0dea4fcc22b238d268630d91b6932b1da44c3c71b070125b62d48af28f0316a457a45f3869e0d340b88173243110de9128fc70936139c0b38611082217cc4c38aeb132a25b41dc83cd0b6e48a44fc89a10c861e5c3a484370f022f024fcc9f91432190c73d4781a38a1e024ecc8f906de472a4cac5f3244a3f1c24d84e702ce27624c3c3d312db48947e3849b09ce17cc50581670c22104425984ad024e465c4b684d7184d25b69148ac90c861e5c3678749130e065c0ef899523f225b28cbd225093617cc8cb908f184d465e912849b1f8e139c2f98a0b093614148478be897870a341864a0b82ce126c4ecc6110822304c8478a0a8be748947e3849b09ce059c208919715d6481c4ec83b9079a48a49118643178617cc50c522395d6184473d8589176d276657584b3095a48ac26081270c62276450c519787a648947e391b90936139c0b39197159210443088a0b244648a627a84f313f1282e5648a0aa32f126c1ec85b12452465a915c4f5244548a68f9855aa44f13ec5f54bd797ae2fca564c5a70b522b22912d227244a3c04602522797e62f5c60a4aeb8b521694575522589f613fc5f55223896612b409384c10bd5488630c91b6a3370b948b5c2311e950ed61ec84b30b623f8c3038543076a4834214811501b211bc8cd817e8bd745ac2f585f520dd481e2c48c08a3ef01640564bb187b22e762d8855293432f0c27b89a093ff077c0cb49a18be62f0a4c3c50513fd1e0627a86110f02190c3cb86cf1342)) (q (ReplayFast.packedGroup 6 0x2dee1ad877b05fa3d2c3ca8b7b0a1a2b3c2cf86450c1e408a5bdc60f0c8a167c3d78e3315d22f6c5c08493164b13847e9915a95632c948c48b0c8f2b2c5c56a8bf716b208c417285bd0de51dee29b86450c1e3d2c3bd8aa915d22b545678ab10b7a124c8c592250f851dee1728b3916c216f45bd82310de6462c8e246f38a6e167c3e087c50ef61bcc3c2867d204e0a6c2c987950bc52dee2868b0c96c314dc322860f15a72d845ed8ad316492ce658b8b51161645aa580cb9317062dec5808b390c3e46ca5c0c59f0c8a2c9411891f896b32f1c8c48bf696172d441b28bf695a708c417d84930c4e3cdc8e34a6594ca13bc53e4acd8462476228bc0a71702145c5858ad31f8e2b3427685050b1629c256fc2fb0c1e48943a5c4910e952b3627f86430c1e197c7da859b0cee38ac19c8505159a47245a24ad39616145c19c865f1f8e3ed42cd92231432183c33b8adf09f62b4c8f58b4e95bf2b7c5ac91eb846247aa912c2fb0c4e1d828ecd1d9155d48668ce8bfca03311f480c4517814e2bac28b51f988220b94307864f0df20a6c04a8dcb0d4e1dfc8138591077247e482650038ed22f3638d91108a2f145c5c6c0a717033f1c59dd19d17c613ec5fe454f8772153a3cac095077210448fc45179f8e2cec21b8b3b0c1e3f1c90c8b8d05ca13b42828517179a16f42f187950e462e025c6ca190ed21c6c5c0c2e52006487259dc60f1f8e2cec5c08b8d244713b4910c58b150d2e3650c87690e3644440f389af935e269627d89a497032e3427d8b809c6f38dc8e3521d89fe14144cc521989fe2f5a585cfc7161545ce8b992069c6b16f471a92078a6e165271ac7870f0638ac3e28e350611480e2de85949c8708c4721829895d71674575487d85ca21f28fec6470c8a2fe28fcc47b08a14156353853720a9245671c891506111af638186bca32312048c842b980e60ae27dcc1e71f71375e3198dd70cb5477e08f814aa39f0b941718a56a3973974398504d85ca41328e1c2e7144546de02e81aea34f0f1c2a951a18b7a462a8c9d12d22ef0c741a6516d86ea0d3a55dd15115760b9c512515185ca0b8c52c50f78c8619146135087a38e08ac542502d85f61e02805c53f0aad400e0f383809fc719144d04fb7835606bc07b80b09f6714fc8054a198c8a28621bfc37f0e120c1c2fa85f11f6538d62f8865a982b049c0eb81b0980b023c0128bb097d7248c1a64bd582920cb25e8c5390b761652053cfc7014d2c7625686512001029e0538b1592e62c2e5858b1d09f62c52585c50509fe2c2a4b9cb17161a1434592497192e225cc2638b0c92e31324261897097630d3c1a8809112452eb6047809106a12ea606480d1040a416a4e2c1732419248e1818305007123ae17389648f4745442cb47818c2238d2340c4f309da2632283c1ab035e03dc10243b585ca2b721bfc7a91f6d0c568d0845484331ebc7198ddc814f3f1c05342118756108a0f2c61520dd029e81680a70b3a1e02053d02d076a0f4c3d180a7240a08645d68c0717a211f44d784c5180a19143088adf0c9e1a043848bd10f5e242480c85030a0e079c0f28b8d06722d6417d8627027a0c5418b8c15060e0b3c10889230456091210cc61106b60dfc26084b5026e271426084ad0c0a124432387af1c6613ec5d488e711d637746e681670432155a4e2cbeb098a27121bfc6470c220d6c3538783244e0dfc27d8ba908262fb432f90891c922f9a1bfc6470c221a9c33e87830e8e13ec5d4841317da2e0456982e508fa42242f1901908722f9c2dc81d7012a14fc31485570aea3a940d840a78f460dfc1ad85b108aa029c7f184ed0c8e16c4713847b0c220d6c80c84fb176221245f64bb19702079c4d240a7814e02342d8835b120e400a3d1c3d321ee1e8c90291770c8a2ec490191b6976345dc322835b17622ea420986110d4e1d1c23e90190872075c04a916d03612ec632292208f4716c41bf8455210e43dc32286110cee1e8c5d8861917a92ec647380a7011a2ec2843c0a7011a16c42768907210d45de26184c9134945b609385eaa1ef30142768a190c2219dc3d189c51ba62faa816c3d321ed3ffe29c85c51ffe40b287bc3b521ee13fc2ce85a915b525b62ce896ca1ef43dc1da916d0a0a184478085bd0c862e8456684f308fa1a9c33e85e305c629c28b6c37f0b62115404680a70a0a23348435003a006440c75781a11e8143de27f83b49fc7130425684b50c0a18240d08e211d5d2b262ce8ac89e1707dc1cd4bb1a0062ec260ac4910bf6464a5ebc50516f10ed61e983b5182a2ba42d1864517ee0dfc308835b17b6124c7859205176a1a9c32787af08261e0c3848e3309c242240b38c110a7e155c1148e2105f20c1a1dacbd71fc60f4c1da44a58c02129431c43b58b7a43dc5fa83b5170645b432f91772307135c25651778c02129c31c516d89ae12d21dacad505ca455c1da8b50a2af2b541728bc70c3e46941b19153a19a196a84ac36f05fa425287bc58f14f9421e2a990038c0a150c2a091a709653f8e80183d917ae1674321861106b63f8c1ec8f14a01b08ac183500397ae0dfc785859d0c8618441ad8f151fc71a9c3d787831baa38cc8fe85bd0826378c8d5859304f20d8c2fb835102ce377278ac4ef23f93c2e2d8845506b63c540d08f0a9e2b154c8e7855a9e1716c48814cf58c86) (ReplayFast.packedGroup 6 0x353628d86590a323532778c00d0e75390e08681409c6f164413e4e3586663e041974de5a4222f3c2828bf48cf719ec1834dd7a27e455a0b7c16f0356072c0924dbb8c423f926b6c4bd207135a620e844e9aa736bc32c8dc09a7f128c27284e7084605d47024d378c5a2ed43054cf58b5e0a6a132c26518ce43146a84c7d86662f9e08f860a976b0bfc5da4b8d80ba3bc2132c26517192ed61808038923f18546eb426584e209946374907923e241c27d88e69747373401c8135095d114e0558452972748744d3850d133529c628284ff14e12e366ba90c518f91cce0358732959f1c343e1477f8c561dfa08bc1170232182a4e2c61517191f1e31485788eff0c0419745298a5235d41378c7c8ef338dc8c5474b814206b2379c4a309cd185e1a18bd48be7185c5f3452984da09dc63744dd96060b9c51e416982d213040fc80a682d305a405384d3014e0ed633081fb0a5d0cfe20687c70ed507e61e68487096a14ac3288457034614b20b4c58902d107ce0bb84ea82d32ed47e391a3067e0bf40f98fc7176a43dc57591330c1e0d6c26e8fd302d212d41dc90270efe1de43538de509de2b2c8cb8b7682d30d6c5da8aeb03e60cfc17e8fc70c1e13747e985b72266029c093813702d207e40b383b4888f180425643b585fa3f1c87b860f061a419c38487030772193c38d84ad092218048ad85f3159e0d8c1bd83b509de3c520fcc35b035a3fd42964169814e0d6c17e89c5030214a40d1819d1da638841a98d371a1a35b4666912d010e06f40b4806708be03943a58d530d8e44346b041f3976a3f1c8d19133118207cc0538aeb176a0cfc17e8fc70de62e4c899812703f206842238e45093a12a418a44478ca2111a0fcc35b069e0d4c0d6836304f202547218e3515ed07ce5da833f05fa3f1c3798b9322660d0c17e89c5014e07cc0a481f91a46407c17e830f06b60604710920d06a634fc6b48209225a05a411782f51b061b146d082c31ed92e4e8398b1289bb2c6c5848cf516690cfe8998aeb176a42447a590f7067e182417c8a0b095e12b484b812707722e8c833878109de2e4a19fc0a706b644cc5758bb521223d2c87b860f1f8e425c5d18fd323120cfc29684dd096a06c407d829089bb35a40938137061a090c38480370c9e109c26e8dbaa3130d6c0f9916d02ce0674257849122b6086478a5091814e4244243852ca30712741e484aca12342443048e44a1230d6c05381f322da407e0ce88c0976b44cc053865d176a180c17e901e976b44cc5da80a70cba42425dac0a70cba0d6c8c791330b6e111c5da516b935a13bc4cb515b980e08645e251578c3a2f92899c4d3014d3d2e5b78b9b184e0d947a5511f819a0dd284bcb13163641ce2868b349fef2bc41188b2e9fa708c45688add0a1a2bda7a5caf316622dbc8cd8b9a976b029c1ad916d03e62ed2223c447033a14ba5c9cb9315953cde29b85929e2b14345d34acf97162b3c5cf4de59716465c56e46f38de6301a223c4b5088e14aa5fbc13d1a452f6e3168574976b06b432b844b0a612e8e5c58add16ae486c8cd4b93845a29b24b9c62106ca2e4a379c97306b62e2c56e8bcf05ca187c2de8b1b04621bcc32d8363069a09e47fb9206972716f41729152971b187c3108b4c97030d941d7918a96f71cf43a74b618c5238923a0c65d09b241ca245c3650d0645a2241c35b014e16dc8c743398916120c06d40a78672029c5b0874096e726c42638bd296c30ce45c64b5989862d1e264899c96732f2427f8be2961b0bec58689a0964b18348ca4b1792820dea586c4c1161a12ba10cc64509de0862586c1270f010ce62c4833895a71514899433995a60ce47e38b0197ea484460b4ae9879212ca569c58915a5153e3bc8e2b061a0c1c09385f90a9e12ca569cad309fe2b4c19c8adf89f62fb2569cad306723f1c2828bce95a70ce47e38c06959f14345bf4ab18b162a1252cc62d2129282e3048fd892e716b42cf8af28f333adc23f47958e4a1a423c3c2c1223d1dee30d87988e970bd407c810303591d067e385178e822fba19cc517014e0ce47e38bef0672145c0538741a3c23032287c3650b7a474219cc5170672162c54643a7818e1dc428843399f8e14dc2cf86450c1e145c3bd8339074e1e54287850d159e2d1c5868ba30462188417d84ef0cee1d2c6f2450f8a6e19143078b1715aa2f1c5a882310c3e0bec18387070e021dfc2fe902709220ee48c143a78a2e0e9c27cc58b14e50e9e28b8fc70ef60ce421586450a6e1e5428685370b3e19143078181162e2b545e38b510462187c17d85bd12e613e456f87410f0e164c183850f0e0210541d385fc92e7183c56f86768f2b183c5fb8ad315d11dee7e3851706b61dec3ca82fd234a0d8c4b98a0b1e2a1dec7e3835b0a2e1e5417e89731e96145c2de9156941725cc2cf86450c1e1ebc6ea8b590a1a33d45d149738b3e19143078bf717b648145da84930f5e104c7198b248f2b145c7e38a590f2a282c56a47958a2e3f1c30786450b3e14dc3bd879514b225cc11882e50b7a2ce478a859f0c8a183c8f7909908262cf252ccbf716c22ba23cacb7316011dee28b8fc70ef646941b18b7b14b21e545c08ab11726162c5124b938462167c17285bd0de6196c26e85f1212e46aa558caa915620b9486649c586b600cc4e24b818b162a4252cc58b14b1)))) (q (q (q (ReplayFast.packedGroup 6 0x26ea5c9c04d21b926be5c989af13694896316833698fb0cbc19981d318fa05226c8c2811c1d36362d985549aef03f41004cd187b212b213ecd8d1b2235dc13e8cd083db14740f6522380ca03a416080c6a35719540d651a3806e00bc014802106b62faa873d1a304e23b6a81fc06109593c9602f8f25027205f41a74e578b62156a708c1150232139a6e3c563059e3842341c043074610cc873865b81be01ea2f2c6450b3a17943c185932356179c34145e58f8a1a9c2f2865a9b27364c13982691ae9364e6ac826d1aa1362e6e38d8b0abe364a6e3c5630ac2371a679cc9d1932324c64a8ca5194e01a472b81b501da118c72d903e99cf32ac673818519e519266518c99194a11ac10583a10c91481657d9205152e15fc54e521d952e28f41188a28a40f08ac1168b2895f7163c2c4858515252a9e5538afb04562aca553c22f045a2a9a902c58b0b0e30628fcd07901b5468e02091a2a1ab09dc03f4c81808201e2634d0d502c6055c6914c4b9896058c0ab8d1a98973204625485598d2058c42a4c8182b23202634cc6902b231228f5c03d013147860888140a3b3045c09c51d1822205aa8e4c35f035947160eb90c58cc243128d9c4df1919462621f9188a34b136c0bf4edb9db60baa734c2c51cd1468e1388076a33712ec2655197874a118c1f15195807a01e28c4c46f0421456e3308530a2af025c4b746ed841a0a1c3764ac785922b1a89fc151193d1bee04482c1050e1bea89bcd7d062236aa34cc72d0d3144ce02a8241047616cc2a94f4981de3d22895c21d04b5448628381cb0355442e07e8204a1ff11d41d883eea1f73ea41f190f58022005c12250cda2d20b9c86650d19dea1742563d10b22411dee308877a958b2b1450fcacb0b1e287a562ca1f0b0e162c5638ac51c920f4c328908aa1231814273476d8a2205ac361876ca0ab37342564ccd89e21da2031c0631999407e307905494d701d4294474389be34e2377c59d0b4e29aa375c5ab178109fe1ad8351012242842da8e2e84fb16441638467086209fc1448009000e105c13e86ef0e8509fe21882890b220b1c078809d0d221bac13f50118e720062774c0651dd13ee601f810f0306039c7a1c16b203e01e2793c42d225539ee0e284b91c8536c62348f549b1f118c1d283e09a23146c0dd8f20920f02bc011842291a700fc79348b1837a05021c1c38b0706195a441c1c51e8521be07d846f088202bc011842090ab055c686483f9b060c446d7467f81d201ea0f2c1271fd900ae41f81e5110600ac6888db103ca19fc31880d500e2009c1a19095068119fe41f886f0a0a1fc409e8855093619fa437c4c110de20fc06a8071004e141484a889690df20fc4379011107e186417d850520de049c86887f090df01c40378d8e83cb36c468884c1005621bc458812703ca239c06a8071004e3f5c3d08703212a33b444341e591ce20fc260807100de226c3ec81e51fae241c17c87a9066e1c8c7dc48b19a2236c447386150c8620fc2608855093612cc1e683d31162234c27985ab2411241e44382fb1136241c48a4db19a2220fc26b90f49b1f0bf4199424b849620fa688cd111c822152688c027003604e47e3885499d7169c73d4c4382ee18241a7493f89e61da2483c89b06ca221a466cdb10aca36aa41cc17710430d6c1a748058b02234a2bdc2fb100900ae4108855119a00ac30986011fb215ea402c4c9212115ee402883f01aa032c038806d004e006c41c824b02720804264812d03be310c2bd826719d52086015883f098643ec3d087030a0a215446686011fb220844838ced112e18b42c2893e8cff130c87d87a70cfe363c0968d109b1f05940ef8d119fb22082483c12d0495233641f886f110714144414855907e241c28284ff1199092e3f885050fb100ae300883f00e601c403790ff0c5618a4808908f09ae00ac2828d8f127e21541258d111a2500ae30080d70056239c27f88cd084613926c7c07300e2141425e84b9127e21541258d8ea2270c3c1a050ff907e43d64a5850511c140464438505112d244e808807a907f244c41f4d11896e344285cc07300e201bc3168ff10c0e0cda489d12712251f1e29f807300e21f1a489c91300e201cc2bb49138b0e244a85ac22321693f4e2b8825c8ce7082c33991369f6301148894f378b3e3cda7ccc59f240d3abe2d88eae81c7038c87f4f9381c23e627c6c4f31f613dd62d98fd286db0b4c1b64e7980ce39e25e1c1b91f25261e07d8f748f7f019c87a46498aca1efc856428f82ae42e47038793002a00147c64225978619241478225130d2f0e3b486770e3638ac5e18380a21b0bb406d50d389de19da862c4d30a5d425e0828ea6a12304b483750738b3a169c5e04cfd99fa321c0a98d2288ab02340498454a0cf023c04984eaa07318043018124980b0d6c047809101a23d6460250278a820f2c2a9501f8d861a1a6ebc6151bad3fd62b7860a9fe318b42bc4fe589e62c927e9c543046e15527d3c1cd03513e0601c8173176117ce89f85f2945f13cc5174f6d839a45b278acff106f933c66788c5f21a631126cbc3d908ad358e1e5849d0965355e32c8d6299af023c048835299ab194c0d84ccd81263c52379c6f31b2e335c1458d608de71bcc143828d19a91bce66682891aad05d60ba86f29e9b01247a64f4b80663e9a78ac3ab0071) (ReplayFast.packedGroup 6 0x62e0c5905f1096009406880c9040208140eb87cf0fea163c42047f590c61f7c27f87f490c70d7c00e808f099217ac0938fb68f9f212c30688750f9e21cc43684c90c8e4062425c84b117213b445a484b89de13cc478481f8c1a26523fcc63106851fae26984ae8317231c4318ac4805f00942c48932804b062c01280d3006200bc1f745c5811a02443288653057900be922802f0ca63922017c629012200bc047894306a6181c3fc42f586ae335a0c5c0910fd623e43f585c501a60344064808d0122023c45589470c8a212c1b1894f0b9e3d642de8927103e220443382f50c220b9466c8d3b030a062c79548598c1e4262425cd310fd5209e2da8de88fd71fac4728827120a14344a7482781a600bc83385cf0c0218143fcc25b0ae91fae01280d300620fba2e6c6030c0e15ca2e2c59d128d0c662d49022848713d48de4225807a1eea012c243019217342e28319004a0bdc8284025844a00942e280c905de09d413b806501260234041801d012200bc047823b0fd635646af8d351aba332c6aa825d06420c7423183a501be15746848d5b07c606f4165867486330894012862b0b8a194c18c863a8f9707740968cee8633249c048808f0fd60c748f34225804a0c3c2e280d10192024c046802d003a023c419884b10f60c7418c882b0f96184466b835b124e1fe409c81ff10b20bbc41381dd025a32f43218cf319c6062c112487b8c5618ec3298942909734c4012c5c5067600923f5c0c9003a00bc177823b10a5009601280d101a603248fc85c5012600b404783750fd6212c31d9077029e174c43d826f1a1e35fc69c8d7d1b0a157c782487b90b220f4286883a90970094018801d011e194c5d847eb8c5230e22e2c02501a2034c06490e323f20234016801d012200bc0478c7906ae44bc301887b21020e141c385d320b604e43f5823b10a6213442c884b10561f2c3fc85c5025a33a2429c26f04ee09d46a747eb811a0074048802f056a21e412045cd8486214c13a827704de032400e8091005e023c2e687eb23ce249c177823b1a9e0c746ac47eb8486214c13782750b9a034c0688025019247e419e82f714d51736440808f238231e444a8363129e0bec3108edc8b2316cc706427d83c62652121c8fb11fe164412190850c5638943f590e301a6173413e88a38b6230aa13ec02f04ba034c064848f04fa212c451891711860b9c23e8c7e84fb09f449b8c7498570f3c22a494385fa335a13ec0911286024c6c5808d0ac2157c13e4943928615842af8d70928736642b18d72926f158c64748ff91f623fc2c849278122023c17e8e0e91ff032417b90e3210923ee2c88243248a44f22c8c8ff0b22411c2c887eb0122023c47d8c771c1e0e1449b8603210224f247dd0530b231fac2c84879811a02442d988fa8b23249c43c824301a603440468091011e0dd489785d1126e0d5c3019243127a164484083871096416c1368819187e31540c28c5c924f21e4017825b01a20244047887b225d223e61e888f18760a1c61f488f85120a2c632487984861fac44789430122023c1a888790caa249a4a1c243128e191444a8091005e023c49e825f12860d541a88c7711021824303865506b6219c8338555103e168c482822909e23fca447c2430fd631e44478c2b126e228a615c02f0a7e18a48f14943985a158c615488f84861fac624888f126f034c2e9802f04be311c638488f81a6174c4a1888f126e16f41b28c8a9893034c2e79180988f158c2c849279ca243ca47fc0c9004a034406991f90b9e15da47dc359057521ee301914490f3024404783551c5247a2430cc970a9a328a42fc87509fe21ca121c2430fd7032400e876a882b10542bf8933122213fc47b4415922e250c27f88fa84871fac20a88ff003a0244017808f05fa383c12188610ac621ec42f887904ba318243dc8ff0ac600740178243082a160c017825d1056209c1188c6090c300740178091011e0bf4707824311f20324493887b10c208c412e884b05de236e8658c608fd7105447f80d1005a007401785910ac6223c3f5814f1096090446d813d04d231222c8c0d30ba200bc12f809318e602442c88c750abe24da46dc56311b51646635859118e9105620a88ff097a20ec2c588d49873034c867473f830a07aa20ac41518ae034c068802d029e18b419490ce882b157447f8093011e311c62784df08d20e9461c84150e7e3a4c1f14c398126313c0478c4709be023461c843118a2418406980c908562d842474c5798ae34c431480d320f2433a782c1110f5534c6047809123cd32361b28c8298f302440478c6298ef0244047835906a1318e1ab83508f571eac782909e98af34c44974c3d987a318c1468c7691ff023c62b809118f2024c64680d30b9e323c8d984e90b2223fa638cc8f0ac231c2922c0d30b9d490e0488c79012632346478591128e460449b524189ae2302880c3d922023aba4f8c9f109ea13c45c1523fa11e0f3424e831497d70d6491e828117d548f601c817d176145be2d983dd22dd48ee15e80f9015d48e62a182371d5d48de2d983d901563f1c91ad0270629487e322859d241147ee27a8768955328d458f822d15512b8690f91fb15c148ce3978758a46305dc8e04f099e1201f2917c515091d48b63978726889311247d2522b81d63a22914c5a50b4e2e92913c9770462)) (q (ReplayFast.packedGroup 6 0xb341698c9b1942087484681d303a232546488c9302ae31fc64b804104ea3b84645c30f04b531fe1b98e5098f301cc63ac02501b531ce2af8f0907cd31c60758ee88feb07343fa8c94851f31c42b8828e98e300dc404828f897a329211ac2cd195a0b0464e8235051d315e0e9814e90eb00944998ca118ae21d464d4c6d843a44ac43c83bc92670b14169893298af0b041668933993a32b408384731df9094e137856304a51dc68958c9a877b03fc12e876b19220f7c64a81b9004600ec02a805710c231b46518ca907be325407f8c5707f6329422e83a112661cc439a87290ee20ef42158833084e136c28e84bd0a21315e6548c57080931b602b8ca30aba0f7c64a830f080632ac0ac83f9194a12ec40f8e0907c931ae12d80330295319e4468c5b84ea325c64f83211ca122ae0818f1087bf319c62d8ca5110222ac65583df19520ffc64f8f0f1bf62184010801f028e324425d825d201629d2633cc9f01fa319a62dc0fd18b6327c633cf0f192e09cc632cdf51939316e62d888110f21ad262dcc5b110208847e94c5b995a220462d8ca10cb232444558cab097229ea630c5d9195131762ed8c9c910332644408c9d18ba329462fc3f910bd317613688ab19560f7c65483ff19460e842b182c301fa1dac787803b192e21841058f449157100c4558ca898b7327c18e90bb1bf531560e180670622051474a8e9d0dc6004c12b4145801a003c0a241b9836e06e436ecc910652328211ac0cf019a032411a8c37020230f444a8ca8846b08341148571194a157406e80cf008209d403d8fa10d0a1a1c6538c550dba3274143823510c217841d58ca9087e108a62ac1071952315422e8461194a15c46564c55820632540838ca901ba0334020855d011231546528f9d18b60b2c1668ca1195a15a42b78c5d097a324262ec329029e2f9e08e8be698b701943d9873b192206d40dc8c9319420ca48034c55820e32a4020888d0aba1a147368c551932315e2b8887a98ab0834164826704a10a3e0838ca918ae03fc61b81071952040c64a8c5519320a3c6528c5b04b90a3e0818c9501fe30dc0838ca901ba12f41474c5b806e033c1f74c5788b6117465390ff1949315604482c904ce117c3d948db82ae236a628c4bd11b5313e39788731bb6098c6528c498aba0f9a623cc9f1ce2325a61fc101195203fc44a46b7802a005c0a086b704a130f603680ff01b530ee64d8c39853a0bc2616c08905963a52615c45f20392b161d6900e94d7327c49bc321192124ce1f1855d0ac63264495c08104b9245e2e88cac920b32448578c9291ff158c1f148fb8bba327247bc0fd203a30dc13888d580822232461c21d042a0ad4461835d11aa23961c28c9e91b7053c64848d5843a087c1a648c788c232b2461c21d042a44ec15a4221842a325c1108080917f326c64b8c9d056a0a1c45f42218442087464d822901fe327415a828707ea155c43088bf84e6289a45cc393193d22d62ee8cac9157220444ac5e119392236075807a9103327c07e8df490f7176465643df87be11ec260840500ae37ea43cc321193d21d68958873863a327a436cc9b10cf0d2464948158ac22054431c003001e397a42fc5e11951214e64890211cc521368228c9a909709c464b484583660532420c2690d42325a41ec2a9171920de6a58c5f02b6340a145c83705160a1c65a483799620a246844833906633fc2198ca8906710d42168ca690570e84804481f836e12ec0a1481981be3b1a40ac2d104de1a6a406c1bd1c0e1b1c36c81411ede05aa404c47907dd1fd623687b28fc300541f047df8fbe09bc1348c668fbf354413a8c6e8fb7351486447d38fa635041378c588fa709d41348c5a8f9f1f3c42988da8f9f09cc13a826918d908662d082188bd71914592441589e64062069c47d0a4100be0498091011e0d5430484ea804b009401780d285eb07740c5c7970d9e065a017c02f004a16143e982f503161f3c82f8415005a007409c87df0bd61fd409682470fc21f6a3fac247101117ae20a87cf0bd51f7e40687df0fcb04b42f54415811a023c40a84150fea13c427a87e519812056046808f2356417c615884b10070f4c80090688feb0234016801d011e04e420a84f109ea339c3f2d05f09a623c220ac81920fe200c277905f10190bd63e980250b1200bc3f2892b082a0bd42f54415811a023c093812d0352205217ad05f082a023404784f109de205417a91ab079a11523e9c0250b1200b400e818b02721f4c3f284c711a91f4e2608fe88f9f166c615904a831700bc1ad905a805f00bc01285890b1e228c422402f804a034c06880c9005e07fc0c5812706b6331220ad07500490bd60128589117d062e012905f03161f3c20a802508260bd23e7c7cf0049062e82f802503161f3e2c7883c831700940c584158b1e20da0c5c647005e0094277818b05eb163c426418b8b4200940eb858f0316207c419418b804a18342ed86a70f021e0c8ea402f805e07ec0c5801d005a04e4123c4d31fd1062e01781fb20be00942c4904b0fca205447b906d025a191c3c082f905e9034e2c7882a805f062c06880c9040a08041af905f004a034c0468091011e0bd463c91c105f2180c303836307120ad443c8cc50452173c0178415024e15d412387cf0616217a3e7c6150e021c2438287a906263f5c3e984c91119) (ReplayFast.packedGroup 6 0x40ec2ae891682db12f40b6422188023ccc651416d802632a40b68c9501de11740408c9900d206cc1108ca103a2324c043825507ca3a5474983e687cb020464c80d905a2173c65642558102158c64c4221802632a40b68c9508ba03bc0408c99059e158c62a416d802632a422e8081193222040e481cd186e324c65080eb097a1eb20a1c6bb0ebe132a009c0811932004c61b86e5193a21040098c3707be32543b98cab07ca1aec0b68c91028605640408c99103e088412a416d8dca32740098c370dd2020464c81d30d42328464b82cf041605b412847738026100c61b46e98dd20f9639c8013186e020464c840307f20ffc6558ca51946158c25b83e48dcb004c61b83df192a020464c81b304da0b0c07683f9194a158c23490fa82db158c0a1c3f91949004e0408c9904de05b40738c95039607240e68c9119263284188801302861dcc70380070d1601f2009c0811932004c0b680e7192a072c64881cd194220543728ca4902b0c441378563097a371c00b8e9082db004c0408c9904de06cc0b68ca50ac643ec1678ca10f7e082411047bf839a074c64a815719211ee60408c9904de1ee20b6c16d194e022c0408c9904de004c1fb8cab0fea1ee603f86850d121ac481a8ca103a607446488c9309724054458416d81023264137801307ee0fc43fa8ca300fe010c34286870d821ca434682c902da326a346c7f50102326403481b31ce6021c64981cf03a21a32399c26f05a220520b6c3f1194646d470b842b02da085c43083c082db136c0d9828302f6324c273816d0c12044485881d31921004e0408c9904de02f42348ca500261a1403f86e587ee1fd2346c853194109561888ca0802739b436086b1018a020464c868d0aba094412a80130dca32441888ca1039a32543c9871589720fdc65546e5836603640e78c9308ca329c1d8869f9eb610a2346c465051f43fc653428781da03a4122cc9507be30da110c1b303a607446489015222d050e0e581c9192239bc64940d1839a074c0e88c950d1a3242040c08118d6327a040c92b1922050c6568081186e034437287bf051d020662d8221194a020412282868443316c0a18cad0442323a143cc5b061e0f7c64a8143195a324404083bd193a03b4399821f90e63282040c0cd010103460a18cad192224ac0d98c370dca0a3c07380d11956330481882099c0e1a2c03f41439922087c12d81431fa60c3c6528245186e055c64a8c9f0392073480a8ca10412220a122cc9107be0ef464a8c9d02b232ac201885e843f0334010876b043e30dc648815701a20914655427b81d6117c77442098d661aec74b87390d3e082410a821d192e326c13d8285050e40f464e469f84ba3f4c2ae8ca506db11a4632428f992a073465081c91926087c12d8143061e32b4737846d05a61ae434f871501d20db210fcc95039a072410f821d06a9034661b892b01ce055c3dc8cad0286085464b804100ee1a1435880d103660744147901502811ee661b81570f72332c0208c9718fe0342665c15712561efc07381b3199601dc006904099971b94032892b0366039c3df8ee11ce6324c16981d11941330625c8caa991f0ef462e4c5b819a42f2495c92b1922033462d8c370ed6008443c825a98b724ac62d8c9092573304187892b186e323c3728157195a32540ed81c9042a1e4480a8fd30aba329444184bd08d2331635d873907cd3306066825b004208543b581db186d24ae495825902760ef464e8273192e0154120853f22660ffc42f492b819a24aa65ec2f31939323e61b80cd04ea09dc64b8c9f193a3944190831d192203446fa8c94828709747e98ca504b60c3c2ae81b308d221e464884bd18ca38240a14245986e06cc10a8c970082076c1228ca1039a074c0e88c951922405407384b900ee39840a04245843a087c1b18245192a07241aa4245843a326c1658c37042a076c0448c97008201940d980e71ce611a476c8ca483b709d464b41a9995603343fa8c3707be32543b581590042324464f81a919320c8412d41a999561fd461b83df192a056464881cf1926021c0d480cd0ed6015464b805703660b3c105886104d2323c12281db139e402c4e84c8f8fea30dc066876b004603642ae856307de32923faccab2042058c0e58c948dcb1fd464a81cb20421b9464f47f582c6327c65586e58f721b9464c87f5192231ae1908c6a8f7311ac2308ca507ee32a2372c56104de0b440d986e51922072c64a80e710291b9616881b302ae32540e481cd19263284043831104aa1ee437280e90e260db61b68c9c8feb055c64a87f5193d319625e83e68feb03342ed8c648f7f0c3c066825b2256085464d8c9701120b343df87f5010230da3dfc30f04b60084066876b01a11cce0d982d308d612f43df8e810112004464d83e90aba4112346c335192503460688ea11959075661b8ca106f20b140738e51192e439c1428287225a326a068cc5d186e039c0ea8c9308da323c65081b301aa0344032868d04ea325c64f82151ca21ccc3c8830f06460c6c652856b0c16048c5628ca31d12410c77886848d1b11b4346830f1ca2325c3d9c7b3196b44ac0448c9a8d1b328407381b30d1a1c541b6473381ce06cc06684bd08d21ccc16282cb193a326c658c29d05e507560eb813b02ce075234fc111010e06cc34f4c8f81b2033406a8c370176))) (q (q (ReplayFast.packedGroup 6 0xe141ba40bd818630dc05e828f0aba087c143826b10c61a6a399c31f08cd030e1478027005a004c1f680c28e2b096c64c40bd817a30dc22c8027005a004c061cc3f01b502f622c82831922009c0168013018602f40ab8c951856036a061c467061e00cc12d826f193102f606180bd00fd030e06186b988be32a2061c10b01860a0c64886850d621c540a0428f806a0fbc233830f0506324410f810b0066116423a847108f2097c6538ca9195a32640e2808b048a1ae41478e7c8dcb055c64a428f99220a3c3998c368d7311c46548245050632440338459038a087c23a8ca701161cec3428467027a12e465583f307f6328c7448c3688cf119c2388ca90a3f11e443d446785061b94703868b0ee630dc35c8c9908ce327428f902107e61b9e7cb8ca28a3f0a1c86a44678066004c233851e8d731dcc61b86e51c0e1a2c35c8e5b043e1cac3738c9d017a147a3b9c3f91952178464e851f0492231a373c21f04de1b9c03d472b84d60934373c007049d1b961418c9100261b9406181b7037a3254649812102461b9c80e8c788dcf147c64e803507de159c45a46e58dca32841418c910216009c016813f051e30dc810815707ee3254654902b11291b961418c910216070c09f828f186e40841fb8ca908be147c44a428f87be0fec1478c948a3f0a0c648821f0216009c016801301b630f406e8103186e32540ab81b7027e39e470380030d1601e2233c4611fa632b218fc03319150a0e016802700260a0c06d831f192a40743728cad115623ea18fc6e5195a11b408d8c93036a147c64c80690236324c043821f005a009c009828301b6037406386c7063e329c08580350d3d0c7e3728cad08ce00b401380130506036c06e851f1932046c649821f02160c7a372c2830b9d0c7e03480870382031c363909e85070c7c1418ca10a3e326408d811f048a174c654846f09d61b946498245195211bc65384df08e232b42bb8c99048a32a42388ca50aca2a02372c26d193a3ddc64f431f850632843728c9f063e2112372c459019e0a0c650851f193201a408d8c93010e087c06386a31d2a1b1c72d8e930dce32b43728475194a15943958017215a09b464e88e505ed1cae22c83e28dcb046c6498087043e116428f8c9900d2031c363810b0dc91b9e08584770dcb427c653467f802609b41378c9d187a30da2e9c027005a004c06e824506ab036c2398ca88507046c1b1811d00660d5485882828a3f21e4373432b995240740838101192a327461b815721a9087e33f803304b619fc1958cad05a6087a195c67f021600cc2e9847908ee329465386e504be0c3c1958c91097a220c7048d8e865700cc33f86e504be046c08f832b0652328485a851e8dcb174c23c8ca508ee329c1d2867f018a042c01a801f004e00b42ae83e30e621b0c491909f0dca048c64946e99f3632422e9c02d004e19fc01a801f0066248c2e9825d0dcb15a47fa45d3806a19fc085811f0946048c64884291926329c2e9855d0ae21eac652468da16244b41aa467f99320b4465685cf19320b446568477194e11e465283a50592326c1678ca1018a042c1a48c93213e1b1474988fe8b9307140e0890488c3118423584671952329465380930f39147e1658c9a877b070c3448067048a30b464d86850e5e04ec00680150e760b3c1628c99193a0ef461b90450aba15c43c78ca4877b08741de912a87cb070c033824502ae002428f86850d121cbc358813f001a00541f28cad1db2329422e878f185a1574426451f848a01e2004c1c300ce09140018009000a010409f8c970d7639fc3c887390aba1e3c6528571195a0f9623082d31d2909560098148849b09ac33f424988f2004c0128c3c835303fc767416d81ce051e0b1807881a3051c64f40bf859a38da040cc3d1939004e0098ca908be004c65481b3049232541268c37010232840e981d11922405428e80bf01a232ac25c8143028103461268c3702da0fec65240bf82da32940ac82548103004c654824501a2093461b80bf049232540b68ca50102326403481b3059e031c36c851d07ca07bc1fd81a887cb03341bb837905ee3272147c159195502fe0098ca9048a05b465280811932021c05f8c93039e07446488ca118aa12e412ac3fb195509361248c95002632a41228081193209340438003001a324c0e781d1192232840ab91411f0d09361248c95002632a412280d1010232640d98c2f186209bc34d82cf0586147465081d303a21efc6488c93202a01fc34586d9101a07bc0c385df1bd509260098ca9048a03440408c99036622040e481cd186e324c6508087059e1a6c1358c9f1bee3272122c0eb01de0912068c55d02da32940098ca901a230dc1ef8c9507ea0fec6518cab0a3e09540b68ca521fe004c6548081193201a40d98ca710660e8c23f87510e9a1cac39d8f2705920b0c64b8c9b193a082610b829d05050346147808119320b3c126824919421efc10480d0851f15740408c99051e32ac3fa826f0f72000c346428f82da32940408c9903660fcc651826f00863ba412ac08b051d05b60408c9902da32440e98ca1059e004c65481cb192a03bc12a8c3708ba17242b283e519591726137866687cb03642e44255802632a422e816d1922073c64980870366020464c80690396325407781d319420b3c74a8e9301b2088465584b707ce) (ReplayFast.packedGroup 6 0x9bc13a82491932325c64f8efd1ca20854191832108b20c6c0d48ac519460fb46528f8f050637dc64a40bf817e32b40128013029e06e464c414f859a02fc6568025010230dc00b80131dfa11641298ca50b9a0914654846f10ea329c0ea8e51192e0b440a781a883ab020461b83a520121cd4389808b061e0cd433680e70352325419481d51d7109160408c37004a005c12282d1192e394410a862d158a328c1b580430e721a3c4464253804a004c12942cd804a020461b8013059a326418f8791192e03441688ca50f3a095c65440d1810230dc00b80e70352034464a43279c960972168c081186e010422c8017002601ec342872f07ce31945358c50859b02fc6568025002606e606d82d1004a020461b801308b206e43338ca504a71e7463041b9810230dc0a281a8817f00940408c37002602f465480db048a116423c8477194a329c779808b0e6e3a4c39c8e5b0d1e06e41248fa10082325c3c880bf193109260408c3704de09d464c8791192d06e60098025017a32a40408c3708ee329c23c8ca51de61ce434787371cb63a4c0458459048a02fc64c856f0372319c03c8c91193e37dc37241b9810230dc00b8005008601046518c971ca20854562830f064e1ba205fc081186e005c009826f206a094c03f8ca1061e236c1ba83891929020605f855d187e020205fcc3f017e32940dc8c990ac602060408cad004a01b40098249193a17841aa4249817e32940408cad004a0f7c64a806d002602f41f28ca9194e091422e83a507c61474749875108fe409402bc0570ed506e60408cad004a01b4009825d187e036c2398ca91186178465e40bf810232b41248c5f1939020605f855f0102329205fc0810bb232a41ff80bf193206e464b82690c9106e62ec8ca90102329423583ff19460e841f187371cb602fc64c81010bb632746588c9b108239da05fc3e90fd20204652846b0bb232a41ff8ca307420f8c39c810100d60f7c64a904519360b3413081b90d4a0a1c64e879104ba02fc7ba82f287d302042dc802500da005c2bb83e900aa085401c85450ae618b472843e98b7202042bb85d919520ffc80580bf18da317205fc5d919520ffc4308c97010232942358ca307420f8c3988e97020200940098c9b117e083477e846f194e0bcc14280be810302042388c608103009400985db01010f9623b8c3c86d711747984335838a071c36e42578a3e095c0099092863f004c12b8efc8507055c535425784c2040c64a81071952095664f830f06420c7464883e51941088613582c3050e005c00986890dc601fc3959021061e053a10fcc910386214a0eaced7194106a60d48c91004a0a1c64e82451952004c3ce8ca501ce325406e81d5040a12f43ec8dd883ab0a1c64e80e7117232520d4c0e7192a0a1c64e82451952004c81088b91d35051600b8254824b06ec81b40c388d232941fb8c95186e055c655851b12bd02f60838ea6802f02f465284690066030c64c8c8b0186326409282831922071405e8ca5097a005c649821f0216051474e80890692326a0a2c033035104960618c99006604940a281a983aa157412e4145994202f4652810b0506324409281c5097a087c74e8221195a1964474412581860c7c64c40c385063244092831101863282092c0bd194a06a46568565050632440e284bd043e042c0ea81451d39030e0928c9d00260c3c0618c9e8353049464e82831922071405e8ca5097a005c649821f0216004c2e982211d3a06a41888c9519420e24081817303fd088600b8c93006a022c12b8ca68353049464e85d3050632440e280bd194a12f410f810b1cfa3a740ab913f062230dc0d48ca0824b0a0c64881c5017a329425e8067043e042c1438125186e0f7c64a83351cfa1a940ac8739044232aa19ac0891936005c64980bd194a0a0c648810b06923284188888306571c441b54125850e0a0c64881c5017a329425e821f04d6158c092425788ee05f421441259f5243d41f44017817a32941418c9100ce087c04381bd002e327409282870aba11a4352873918c9005e00b8cad0506324404380bd194a087c013802d0026174c12b80db187a040c0838c37192a32a40ab845d1ad9095e00b8cad050632440de8087017a3294033821f08b211dc3528ca70e720caa092c017195a0a0c64881bd010e02f46528067043e327414382570d4a1ce40928477194e0cae1d284bd07c104960098017195a00b4013812484af005c6568027005a004c22c8125a14e036a00bc0bd194a049464c8565050632440858027005a004c00b80dd048a036c654846f0f56329a00bcc5d050632440928c99002e327c1888ca10656004c0614017817a32942358283192206f410f808700ce1a9439c86a31cb6049464c856504ae005c1f1432b817a32942358125193215941418c91037a021c10f810b061e3b7c0eac0bd194a0a0c648810b004e00b400980dd048a036c654846f1f36329a092c03304ba00cc092887304b504960b380bd194a0a0c6488027005a004c09285d308ce116422e80db195240741958107020232543428c9d186e1ac419a8157061e0752233c283017a059c09285d3192206f40438ca500ce087c08580c71c0e0c7c4414125a07217342b9860502490a3e2388ca8817b0a0c64881c50506324423387331932327c1888ca1061e004c05e8c9d0187)) (q (ReplayFast.packedGroup 6 0x3dc143c059015d059609681650d7a33b2141c82b08d619d2137c59f203d095e3088dea84ab077479d425389ee193a127c361035509368969224849300d40118138848b2b9c23e8aca846b121c22b42219a4233ec0a98c84843f2f2c2828bf083b707246bb41d599fa07546708161189907560ad8155188906e6330835f1fb906a68578330829f31a441b414585263c7418341098b3a2f42068c6010e1d031670189f88187044479f40bf8b6a029a040c5b508a501ee30385ff065d005e22f81c70e75004e1af839a801f07447d3400981de3d9a002c009061e005c64c81451922001405f8e51192e08d43b84009828a32440408c37001e32540ab8005017e03740048c9d05820b1464d8ca121aa0d243428ef71925002600b8c99000a051464880bf001232840098c9b046a311a009c0091942005c64c8013028a32440408c37001e32540ab80bf01ba08741a48c931dc200ec0208c97053a08ea004c0bf020e32a400b8c99002605146488081186e003c64a8157000a031406080dd05a6002465680770d0a0ef48774017993e05146488081186e003c64a8157017e037400b8c97008200141678ca1058632741c282c91936004c19d830f1dc2219a00bc005059e32841618c9d070a0b2461d4013800a020461b801319320b0c16782c904ce32746508c9b192e327c1c28c388027003c64a8005017e03240408c370026034465089331952095400b400f800a02fc0818c9d058a32841608c9b058e32b41618c99018a0514648800f194a01ec34284bd189d01ee05f8103193a00141628ca10586326447b8c46801f00141628ca10582326c1638cad058632644398dda800b02fc002800f1856030a007c07b193a020461b826b001e3262061c005010201ec05f8109028a324424680c2801f01ec64e8005010230dc007884a80f7001405f81070d71003e10a8081186e097400782771939003e05f8013020e11846548cad08ba15c46524005801e01ec64c800501a321cc00b400580f6326400781451922020461b800502ae327c64a831d1e5900160a28c91000a094c00781b9029e327405f81a920390016007807b193206e40a28c91017e03740408c3700ca39cc00280411cf2325c1878e5080f702fc0a28c91010230dc03d8157192a4074081889480f7075464e800f037201ec05f8145192206dc64a85e1203901ee03d80d1017d075603d800f029e06e6044808710d9053e0a28c91017e040c64a81b701a303740408c3700ca1cec342807e80f702fc06780c90cfd003e0a28c91017e03740408c371942070c0078c9d020632540ab807b03aa326203dc1451922020461b80bf001e32740818c95029e394464b87b3002f020461b8e5103b5003e05f80dd010230dc0328145192232840e1800f1d2a1b8c39d8685002e3264188872a802f053c0408c37002e01047288c96802f053c0a28c911942070c0408c3700ca02fc06e800f0e761a14728807b192d003e0a78ca1028a324405f80cb002e02240458003001e326c65381b9192e085c0318ca3043e03443428e6d0442394464c42218622093a10fc081186e09ac38a40d1817e03740408c37002e004c12b8077203a03420dcc14f028a32446508081186e09c40dc8c99062220b20dcccb5029f32840dc814f193101ee0408c3704e202fc06e807a829f053c0068003061e051464881c3017e03740408c37043e32740818c9502ae410403c421f829e003418781451922070c05f8081186e178480e8c9502ae0cac09f414f861e051464881c3017e03740408c3700ca1cec3428221029e087c3738c9c844302fc06e8081186e0194654901d020e32545e18c9c843f051464881c3010230dc05f80dd0196032400b814f193a327c18d8323043e325c02082711dd1087e10a8ac4829f02fc0408c370206053a0dcc145192232840e180bf01ba020461b81b903ab09bc87841b9861e05146488ca1038602fc06e8081186e40840ab8c95203a040c64e826b0372328c1f98ca503aa000c0078f6b049906e602182571dd21a140078e6d049d02fe2e48221193602441248245194a01cc05f81b919320b0c0408c37050e0194009821f1d2a022c653847501b5088612480bf037232641618081186e0a1c03280891d2a087e0408c37017e06e464c826b043e32a434482571946091465283f30441095e021888c843f09146528073043d094e0db8c948493091465280730026117c2328ca91d06329a122c5c9017e06e464c82c3010230dc1358287048a15742348666848b02fc0dc8c99010230dc2b187e90f690756032873b1d2a3ba47a386850dc6001c03f813d049d06e60388013037232a47418ca7048a07546524245837232a4038821f802611c463a41d5837232a403880bf010230dc009802501b611cc656855f058e17243db41b9817e06a616a8894817f02fc64e414f84aa3252068c8db192902fe0408c37002e004c01280bf0aba09240a78c99063e1e440688c97008206a4652855f195a01ec23b8685194e1cbc6c78c9f097a24dc62841a9810230dc12b828e829f02fc01280130ac2158c65682b9194902fe0408c37017e01c464c826f108e327c05f8ecf010230dc0388c9904de01cc652806f0352324400b8013194242e4167821f0386199c878845d11b6327c6548c9507263a6a05fc025010230dc00b8013017e) (ReplayFast.packedGroup 6 0x1b400d802905e608ec13242ef80e201b415587de80df0bbc2c687fd01aa07ec037806d06821f44269814e8b1b16341a085f30f8e0354038806d0fa623e415087ce8fa7383406a47c78036009c0c081390052091c120458d8b1a17cc014801b01aa1644120458d83020bbc2c687d1030201bc0368027003604e426981d48b1b226c036807101aa01bc013801b065a0e2409c8cf10fda163412387e28de7032c17987ce8be701c403680cb05e63cf43e742efa226134c2c787ed01aa006c037806d03aa009c0a781fb02710a2e44786f302b60a2a06ac029003603543fc807100da032c177823b0f9d092e71284d52209035e038806d0fa50356038806d0ff2032c17b80d70be61f5403782e704960d0c06a87db126e312a06ac0d50196081441781fe84971fe4038806d01960bdc85f87ce81af092c4538b610fce035c2bf87e281af00ac3f887d50ff2235c17380cb05ee229c3e387e701ae1f6246bcf790be522b61ad90f8912311741f047f980561fe444884d9109d229e1a185f2912322440398071224e15da448c8471122225e2bf8842912301cc036907c910f36242b18dc48ff31fe42f9486b8c8e434a41fc361015616d415f482f86c216cc8c746d5897a346a06bc0d700e601bc2df85d1115917ce039806d0056134c205882f0be61fb41e987e30b021f9c2f9802b0fb2134c038806f0fe21b548e687d0900b06ec0f545f3905e1f54037806d0be6252c30a8c69100a224436a88e0900b01c4037832d239a0d8c1d789388dab1f5406a830f06ca0dd445345f380de01b42f9814f0c2b134c01545f381aa032c038806f040a134c2f9830f06ea185441f8d228c2b03542f9830f06ea1f54263806f00da239c646836502b6347a2f9c0d5019607fc037806d040a134c0ea819d034a049c2f9886b112e18548b682f920de131c44345f381aa032c037820509a6075c038832d0daa0d8c25691cd07a617cc51d84c7100a235a51dceb50fa9229e03788a71a3e12ec6d748a780e601c403788a6926f135401548ad9a3a369c25d8da8914f44dc69348a184820992417cdf900551f563ea80cb00e201b441782f70a51226e038806d04c91f56456802b0faa226c1a145698ad234a244dc0d700e601c45b084d9114217442df8dc90ac636523eac7d5126e229a3eac89b098e1f5249bcb611142161c417474b83ee1d2a499c061236d24c624d8dd092570d2c30549178b620f64881490587a6135c58e86388e1f180426b870e91ff2b8455448fb811e459a47bc085011632fa472ccc5028122d628e88b48bcb16f42f248c786b20d32415c6191055027622d843108fe3adc04e479189a612d22b5cdcd096515a625e84b91b85128625184a1007108563c888c7042a15ac2b491328ad715ac72880550f22085489e82408ad71e4446382150ad644ca46dc5b50469234e51482e514b9231e02a821507a60902461c477084522fe0438ee4917312e438548b588b603bc0928f289163190c8f7422d959a28fc116822f155d0f0e1e18d68912b38243854883807e039c0ae807691030bc46cf487b81120b0474a45718ae615c243cd15f09ea3f6a1d7c3af22d121d625b84b91a4d21ce7e4842304924552436c4772149219e2d387ae90c7127c09c486199a21814757448b89160df242fc2e723c92106072884090a716743c0484d9eea469a425c0e90dd9211606f8ce4908310c422d86de906f02a409c48338b4a16744dc42cb859e0b2c6b7482d823a315a415c61b0c2a2d3a413c9c50c4e2dc240fcde5180d20565d68e2e8e2706d438943e9836a0fa218fc043063d20361af8f0a8feb167490147bf8112488a3dcc0e921a91dce019877282d3152c0b441f989a607e23dbc45d1ea91ed60e58e9a8f67037c8ca465b807a196a3d6c1551cf500c625b8db0803b00c400e45f38c6217ca147c1a3051d0a4e0ce82928f573c0c2bc444981f611223b2c6470ec91e761ad8f808b3f167c8b9437f8c220dfa3c7c5a920991dce00f8d3e8ee316b4498401d803a30122f9c6150be51cfe2798fd08e6f0bfc90a4395872a390a399c60d0c222c6a395c0f722491c5602f8e3c8e27038439f4711827201847fe470b837a4782374c465085a14748988b7b0f611b9e2998651089d1b9614491ea8dbb01bc04781cf1bb11b5630091428d7b135435cc65d0a55034e27980d28d47209c053469b85ce26522e4cb33162217242828b208d3310447e4467f82ce3f1233ac6f7053519b620783a90819199e26b8e468c93096411345c98b922cc432485c91c4a2cc2324c6291476161c59645d39ffa46247e445cd8b6a3efa2e4c58f147516ee2638bf68ae716f42df8c228ae330942dd8c2687bf025c27b8de105350a2e1ef828b196515be08182048acb04f418b455d827a0592193c327066515166a38d0f02ae31ba0e8c1d106e9147e1738f06841f083c563448b8e160c4a233c6430915118602483bb0d32026a141c06b0505114e0db81ea87d305747dc43e5879e395a1efc0950516341c1468d14877b039401e8fa31de502ce07b80b286ab19847da43358b7a3e62195c4690a3612dc1f0923309950c8e13a854d00fa43941df432188de108218fcd111d3e05b218ec15f1e921b5480b42d3821e234a168c46520350b360d6805903550b2602f805b035d0a7608a817e852704540e4817e851f))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c4fe4ab3955613045e88213136204b45044aab96b613d44f549d198562fdc4e7c9a10982301481644398b12163c21c843d939e13dc53344398af6162449c8aeb08f618343cb8749087a17245838aab0872104c4398b18887b2744269860d0af6162457589390b1e11ec0378ab3205a049c21e8790956718345598b6716920ee47fe850d16a527462bd858912722bac03789d0887b0ee421e49d190e627444d08b390a2d27465b38b5b09fe2d4a2bdc9d117ce15ea1f6c64307d927462bd8487199201bc318893911b2163c2c489cf14ce292c53a8a9909ee2c34286849b14fd20ae5a484c712f91c4608a87108af71ea4037882b21060fac03785850b1e293454589d10af6258a3d4c5890b1e1ea45b14b3989862ce25b1c06f16c60f342c4858f183e2f445444c1f80de20ac2c4921f18122f7e60f850517bd2d8e2c48c2f17ed17ae5ad8b630bd62d22617c58913ee33240378939134230ae5b38b5b0a0a2d22602c12711812fde58f8beb961e14145954be78b66200a5edc4f509e22fba5e8c4ed09ea280c4f089eb17973fb40938212906f0f342da8e451182391c24e849f106e0c52439cfc908de21ca562d0ff15892f0e1e68456977b04e401c83c500352cf68ce85168fab05cc01c417986b200d400f87d502f2036a598cbd31ba626c22c0c5811339087e10f84ff22f526462798990932713242798992881746d48c4840a84772cc411d49e593ca13d427b8b3c976b07d42984b4ba36a426a59fc05f007127964f284f313d11ea63d48a889273190c322918d12711e764e884f714d11bce30c861b16950e2e1b081730f3a06bc70781ab0142149c1c590ab0de5154e1ec8552906b059c41a41d1869a07441a941b9868206e221eca27152a273c21e8a6695672acc5b189eb167e10f6322843c976307ec0534b4f87961f9a588cb1121812cce02d805f03610fae2c783ea922f08a442645538b62245c72b81350aa5248e3308de6864f16742d38bbc80df01bc19389231006091c1e984d320d21944570c49d1e5e123675d8533091a3ab2491c06f064e2b842d9824707a6402c752892295c33b040374a9f96663682491c53f0c5a430447dc8fb0ae9239e87986510a6121362ab86050959211e2d9884c87d7161451c432787d6163c423407b973a245c2ff86070c0a0c9c089814903a601ea423c585153e2a2c2828a7687db191455143eb80de18b429f83d30aae2d3c03789230a7e0f4c316840907da0fac2e7857487d701bc1e9892308120fac29f85571d8216cc32a862d004a09648968847003e239c30491b115c12e8e2c7895c969f01543b582151d4615d2599c277190d239e01288e6924701bc841806f166614fc83f848f1d46248c89e83f707e2155c7528fe8966711c4239913c9663007c1ee8b2d8aa62cb246bc113022a235a2a9d027004a154c30285ff11cd01ee2a1825d00f52cb6012855b0aaa2c861ee8810963b0f648008cd095572aac4f04b11842a102a49fc3c50fcd16ae2d5893e95f744b48e0817b2129093617e836f238223e48c3824c95c33884053893095a7126c305484785de211a566c3d5081e014c25a437386e6036a563c0a906292b1673384088fa72abc3e948779a42055c642468d85fa21dc0d4868c955f40fc25748e78e2a12ca037c58900dd0f7e1ea8fcc822f16bc1ef406f95f6163c53a858f00de2a6408b850d14fd045e473862d09a6390438881152122045a037c63100de4812554c5a710d501be2c78a9911ce01bc48fc4d3076901be2c78a5b12c229d426382fd0c5a18c41a1806f06c606a441048e7923e239a19bd0af066d22b61b188ac923f163c53a858f0a0a2a6220ac5a708291ea62618a7480df3f5c3d4872300de247a535c2c5002d28ee1b18279118d252e32187bc9273190c3228c1e926f2c9453a433382260cca491c62d0aea3fc447dc3ed0b9d239e2c78a8891c319840fd801291af1a3419b48a7a30e0cda35fc6bf09c115760ef84c50ab92286708871090ab21544508d4302b63402450c85518b1214e80391208ad70bec429401b803615aa44dc01b11f51c5600d8714909b006c426489780362b4a447c01b1589018e00d8062817b006c05e4879803640a2427c01b17d5211e00d8d369087006c91e481180363f2a3fec01b20a91fe600d910c8fe3006c84b479d80361e723f6c01b1ead1f9e00d8ba28673006c19c47e380362ed23edc01b23211f6600d89228fab006c5d847d380363c4a3e8c01b23511f1e00d9134878f006c1e346f38036423230ac01b1dfd17ce00d8eea8b1b006c7e140db8036036a250c01b1bb100e600d803885df006c6e641f382ce21e206bc1e321bd03560ee838080e70d6c62181f280df176c1bd406d80363eb47ec8281094100ae14781a302720464722402984b22f6a013cbe70291006e036861501aa197c31c86290c0200ac0148027003612bc09c81fb01a201bc8e280d680df225c423402981aa01b432f802880db01bc427861500e601b420583d30b12210a065c66106be3a3a038c5a1102101be037802a8053006c01482ef047501be038806d0052006c037823b0de501be06a8e0d01aa01bc06585b30b1a0e1485c92048b1b035433082ef00e201b43e742ef81aa0d7400d802921c1032e06a866100e201b400d802901960d7432b85b305de2282065c0cb00e2) (q (ReplayFast.packedGroup 6 0x238245dc2e7117524361648fb691f744ac68948f78b1629b2479c58b1541127e02d849e917b169c5d748bb85c62b0244bc897140e13bc4fd489789ee13c45d548738a6e14e45494533894214ca00dcfeb0035213e2d485a71595213650b84f5182517f629b85fc908716748ac4837942a13dc5df444f88261d92196c32d069d101e203844e9067079c0ee8a0c905b2c2c5c146eba3761baa0e8ce1f03a120ae4e185bd138d209e18c8988903f401c7e2479d8ac2157c6c3421f843e1e7215bd23b056d1f966128c0f0a0a2f923d4c65d0c791e9e609850517d11e867618bfc8f3f0e5c8e445178a2e087c2bf8b3a843f087c60045178f3a15fc28b479d843e30423bdcde516022b7c40f43119a4236b41888d808ee7025c67a432da15e0cb23b6c9a3135a14344e347579b06056c687474b8e9615842b18db88e9735f42af8d84800b00fc01e80048853039c0f740ad97c22fec2868c208037440445183d90b62358c18a805b003648e405680cf01f610a471346f3939a13c453e46efa1fe113a373c9e909e22d42372d10107b248e411c801a8dc3198c2e646818122023415e423b892608ea203d0ff080d19ce2ce8768847f017c11f464b87b23ff2319c03704bd18c61718ab68c3348dc053460d826e04d440845df84d6366a2ddc5cb1b8105be0a5814d023a05ba0f2c1e5235a26145c7457b8cce48fa0bcc02d02f101b682f806c8a430d743a545038c32209a264c0df0dc907b607781ec8987198471840298a8e00a225fc0350ee512a604388f6892b0c944164491893a2ba2235c645209d0f8e0348672877b0194489432380820c8a1bfc46b18e50c9e0e0876c862f16c491a426f8c8a09ba169c43107790b3e0b082d2801306ec004402f805e210a11dc61123ad07b60dd81ec842731dc42741e593e625440f38a0880c3008c0548061062904a6254860a81a32b3c40b404b809604a42c780d10b0a1b9c03783d309a6200c7fe884d145a25642d88a45148e08a452184c709de0dfa094c0d100961614037823b0aa604a40f28b5d16822da437984f3243d079609480d10476154c1e985850b1e1b9c025806f201608a45168a49148613cc1bf412981a20f4c2c2858f0dce012c03784c112e221347fe8229148e292427684c281a3012c2c7858900de292a025c04b01a224e2025c31701a2163c2c28589064e0fac16783cd009626c44ba84ed042607944d4404b8b1216142c780d1062e0c9c16783cd0c360fac319879f0eae18c424a84ed0992012c093821311b1012e09e84ed0c3612cc7f6849124162fe447a88f30ef612fc6e782130a0614f429d83e3009604a480844c9961e2f2c5e442cf87d60b3c4c889b0859f186c319879f0c1a12542798ba5176e2c1c45e88bb059d125630d86330f3e183458f890d121e30245e982cf85f6373c109804b02520b3a1f5cb5916e50c9e068858904760c5c30d83270c66482490f87a70bbe33245758b2718121ddc2908361015630541094327862e03442c48971064e273c5b984c910650c9e06883170b12332430687690f422cc45928b46862f134c068858f0b1201bc1e7863112c20d042dd8a74859f1c1409e879b062e082c16782510dc219a429d84950bf903462c785850dce034419383d3201608a41f586450c96130c2e443eb864e0f4c83f85850b1e1b9c06883eb098225c47fe891714ca132434043eb8b0a163c37380d1064e0f4c805822920fe373c7588a2f14690c9e2c2858f0dce03440378a8b064e0fac1e9855310e6264c2bd46e78b3a2a6c83f86ee81a31b9c29f84d307a6091c0689083109a3a9447d8b108dcf163c2c2806f0c62134c1a083cf12c616ec53b45eb8ca2194c15b457b8426373c0938229096618142ab449f8552249221ec89715a50f3e0a58eab093e12ba11dc3cf07d60f3c193823b0c62236429f84d3048e034456691d8879f0c9c11d86310f3a0f3c19384d304762b342f5858f0b1215ec21e45eb89a60f344608e47081e101470b8ebb0dcd0f3e03786310b0a163c1e79205153629341e986450b3a245a1e7c5890b1e0c9c269823b159a01bc2bd89610bd629d43d484c7079d1ea64f5897d10561f923ced2051c5a200a2f5ccc9106e2baa2bdc4d3048e14fc06891d8879f0fb44d04327864e17242ce864504761ea450c89dd0b1e28d45928a30864f163c2c2823b00de15ec1e78a190f3a0c9c507457b879e0f4c29f8557045241fc8418ac90b1e2794261c3d30b1e01bc2618a490af62a32261c37f098613245d143cf80de162449b89b913c217ac4fe83ce937316242ce8aab181117ae2f589b9139e130472391fc93731f942f58fe313712aae2c4859d17bd24de037858913c2163c6648a951512191449b4a1987a641fc2d88e27158a115a4f2c3d300de41fc80589e50452373c2608ffd139127864f089f6941f0f4c439ca4d153615ee3228916887316c458e43cf941e3f8c4f5401980321cb41df423b887221cc1e78b9d0a860f942d8857b047521ce50c88730b1e272655589c909de272a555c4f709e2298a50cc57b159210e44398a1907a62aac48b858f146228fc2868a329557163c0378a45148e143452949178c1a193c4d082fb0e12130448b830693a310447ef44398af601bc57589390b1210e424389d113c32aac4f084f5163d2aae55583cd1566230472381270426) (ReplayFast.packedGroup 6 0x387c6b748399afa20dc06686850fc239d46874837820231bc0828d47019a1eaa3f2cc6f1a8e1ef63d987ab8a8a15ce0ae85728ceb06d40db864d9a7218968578d0e8aeb15142b9ce7519ed15c62558cf68ab7351c637854502ba399467b454f8c1e401225fc62506ca16fc8a942e18f5615d2166c1672165020690282e106b20b346ef80810cc60b34170893d247227ac1ec9068859b2c846118bbf184a190c166883710ce1dd46ea8c2501022e648d08b6b05fa0b845f28dd70a1a205c5ff8363118e3f2413c89d08943126c8c18aaf04250b861668a1505c213c45ff849b0c9a2bc40408b9905ca2cbc2508c191fee153c37a871d23a5128659784a1059a2854170883715e202045cc85b107b226fc0ee91110e361c0c8b2855a89430b3450a89bf025a2cba170ca9d01022e641668a1515e20b8425080d5137d12865788b2f0c221c6c381900d0bea41c2184c4130bc90b366128fc717fe14345f24081964e2cbc0408a150ae22dac3088309127a0b342508c0f09ea2c44327870919da2a74093858b0dca3062250c2cd1e2e0c22166cb27165e02043088bbf106e169c7018081142a2cbc2b88b2516d5020604082cd0cc212fa166c93d097e07ec250853081030c240408171059a303c8588609184a3f643de44bf984a020460784ff17fe282c41c4081861215c45b5836306e230943108b1d183216cc61185730b3a205c3e087850cea28543f2827922ea1fd429a8411184624f40408bbf08262ffc25f88468fcb0c242d98923181e13fc7d68bfe8f7b13fc5ff40818fb6020233ac57116d618843218b2f0c220c241ae87e50f790c261848a1515e215c45b58675177e025c5978a9d12b316a44ac46758cea0c2450a8c0f0ae22dac5868c19164e2cbc3078af10b5213d433b8e2b164b41944df4b218c222cba586c3d90b622cb47a583e48ceb198437386750b6e0d524acc9f904561c1c37b89588ceb2bc461185a30c8a2cbc3088661061215c45b583571e4620dc5924309965e0c24053866116190c265df857116d60bec05381fb06be2bc461189bf16421d8c59c812706121c043828be50ae22dac17d879b06c619d40b3817716612ce60d58fc717ca059c598d05717fd2c862b88b2116d52c9e3218c24964b19dc590ce2b13f22a7258ec58b15392c462ce8c228fcb13d46f78c0e8ae323e46118279165e2a744df87e50ae216745888a15025a0d5458e88370b62162c60c4b1d8c22191423585f90f012c465f28c25246214345ff4b0d95ea05a460c42cd91c207ec330835f059a06b407c8b0d04fe02c233ac8e103f60d7c0d58127035a03e404a82cd05aa19845868af1016216a457a8c19046219d41864b0d91c207ec1af81ad0cc20abc32b4b0b8c8647b243aca890a0a29d22b4c8750ad11e561d1843305a21e5404d4b0780423d92580c04b0ae1105e2e38416902320445ce4afb817a14c2574cae924392bae09b82ee95d32ba4903921315592ba654b920715d9245617d8365122910be17e8937066d0c4e2f1842f0b25034631080d106252af688f82f692b7256c52d82e315792b7e11c823700712b3e19d862b0685001600280788243260c6d240638c16086c09080629597039c03f446380d6022c2318e949593194422b4ac594b6079c54440138cbe004a3d0c7a1167a2f8a55bc611045643f2559c6611e452aae5b785bd16e12a3630890fc94e7134c4604a658f622dec8984a49886a37cc1b547b188b610b43d847e18d621cbc25e84690fc24462486c2b112191e8659e87a09483052c0a6801f019a1daa4b4c2e305ce25a24c1c4b9096e34624bdc9b512f60d944c14a2199f231ec0a98d168c6318c451082e514a918c617386308adf06c42b781ae94633db48584a2f949204f45394a27948204f452a47a98c561ea2199c24902721f8c1994a198ca633540d781c92215283e913896e927f180449f4a0988d235f24adc2e705ca289a4aac95505ca256a4fec9f313d641a22a3c2810a8d27ce2d98543046e15624f5c60522de0bba258c24909610dce10d83728adf07242b749e9a1fe3f22180c62b06012796590860c83530bf40d4834e93c3184451b48db8c5a236a4eeca8f154a141453c49cf8b16274a2d5c60f0b55273608a80388603197483d42ff8c120bfc1808aaf095e1ff409c449184921242213d09d084d26e632886550739268609b893309651dfe3bf8bd4927f18143048c7c86e7088c15b417986e605e23d3c7a7184d236e87581131c690aee048808d05750f4605483d111b51ff649f87fc90c7391443188c08a0f194c2834235879a08d24c9c651073521a601b91788dcf121c43444ed8dce13d427646f38de613d490044ed89da279a4c8c6430ced1bae17d86430f0119262a586ea8a8f151c32449058cc22ed2387c70f120901ee1ec807a8d7f13c435f48d7860a235a015c059005526164508e4092fb0b8c08b490f8cc242841b7890f11f102ce69980b322b525c647c91c102fa2bea4acc2e3053525462d990f2866f0bf419b834e813b039404e460d8c0a1834259432d85fa0d5c1b788f9225a0cb2324c2ff0c910e2e3ec87e7007212ac1c54939a2de2d3a33ac6750e0d10ee27b843a914f229c8584937a08a45da469c7df1c3a364a1cac1c5072922ee45d88d2924b162c4b249179cce1a8415d4913935a104c4cb490f8542))) (q (q (ReplayFast.packedGroup 6 0x7bc1738aca808f000466780f518de019407c8d750202351c0dd80fb1b02147422f80170c0e180c30480dd12560d1469c8d79010e0de47344009800207a466740018202351c07d8d810a3a117c06e8085018e11fc3a7874d0ea61a4c36c806303da026c0008047007a00246a88c6f0d4235d416c809e80c708fc67b81011a8e018c0668181030a038a063c0fb1b0210d40638d7a847f03ec6c081011a8e147422f80dd008a06343418d7b018e1e6404d40c780c603ec6c080cf085610c48528d7e80c7136c7e280fb1b02117c00b80cd068e35e41a582fd038e35bc0318ccf01ea03e407b8c6f1aea351c3df851d06f21b642ad842880c7005c1a38d79069635bc0e380fb1b02117c06e80631aea040c07f8d4718de019420b8c2c80c7005c0638181069635bc04483471af20b2c0e382d50512018c63780fd1a8e06342ba8cf680c703ec6c0845f002e181c301860901ba01d4032803d18e2210436f82651afe10d40318d7a818f03ec6c0845f002e03740f48ccf010a08fc6a380fd020631bc6ba8065007a0c9424a8d0f018e474469c829d0e2e02646bc8a6b0d21031e01e8065010a1b1436386890d2e031c32d82d701311c5e1a38016892b04747694325802e07040e281c71a72343c6bc8325200d08fe0f48ccf01f6360422f801701ba075c28e81bb047e35e424a8d0f0d0635ec39e85110e2e1b6c0f5854502b210046c1473d897a12e40828d7c8d0710d43cc8f4c847f06ec07d8d810a3a075c00b80dd019a08fc0f581ed06f235d407f8545023a052211fc1bb01f6360428e845f0da6081c28986591d4636120f4c0fb1b02117c00b80dd01ea03e407b8c6f1aea351c032823f092a35e41bc82c503da07a4369423f81f6360407b8d470a3a03d406e8d0f0a8a114c36b8689047d15d60298e188ae704446874571809625921b6c3e91a7108461088756853b005c30386030c120a244958d6e847f31bc3d98acb199e03e4294421182a615c20a3c45b1afd038e14e8d38802f03ec6c080e3002d0406081810081c711f406680cf01f6360428e8d470be6333c0818d75028e033406780fb1b0214746a385f3199e03f463781031aea1e2434a809d8d1209da00bc0fb1b02117c0718d7d047e333c1b68d4701fa040c6378d75007a08446bf8431002e027416b8f38842303f4637803d020635d407d8d8108be0374108847f1e721d3c13286930f120a14144893c842303ec6c080cf085610d410844e39da2343a1b6c36d18de03fc080436d86da03ec6c0845f01ba105c3a8847f085610c421a8d7f1af60eac461441780ea075c066868286db01ac07d8d8108be03746c284e31aea040c07f8d4718de15cc6bf83a5086211fc45a87510e9e0db439e84168ae736142718d7501fe040c03585730ae91a0e34487bc8ae7138c6ba81031a8e06ec07f8c6f01f6360422f80dd019e17042e18a491af60db43a8876f08fe144c21584db21490db60668e930d120db43d985731a1d15d66a3808501f6360406680090d0a1f92271c0fb0bba3602264cc6f04ca23546a84211842235ea071c0e3199e08fe07c8101847e35d2071c0e30d2a1a2411f8d75020603fc6a38c6f0f6615d40ae8cf681c704042648d7f076203242718c6f01fe03f46ba8d47058e0b046c28d6f118610ac70b80e32212354467b8e11042e2cfa271c0c101ba08fc6ba81031a8e138c67b815d031a19d67a787b289c713246bf80c101f6360422f80dd1a8e15d4342868b0d1e081c36c875508fe10ac21a8df11af6136c28985c321fe0fcc6c285671b06138c68881851a7115d603a80cd0d061eca264c0fb1b02117c06684c90ea21d3c344873d0d2619d46ba80f9020603fc6678d4718de10c488485750f651a0e73a85448ceb03ec6c082c5058235e46b78675199e1a0c6bd82770d4b0fd46374683a262137c4e8427784ee196a33ac2d501ea03dc6378d470a521ee444185451ea233da264c0fb1b02037423f84310991040607d8d810202132666780f9081717846ba428d80ca1d443a686890012000c03c423f81f617846c0410181f6360422f80dd010a04046878067038a1cec352874d0e2e11fc2158435086235ec6bf8df109b6144425c810587e6360a080c0fb1b02117c06e80cf019204046a380fd115631bc6ba8065020a07a645f90af1a71041601e80dd0d0a3e5200bcc6f007a01946ba808501f6360422f80dd0862027423f82890e9a35bc45f80171a720d246bc4101810a03ec6c0845f03ae04040048065000231bc07f8d75020a35fc04e8147850a0a34341410580ca31bc07d90ff07f614b45208dff00de246a080c0fb1b020374342874d08fe10d46bd83f31b060fd4637803d028d03ee08380fb020235d46678c6f106e041413b8844820b04146a386750d161b6434386930d0a1b0441b810118de04146a380fb199e041c6ba80dd047e33dc0c681e909920de46b78d7906923c7c69c423f90721a1c3498837020231bc07d8ccf020e35d411f88190856102a40cc819137f038c1428683851224f46a8423f8d0e1a4c0808c6f01f6333c0838d751afe26fc6be83f10a5235ec2198f910d06038c14282890a96354411f8d6e937f20e46c186850e5e12dc6c74839820e35d407d8ccf020a351c0808c6f137e33dc1fb883893a30d2469c49bf8d0e1a4c0c68fb11f2613246a88285127b) (ReplayFast.packedGroup 6 0x429280b9040206cc0e681cb1af2343c1fb83fd1afa28246bd84bd07420f8474987391d2a1a3c16282cb0cb635d465887de81830fc46be40b9805a36041fe8d7b07ee35f41d08025030200246a385250016333c00c8c6f01be021400080b904ee196c6ba87df1d723d7465881f11af20b2c05e8d85038e0a0a05cc00b199e0064637803d01be00b46c080010d0a1a1c39786932012026c6c2842b08e6123a00cc02d1b02100c00c409d9d76351a00cc0091a8e006475d8cf680ab04e408c84ac803300b46c083ff2239002e0168d810012351c04e81a30032002c63784031181002e0168d81003211046bf844b085600246a3809d033e34e40d18cf7021e06040a981611a1e360c3da81c107063dcc6bc8d7508ca137c16280e9001500660048d47013a068c67b801918de054c68781611b0600b46c087b507ee072c0468055017a0e2424f8d850e9645746bc87df1e1901560168d810012351c04e81a319ee006463781611b060fdc6be83fd1af60e840a98d0f1412067c69c81cb007e021c087808d1aea14a407483bd1f3e1fc43a5401980aa00246a3809d033e34e404381a319ee043c0168d81000201441ff83f91af635f403583a1003235d424784730bb6361202ac0091a8e02740d18cf7005a36042928d8302c2015204ec02d1b0200246a380011cce31bc05c82010a4a360c3ab8161013a33da05cce6718de01940168d81089235ec0048d47036607240e681cb1a7235e4687808702a633dc156828f1aea10ac22080e9058a35fc1d184650d3a0b4202ace6718dd00b6080802d0012351c0008113037e06146378151000204040048d47022606fc0ff8055017203043308377005a0614142912905620abc6ba82651db613220dfc02d1cce00246a381cb18de134c3ab40558226040401680091a8e00040fa818518de01540a8ce5323b633dc00f81530292343a02ac0010012351c0168101022607d40c28c6f01d619841bb80551afa117403582b12252354415382af02a106167c58f190cf1044e0168e6700aa35f40048d470002040410081cb1a1e12f40e48d39010e07346bc81b31c16080c22e806b005a31bc075815319ee3dec6ba85dd058a361474a85d11d263122080c0551afa1174035802d0012351c00081a3033e33dc69c810118de054c01f8d0f0396044c10281c1030a053449f84b2830b0ddc63780eb010e06141c18f731af235d4162852918e1061602e80011dce11346a88291126a0a9c0a8cd7504ca1bec6b74113805a00246a381a319ee040463781611b0603ac0cf8d39034e01546be845d00d6000429386570382044c6bd805d1dce113449a80b1099235d4153868910f635ba089c02d0012351c0cf8d39034633dc0808c6f02c2360c0e085270a2a054c68781cb007e015408780871afa044c0a88d7f09be29920a8c0091a8e00b40d38657020231bc07581a319ee067c69c810f030201546be845d00d61114494890d1ade09943388f5d1af1044e1d080eb08ba3ba479c83bd085a3e7c2f98d7f020b11dc2e08d848203399c0164055805a399c02a409d80b2385202ac02d0012351c04e8cf71ca6068c147800100aa072c7468f170401015601680091a8e027467b828f1ca616d40d18c6f00aa35ec02180011a1e071489481c9039a34e46bc808708163a6414f87df01f70b2c13d409d98de00246a381531a1e3b4c01a809d101203d204ec0091a8e31bc0a98d0f0396053424a893f0ace03d202ac02d0012351c000805519ee05840824055851e068c729844d2252072c2558756805b02740168d0f00aa35ec1088c6e813b01546bd800100ad00b604e802d18dd03d62ec8d84813b00246a381cb0292007c063402d81f635f40048d471da233dc66790af1a72062420581cb029200b422f814d000201bc04e8d7f01ea1d2c2bb80811bf23e0c3bf409d88620b4c2c3809c81f700246a38ed119ee01546bd83f307ea360c0b08c6e81eb11dc78840e39b061d5c0b08ed119ed027601e888d0d0e1a4c072809b1e72060428a820080ab333c02a809d0012351c63780651eba038c75c80091a8e0e441cb82851f0a1a446bc845f01ea0b2c150865681eb35e407280850e76070c0df864c81c70004179409d80aa31bc6ba8ccf013a10d434a89bf0f1102766ba809d18dd015666780c700aa014c6a88cf70a9a10d4024845f1d9a10d407280091a8e1a543a88f4d08fe06040c4851503b634e200bced31a1d0026000800918de005c68781511d5a33da063c0010ed50066350902f1aa235bc027854d041a006200bd0af001231bc00b8cf702be027e6c18063880235ec69c8cf70306100c1fd8d81141203bc28e8683008f399c6674017801231bc000877c8013075c03a815d02c6151467b8d830226002400b814b029242bc46d80d91a720ea487f8d7b1afe0fdc26f86e91b01005e004807503ae058c6c1815d19ee151408980e71afa005c69c804700c612ac7e28d7b00860e8409c824900b2333c0c2879508c210d46bf842b06423602031c1d31041011e03a81d70f55005e03a81d7215e1512004c07503ae057467b854505fa3aaa000c0c9019a005c30181011a8e000466780f518de00240c0804702ba156c67b80590665011e0008ccf01ea31bc07c8d750202351c07d8d8101ba018c0238d6e80c701940dd851d08be1efc43d86d90d12)) (q (ReplayFast.packedGroup 6 0x569158ee30f61002e005802d01c6343c00a8ed10a5900560588d7d00d635ec00a80f507f231bc021814081eb000400a800b090e0a1c667868b0db2038c687851500123b446a387130dba34e2071c0e31a7200b46c1800b0a2a002425c81431171038e035802d01c63ff414940e3805a360c25c80b11afa01ac6bd800b0a2a00246a3852d07f231bc063868b0eba132a063c04302d902c60168d830016145400480b11a1e466c3f08758816301ac0168d7b0742360c0048ed100ff0cac6a3406b80fe36041ff8c6f002a1124667806b1afa00243d9868b0eba00b46c1800b0a2a002404ec4b7099501fe0358d7d005a360c22e800b0a2a002425b84cb1bf20f4c3ac872f01c60f9a035c6a500d60fc46c0406b80d6333c005807f086235fc049847508f600042f08d7501b6241475e407f80121ecc347875501be002c28a845f08fd01ae00a8009089236041fa8c6f01d601ac3a88689190201fc6a88e990a5101ae00a84491b020004143800b0a2a03ac04d404f80120fd463780eb01361d44344810100fd00b6269800a802b002c28a8009030200b46678059034606846a38d39036a00546bd804f1b0203bc0f586d70d1248ac0638c6e809f00546bd802d199e068c6a381a11a7206d400581810a2a00240278c6f0086039c0f586d70d1201e2027c3f9001635f424380151af60e842018d8300d600b466781a31a8e068469c81b5010e01640c0800b000202c404e82a9205e35446b7804f041a00c439886690efa15ca04ec515001235d407681eb0dae3a4c0184015805a333c0d18d47034234e40da8181001600541f8809d01870ffc637409d8a2a002407381eb0dae1b64344809d1902354204ecb8d107a0a8c6ba8d6f14121efa00ac02d199e068c6a381a11a7206d40438181001614540048d8101de07ac36b86db0d121d5404e8d7d00d61174735801518de2b2c640809b05ba354424f8d74802b360404e8d7d08ba00b466781a31a8e002c28a8009030203bc0008401002a360a04ec6a5005a333c0d18d47034234e40da800b0a2a00240c08d8101de07ac36d87550dae1a2403a8acb1902354404d849f0a51026e2158443028e11fa016c09d1a8e026c637802d1af6030c2558d828187060400487b30d161b64688409d813600b46bd81810016067469c84e3001206f404e85251b0622e435986c323a2136c26f8ded1afd02766378d81037a00f400481530f6610ac21886851afe1b048e884db10da03d204dc09d0136002c0168d7b0802075c2964015802a1df46874015836e114c25d80150da5026e01683ff1af500b601680df01c20274637402d8302002c28a802d1b06026c68780c308060fec6c08d7d08ba1a0a061c1810a2a00246378f631b0214946a384530dae1a24744409b805a360c00581810a2a0024000877d18de3d8c6c085251a8e06ec33a402d800200b468780c3013634e4005851500121ecc34586d90e263b446a340c3805a343c0c08001033a351c3be831f18dd026e3be8c6e805b12e402481810012061439a869700623d3404d8d7d1b0210ac2198d7f1be2136c0168d39037a030a016c181033a351c18f802c830b060400585150012381c36c870b08a634e40ce8d4682a71ecc06f8f60828331bc004807d0f6614a43ef8e99199d005639786b107c200540a04151837603bc00487510ea60a3434486d90f6601fc6408429199e0b6c6a88e991ae9046663780090d121ecc03f8ccf020314a475987de801704046c1800b1b0200240a8815307a604640c28519136216244d941859bfe27a405c41198202360c0058d81001235f425b811882a7360c6c080091af63ff42028df11afe10b428c898e82a304046c1800b1b02002472283cd08722b343008d7b081e18fc02a90ed02a23544350840a82a315341f58a0e8203002c6c080010956129c6bd8101085605447568c6e82a30024021922b0d0e1ca486e83bb078235f41cf83a31afe024c87f85d90a9a36146a88f7d0ada1c5208cc98b08fa266a080c4ab1af6002c6c08009020235f41d0811902a231bc02190d9245505460008eac823312ac6bd8001086a333c1478059050e351c0c081a11a7204643b58c6e823306d4077800924561a2c36c81138a3a07aa080c4d7095635ec00483fb18de010c91586870e52040421691b51afd040600489970b120f02074d22b085a0e8c86c402d87f231ba005c00b1f9202e2005c00b000200b205cc009135d00b6237848e803348cc266400b801600640168d7d07e212b47fe86010c7a012c3bd402d8032360c004802d1a8e02e46bd83a1065502e621f8d7f005a351c00c8d83074a0024195402d80320f346c180091af63ff41498ed11a72343c25c8895006100662158009080612ac6378d7b008600641fb8d7d21ba1cb434787b300f2333c07482ad1ae900666bd840318de00646a3400b8ca210ac0058d47005a0f346c180091af6115425686010c0a046449f814b1a1e02e4637805307f2204431f8d7d0af212ec4cf80e38b02268a05ccd830856010c0b686850d0e1ac439483bb002a12e43c9402d880612ac6378d7b0033039c021800907ee01e486d8d7c801710ac00483cd1af63b44687800b08060fdc6378d7d008643743f087268017002472389ae801300246a3801918de038c0058ccf003231bc06f8065010a00b46c080091a8e) (ReplayFast.packedGroup 6 0x18e0058cf7030206342248cce80a31cb435740478302026c7d2404580ca039c72a80c68063043c69c4019801633dc0c68044800b011c66780311a8e002c67b818d008a00146bd804d00320024080842b0806054c63740478062351c0dd8047088236040288181008e11046c080311a8e147422f80631afa03bc215801908fe0fec0a88c6e80a300c46a380ef001201440894063808e11046c080051af611740188d4701de10ac0058cf7001201440dd851d03d611fc0c187511a723a4c02187b6808f00c46a380051af6002c67b80090002011c6c080ef00c6036422c847508ee35f40288d85037614740f5818103063e2c0578d3918de007c9158f8f02fe1a1426d82070b7e144a031c0311a8e011c6c080ef001200040dd851d00a207ac0c080af00461084002800b1fd901460028d7b0032002436b8689245631bc02883fb1af9014600480051af61b5c344922b18de3a4c0188d470032002c3db804300c5011e0188d4702020062018c019000200c4667804708de11040a14047800a35ec0498009000236040238c6f24561a14360801700a235f423a83b101b6226c0d9869f1a71014600480051af6011c637922b0d0a1cbc34480eb00ca0dac0288d0f00d6072c69c80870382117404980011d2a041406d4051802e00240028d7b008e31bc91586850d62446200bc00b19ee042c0868016808f011c018c00b0032001467b80311a720624022840318de35ec026800902a610ac0a34031800a35ec0058cf7001201ac687810d00a201dc6be8a09006101de1fb801880a301ac687800b19ee04340028d7b001200046c080511afa11d444d405188ba00c688c84bd0d761ce47aa40058032002c67b80090062333c1f98d7d00a2360402280e5031a06246a38d39080231bc002868500d61f84687406b82363b4a028c3fd003100c600c800b19ee0024000844300ba02bc0c0803118de00fc1fe8d8101d601e43438e5d036d00c62008019801603846678031003235ec22181c2803301440c08031076211d400c807f1a7207040058cf7021e03846678d830012405c35486b10d821eb40b58d0f09b610842208d81063a0272028c0e1199e02dc00c403181c2333c00c80511b06002c67b80011afa12dc01880af085611042218d811af61edc9168b928063360c6be84b71412002c67b807f1a72043c0708ccf001206040358d7b088644546c08519064e136c436874b0aee267a00cc07f1a7203846678d830822000403b8d8108de11040da8d7d0032060491780b0803312dc0048449009635ec00c8030813b39346a3407f80fe36040708ccf1b06002c67b80090a3202d4071819f1a8e06ec07781eb0dae39fc3d68d0f039e03bc28c8009037607ac36b875b01261044000809d01b5038e0708ccf082201fc6c08077016f002c90b8f8a816b0384667841100fe360403b8d830a32117c00481811f1610ac05a847f0ea21d6c02584d0816b01fc6c08d8301c2333c0c0841100ee3e2c2218d7b001633dc026842b0cf2146422f8167001202dc05a80ef01e2351c6ba80e3053e3a646878d6f1aa212e410683950cca1afa03bcc6f01d601da03fc07f0016390203fc0e1199e11042378d83001221bc6f88421033e35f41cf807e81c306140708d46830b10440df81c707f2071c1fa8d7b08ea360c0058cf71b02011421a8181031234e40718d0f097206120e3c00b038e445425a41c79afa360c0058cf700123604022818101c6343c28c84bb021a11740e287e111ca1d642c284ce81c738047f38dfc81c310440df800b19ee360c00480e10376063428d804503d6445436b8d7b1d2600c407141bf98de037c03b41b5801611040e140779b0635fc0058cf718de00fc00480771b02146422f80790d0a1a2c347872f0eba1d5423f842b013a06d46bd8031038635f204ec5191afe002423a809d1af906d66c180771b021464637845f0012002c67b803f00f21a3c3aa847f08563904852402d98de360c6c0800b19ee002401f80790d0a1ac43d68d0f026200b42064131801633dc0e581cf06da351a03bcc6f000211bc03b848f08de002c67b803f001200042158441199e054c0c681891a8e226c69c4077801601dc21f84b480ef14546c1800b19ee31bc01f8009026201dc342868b0e5e1ac4103875d0f5a343c0da8d7b006213446be8df100de207a0dac5151b0631bc6f684db0126002c67b803f001200041f88d7d141212dc1bf85111b0a071c7a98d78826331bc28a8d83001633dc01f800900f21a2c3ae858f09a101160058cf7036a002c67b8045001204c463786ab0f6504c60df83f50261070e7208df0826336040e18d83001633dc02280091afa04c4357875f096e146426541c3838631bc6c080e5001633dc022809500121aac00241c3880206fe6c0800b19ee01140048d7b1e9a1a5435681b78262002c67b81b5821a043c3264185801633dc0048001038a390c359889b0d2644246a34147801633dc69c818918de037c00480011af63d8c1678d811b0611bc0a1c525091d0406080840318dd0406237800b19ee000407381010d161b640a18181031a241c667414388de000424780090a2a2012080c0e7001633dc01f80f5801201e2071c3f91af902c60058cf7021e11a400484b7064e136c6f68d7b00d700c48e59016808712f4312402d804a00042ec82b91b09)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc09e8a2f1486293c322841483670a140c08d291a360b140d98d0d1e1e314c0da81b7844a32ea0dac2b3221d06ce1628181024a3a1465d8e670346443c1538c5310962882022c6fd03ae0604092823d008a34346948d1b058a3a1465d81a3052212d2022c23d02fe04f45178a43008a30d420a40e58cbe039435141a183421c3c53a865f1c9215fc53b41af83f61d020d0c5870cbe18e4314858b0e1e2f720cfc2610f9d064e43a8a98831316a400b418585c61dca0c1c65f0c8105fe30789e082df1354295416d87fe12b20b5cc531a260fd42b18d2c82a716240404151a2a228920a6c5b50156460c18a414780fe192a08cc1270231050e26c865d028318e4567864080bf0f6400d805f10c1015602a84b48263162c092409b813604c45378a630a1a2982098c09b09de2a1c4e48a830b7a13bc26a865d076a14bc52b81d71702031c523409b9f8a05dc04d41258ae2259c092813081c3190c3b487c10e3619dc386836516160df417480e0824b04944b086290afe258a098ce2512be14144ae41258e1e15c208fc3d313f9046e0de91d08233228c372407ba0fe01ea089c31b126d043e2d48fc0821713cc824410583f60dbc48788e102033dfc8ad40fb825a13d44ff40f586b6335c3ea920c81e30d6c1a640ef86be2122075c22b22f903a6093824a81cb13541da40e382ee4722070c2fb231622c4711846d037642da063c62b1c4903165ae8c1106ca2e42038c53900e1030e57581ae8183168482e40bd946a162c58f80bd0e1e2c8a05ec58f146902ee3d787750d32164a05cc5a5117902de05b85ad04620b9414d861101720c340c68193200502e638487030c9e1c6c0c89110816f08c42d686110dea1be437b8e2b0e3e0c3418391110bea063c32740b5a3260cda058c3cd090e134c3738ac91ca614b204fc2e305ca297a04ec96912a9026e7fd84d50e210246025808080ff012c26b89a309a626cc28289c680fb16744e140798936139c7f691f3233101de03b89770b1e255a03bc0770e1e25d203bc58b12ad01ae1e9824709a6017e02f805480cb244c4e1406385fa229a02ec5410ab1013e4cb915712a501361b890c6808f177c6414045954e28b450e82311495010e1168a9915de08ac595403f86b20afc2f580a9050200e2018ceab23be05ba016c059022a068409c4019991209ac6d140178c22031200ac01500de0cf403782f10b1e162452d8a4b12b6186c4b08a75098e368476484d315890056178823d11762ba41a18d5880170bcc4dc40098c8625f2002c5bf0b7a2a6a000c0011af6005c1f88d81000a35fc0048431199e017421580191a8e1cac69c804318de03ac00a84df00590026004804318de002c67b803f002e00046bd83f11b0203ac03c868f0eaa00146bf845b002a360c28c847e8003002c67b804318de00fc00b80191a8e00146bf8009074603a46c084710646354400086870f6601f40a08ccf0a52069c4c3849f1e36404a000c00b19ee00240218c6f000a35fc1d1803f0646354400c8d4700021ca472e83bb085610cc66791bf0302067c0189016802b002c67b804318de00fc00b80191a8e00146bf808b001200041fb83f31b0235ec075922b002a10b401283a321d21a142a687251aa244c42f085d90b1635d46c2820908f221e46bc850101f5010e00b83f50086002c25a404387f6005e02680170032351c02181cb0002134c10040178032351c02180051afe002c67b800903020114637803f009a3b4c00b806b023e34e402385251b02070426f80eb1e85013600c8d470086072c005814d127e12ba023c4e70171011600c8d471ee2010e6be8d0f097a343c0028d7f1afa363c0058cf7021a002439a8e07223100660228d810a3a03bc0028d7f08ca002c67b80191af601341d1842d1fa900660218d7d008a00646678d810a3a06ec0058cf700020fcc1fa8d8318de01dc02780628087011400c8ccf1b02147407781bb000a35fc0048001074a010c6bd80651b0612dc44887351d261b643a880471e91010e0028d7f074a01146c0851d01de1194004842d002a11fc637875100863a4c4484065808a00646678d810a3a03bc0dd80090002100408c86d70ea2011c0f5406383023e92022c1bb000a35fc0058cf70012018c6bd804d00ca011420183f718de35f407380790d12118a022cd83000a35fc04580631af611940dd8065008a31bc1d1800907f20cac6be40658122019403f8c6e8087002c25b8043013d01fe1fc84031afa12dc6c140658176002c67b80631af601340028d7f08ca002403280790d0a02746be8f8f0fc2343c03f809b1aea009405e874a813b002c67b800107ee11c46c187ad004a343c06d809b800a35fc0e787430261024605d809118de002c67b80631af601340028d7f08ca002403c86850d161cbc3ae8f551afa0fdc6c1851b099502460028d7f00c635ec1d1800907f2100c6be832b1b0501fe00082c505820b1c6bc8d6f1b0a02447a940659c0e1a2c05d800b19ee018c6bd804d01e9018e031807f1a72023c04d81cf018600146bf84650376002c67b80090002019401f80e700f21a14345872f0e4a049436c81eb01b611cc2388d851afa0e946c7919709f6171c20c409b801633dc0048d0f07fe31bc01f80e700f21a143f080c080ff00146bf800b19ee137c1f480c280ef00fc0b68e9f1e41) (ReplayFast.packedGroup 6 0x144099415786b202fc0368087010a200445b918f0fae0774414812d032903b632180e702d616740768157100105ae40d88c51f5e3eac7c64157811602247d786cd0da21e0c0ab40e5810601cc452889900e601b43ff84f7017e022c04280891fbe03b43c5889f0e9219747e7847b02dd020e24d80bf2372139420e808302d6184c30e87e901ca1f6421e416b89ca02fc1ac85b5231e05ac48c850511b905ae20e80bf011602248ba83630426039605485b50af502fe036808b0112207405f80e509ea13dc48e88c9129a238c30f81a110ca25148ba836309a61282072c0e50c2221fa080c59d0ec902fe036881d00e622a40438085120613c405f819903ba1fba05fc06d103a13c4043808b0d9238cc0b5406d80da1bc43ba80bf02fd01b605f806d10ca01cc08088a880db02fc0438085036605dc4a6894500da12a477685bd198501b603681b3817e06cc48141b789a61ff20d9c0bf11c614344a641af810a02240d940bf80e606bc05f41b585ca12fa0d9c5a910f906c6315842e817f02fc05341578b32179c32740bf836e055c05f857a82af3f1c0d981b702ae0d840da90ab036106d60db8085011612a40448cd3069233747e381be82af3f1c0db808b010a02240da8cd309520d2466e8157037f021404585cf19be19640df4157836e12a47e3817302e2033c045808509520a4c6638149197226bc0ab8ead188106d67e381b3836e0d840e181ad1f8e06cc0da41c3a15610920dbc06d036e06fe0df8920836f01b405581c1036e13fc459406d814a01b20e0c8ef0a1a23420d9c1b3036e06fe48484fb11d106de0768948836b022c044889f123224847ef87830f8a468444581770c560bf421341b3919613fc0bb88b2835f136432e86b90a5e1214041858c82030214044810e80e701cc080819f89aa001a080c07302020d520b5c16b09c104064a28101103a01cc330865510fe165c27b88c91bbe3c8c432819f125904064a2810106c6022c044836f129a224c310917483432514428887f0b460214044822b03421bc414c41a1811602243ba8fdf1299067e04280891fde3f843b8410180e604042c888510b1624b2080c07311c207ec08041839efe14c20bfc089129a022c7ef894482d7124c471407380e605ac0bf894d00e605ac0bf84ff120505fe0bf84fb09fe23a20bfc8cf10e21f7432f90e3111215744058de70d461e8a0b5c07311a223bc286892080e701cc077c4d7000d039e27a84f3100101ce4a280e7103a24744a680a72462224c3108177129a021c0458085011216f4076917511920d8c05580731dda330a076c08b010a022439f87451fbd039e43f891d09ea1844072c94d0c86022c0448fbb128901862da8060819300e43ec8d90814347c4120405580722ea409c4041908641cc91b896c806327142818bec8027161c2c589b6800f004c072805506be197c71f8639094a180c2ff86290cae12bc55780071cce015c70d8ebb078a032440691ab04c21f9c1a48226800f38fc003805501ca197c31c8629094a12bc09a8aaf078a039c0cf80550cbe1294557835f0c72195c2ff860301ca010401881831c7e0e4c050810720b6123c77d87e70542089a073c0550cbe0d7c31c86570c5217fc30180e5000e38fc33680cf1c0a028411390a90f9d039602a835f0cbe039407384ad0aa2195a073c65f1109039632f91490cbe00c486b8041094a12bc07285171f92174c5a540e58cbe21a401890d7094a010479a80cf0846139428b40a1a1ae098202ac9850082197c86b870f0a2d012625a805300a901163f6834e8083197c297870f049607ec0c183931c7e197c5b08007091a2c1c3d2825f0f9d00c632f88851c89001e003865f1c9228e4387857f146d001e71f81a10cbe049472480410e1e05fc003804505f60124018812d19da1c040508a9315022a6c32384930bf902860d0870f0cbe39242bf8a7f152a21cc05040318062272a050c647047501260248e40808b38fc32f870f149639240224049800e2282018c50d13a9001e32f910703420494003865f1c921c3c2628031091a2a242bf8a8a8063049c0d98e3f03420d7c0188125000e197c72484c51bce166c0248a39149a2a2c17d81af03f6026c0508780809306840938125000e1c3c26280490afe2a22050cc3302c630a2024c0490cbe379c2cd870f035e026c2bf8a370dd62a62024c70f1c7e15fc52540458afe2932003c70f000d010631186271499001e072800714ce197c2bf86390c5229a2009c65f2291001e71f83cf036601140c081831c7e0ddc6828013070a346c0768041000e343407380ef054e1bb468b400786ee38fc0c181b3070a01146828d1b01da001c14281811ca23cd46898c5301de0b0c15981b6800f0a1468d8181014232ec0738d0d1ca2344c16187bb05d6001c024803d0dfe34ac371816b04a1039e65d8d1b04523a2c47d82b4808306cc11e8d0d0342010447f85050085010607285b71245004e0d98045002601047bf823d1a1a130c697847d11fd0106022801305da06d40d9804500260bb402082851a0a060462980e701de0abc65d80990d2a1a2432d404180761dac6298041007a34341548cba83670ed40d08125027a38fc0d98a2e836b015c75684b4836738fc0d0850514a501160c1817f01ca04940d0865f1c7e0ddc0eb838707261bf40fb81fb008a)) (q (ReplayFast.packedGroup 6 0x11940a2410f8b7a2f1c30f915305ce1bca072c06f016e014456a88f117ea2c54308807d05fa018c1b18bf30b3a16f40728bf1001b055c00640e58c3a4334379894a80a32c54308806f016e01f4321811905fa13d40f18051038207141b1836906ce42c4463816704f2018c4808c030b3a16f4235818b01ca14ec29e812f02560ba4284810e80c70bf446382812162461c2d9892706b218ac0318331022643cc7d9908b0246223a0e2c6430486167478041c183c613d40e083810e3601cc56d41c182320222028c05115ae162c511405183c613d4308807d0c860bf40e085a50a9e014477787750da20d8c85888c702ce09e407d83351355070627a861117f201cc38d80d714fd02de03e8643023202dc58d80bd15fe01dc30781bf8e1e2c6205bc643023218440e281bf13e213d405b870f17dd06fe08c86430c2207140df81c0838b2e2c03b8bf4838316a430887690e36046407391110e1e2e120dfc1190b1602dc52b41198232070403781be8387162c4d441c1a1c604620dfc07d037e070408c836f18060bf446382790b7a09bc5fd85911bc9070644b8f17241d06fe54281190b0e0934040411981de012c08c81b395622fea08cc0ef00962c6c5ab8a0702322b74542805f12b2020404b907f1755046603e80ef009604645d585a7112e16cc58d8b5705f61ccc4c88e2b150a0c1c114858721e6020208cc11900fa190c077804b0b22483c5ab8b1b0ad6300a058c0b114e503d630685410a860f7407a41538afe054a0d7c09712b106ae6ab8d6a8007184423380028343169c129419996ea367a0cac6471999063e3f6817b069d06362b481850f3a221a080c1c5020106160c6818517b906363878090830b162c53b417f8c8e3d7a02ec3cb00b905be24e83b682d718b44b840b5816a27620abc2370a8d02d617e836f06ae02d2070c5b11b2d000e00180e0828f000c337414580060e9a099c00307c5043e001866a8203000c73e40f180061cea04fc09f15860b9c51540ed84560612073c0e703be07745c140e79302078c4d340e597ea09f45c5408b8b4e3f92044d1cf23862ae203ec04b180e48843878bfc80ef16a40f1808880cb1414545405f8b0e2a12026c35f06e205c402681ab035a09fc8198c62809f1db434c80111366013c4cb89c30c8a01dc308876d19d60ee403f8ffc809f01f4008861900fe017a008c76d00222624330804f06ba41ac03e404f8cfe022c032804f132e254c27b80770c22270c2d086450c9e1b440cd812709361faa045c76d02ee3f143b640658022262433086e6802301f400889ad0c8e01dc0458065246e254c27889c30b3a04643c085f105f217e430886a70f061da43e089c70fea28ec40b4065811616cc4e18011135a191c03b8611132e45ac03288670eea422405fcec10101022e4b782e51386167400889ad0c8e01dc1bb861101ca265c04580e70c9e209c54682950e461be4384836304f2444414d8307031a02fa073c011135a13c42a989528117022c03b40e592de01dc045807706ee184400889ad0c8e13bc41383631386167432786f9155238ac17283071b96045c13c80bf92a60be40784011938e004403ec9251375004647580111346187c4e1882b0a1e25fc00dc8ad22a500461bb80bf00221b8405f80110b660d6432b849b07b2006c291802d1f89004605f835912a601f4321807706ee18444cb801109ee270c6ea87750c9e4684391897f05fa3ffc040862d024a0d0c7548363035102fe4a9864300ee18444b782e5028e265c08b808b84562592044d1fb1799021e58489e3012e2ab2042d17f0b25020e8d5845480e71914339406d8636464a006c9eb1f65000e025800d00e6022c04480030de21dd44578fdf1149000e039800d1062000c42e8085011216a41718296801b000c036885b00da00340018087010a1f340ee812d032a1b3c39090df104901b6006808501120b9408786f70e3e0e040ee87c9010601b403b4083845601da036c61105ca0214044810f0dee1c7c1c086f51c56051418685f5031e06ba006c06d104601cc3ff80030ff6022c0428089021e1bc43ba80e68007000c036882300e622bc0068909010e022c04288e909261afc0ee87f28007020c00681c1017e1974072800d010e022c04480ed000604cc278810082670034045808911ea458427b85cd1165000e00680e5017e19748a781330f1603b43a4878d0da21e0c0398157113a000c45983591e45055e00680e5229e04cc3c5876701da1dd4043808b09e213842f4859d0f5d04ce006808b01123f7c076c8fd0a1a2372073cfdf10350396006806d10161434403408380da020c411806d001a13fc405408380e60034043808b010a020c48488af03c61afc24988e8810713d4006914f01063ebc36884ff10e21844327859d11f9020e006807309fe2272006c0e5001a02fc03988af010619744908faf03c61b3c39090df10ad020e006835900da039c041892081cf00341ac80e5017e463c2e6859709ee232a072c00d00da208a041c6571bbe039c2cb40518c1e458a008c4f710cd003605f806d06b2020c07280ed001a206c462891909ee165c8c7400d86b2190c05f806d011602247ef878d0f161e0c368874902ae000c407865d20d6204c2c587f680071674008800d0006021c0458085011213dc21d8ff922c2066c0cc81dd077e) (ReplayFast.packedGroup 6 0x6e45b28b2905f60d8c06880690682032a034c661125e0e141558afb152e09a46b54061972a243c06e8b9480bb16f4321837b22a6095c38d871f0bda1e1433e831280372a5c1bb801500ba0d8c1b2801b16c9017602e8ea880370bf454b82e7003628441ac834d04f230742c380810c5a018438d80d5137501863c287f50a6a2b4a00dcbe1183a187c28785bd00362d9202fca11025a26ea02ecc1d0e32375440b861f17c1016e003805d17d6001c02e805b21c6184402f8b05172e01cc38d87a109363f6450980d70325017e30887a10b7a18ac2ce864505fa017a02ec59d0c8a0bf45e9805d181a18ac2de80bd0c221434008805f89362b4c7ec853513ee02ea02ec05b0096302a02dc64500b630845f1808b1775016e025850517c101261ed838a801b249c17e800c805300a45be858b14a900a6387804b16fd001e02484d7000e00a419d804909ae423c300863e80b3189c2b24049809601243bd80590ca21b9a02cca73046a0164269886303f2012c3bd8049809241fc72384d3009601542c589dc80ab302c5f08505184101261e6920507ca154c03c402b809629e2014c06100d2016c0148667002900a602d806100ba01a424483cd00520054248924109ae47dc01590d70ca20c52015c3cd0052016c0348061002a135c02484911e5d00a603480290e1e0d0c03d402980c2017403482f1090e122423d8015047a490484784d7024e04d409b849d0ed626bc02f802b034a3b441028055039a446c10e828b0052010c21b88fe80bf018402e848700d20f3424480152482423c26b89af026e1dac093823d002211ec0378855215e017c1778029847a004417887a1162a183c2bf830d0b4a087c3838e2b04b200a433e817f0f9e16e40a885e280df010c27f88fe80d3438c02e848700de01840b590e3240a016e1e683e500d247cc02d831680d3228c03083cd1e962042030c05d090e01a403084d70dc101861e688c11c8e0534030886280d30d741e685b508aa0174240848905fa47040bc88f905021f6c0c7817109222b1c5de405d879a01742da8bc31cce020c20380690811020e041805d0b6a2f0c1e68ec51cce0222041c05d0b6a2f0c05180a9079a1154762849b0786106c39b817900710176041866700ba41fc0b5801480bb02341e6808309363fb404d85b100ba0384713802d0836448a04dc0830cce4812046cb0d0479022670b84088107020c058806e81070f34920908f093a020c0298e670ed646bc228408389ae0f34207406f80de1dea03ecb13025a2802034c3cd07ee1bba02fc08d01050146315863a8023017c387805f00d21364003801100a2295c02f84d9000e00445b08583170d01a602f80ef00fa00445bc850517050146008805f01de2e12008c051002206fc02f40518b1628cc008c0510a2a039c008405180be01a4028870f01350146008807d00be022405f865d09aa01440748cec817f06d45f8408980fa004404482e50a1e2fca044cb6100bd01a603480110462152c1428377020208f404482f10676356204dc0f316a5004605f80e500222fbc034c58b14f9004603e80bf06ee004404d836101ca190c03481e7018e14145a28bc905f60d9448a8e390cf6049c38d82290b562e84055856f107d031e079807d0b1629c204dc0bf00fa10dc56a406980fa01a402f80110136152c0b48482813726ac034896b01e625cc4bc406980220a1404d898d246e01a204dc96b0022266403e805f0a0a269c04d882f1351026e4d58505134e031c02f842b0b16026a063c5a100be000c063897881e703cc080c0c700bd03ce072921917dd039e14280a700210396387805e817f017c1bb8142816f0f7c0db405f809606cc542805f0b66161c05f405f95ba004403e8c030b7a017c05b80dd17160b948a9861f179d02de02f807d18062d5c31088170f821c0c05b8adc80bf0044053836300be06e406ec105014d017e1b1921b00220d6c17e834d225a037402f808081bb18b41a1832e816f421c58d406386b607c48a6405186ca1c0c38d8f148023018c0258051002202dc38789a8816f018c2a5806983860492031c04b00c604640a1805080c70144031806907a2134c431406980c602c40284063963601f408c8b8b140e04b40ee918516ae1ccc3218897175606842d3872304aa0bd48888363059a2b72028c051016e018c53e80bd02322e0c0348bef105a217a034c0bd00d2471c4fc822915aa25442c38bf080d304645c187030e3620b4754406380fa018c05b8b1500d204645eb406985f61844310864309ea04640f18365230a477403b850513be000c1d7848b0cf604bc095871d0e3e1c642cd85a50a12142c034820b04521c346ea8dbb2316051c2e185d70baa040435b80dd04ce03cc04a80e506b20bdc15f40e595ae43cc56c40b780c6014408c8af9166e13b45a88a470c22035c38d807316a9018e028811913de272c17389e7140a143c03e405180de014450389cb0b161c3c501405180fa046403780b7162a18440288b8b13e22ae403183631712184408c859d0b7a252c30f8b7880c70bf408c88c700c62e2413c8b850b3a16f429b846a80a301bc05b807d05fa04640288ad501ca2fbc08788c717e609e419a878d01ce147c53e410f80a203945f78b1500fa0d8c5f985a511da184432185bd021e3bbc2f28257129607840ec82df0c3e))) (q (q (ReplayFast.packedGroup 6 0x2ce27f8081841601340e1817680c702ac03181770a42036c0fc808680e308042089160808302cc08f8083246e01041ad8071027a16f40418645016648dc1ad8041023e01c409e807d09de02fc30887970ece02040b38ddd09260412040c041016648dc041835b023e01c409e807d09de191405f86110c9e1c8c089814721be075c754836310d638ac859824f23fe020209ec0bf0b6604f427784130c22191443587af1c561dd42c98de30bf209e418382291d7d04f60c8810f018e143c00681a080e302cc05f8083246e01040488b0103ea191403884ef229504b64f289eb02a1047e059891f0385039623e8100818f064417380e4816705dc1ad808700f600440498605076616cc0648adf12661562043c177040d01ae90285b306ba01ac340811e80d7481448f806a80172b7c6c64009801600241aa859b004e47040e38177005e062c0bc8ab7018d002e00481c7001600bc0c58179018e0624051400b86ae07ec0bb800b035901b62c3814680130d541ab8009065a4704036817d02f6021c1ab832d00da0dbc2db814922363ef2043d1c102f605f41ab8ab314b24812004c00703020024043800902d200240c0804f0682013480381a5027a02cc65b4009804e00240c0802f025a0604017804f106a0132004c6110162068407580fb045600220fec1fd025b077c3088ced1c5604b404b902d0c86048a0fec0eb012e06820fac10f033f14340cb412d9322043a07cc4111f9d002e1af81fb0cc20d041ce865701f20abc005407d8b7a043a013c19f024e009c10f891f017e013c03e812d0436039a013c1270fd61814300819f0f22134c1ea90c503fa07d4013804f0ed6075210fd0c5000e049c1238661071e16dc32b421d8b7a020a10dc7eb0a1a01e2109c0f3025a039a108c079095d050e0cf81428387070c105c10109f60412104c07900a900462738010840f13a4008420189d600420fcc41b002105ee0bd801083df107c00841ed883a00420bec17d002105de0bb801083d7128c008404586ae01120e7c4ef061105be1e5816e835310bc0d441c186b228c205fc8d901e602fc0e0800d02d107061ac85b30116020c6f7816b039e143a0c9c5050179059628681a4817f02fc048415788fa066a05fc587017d054649c84ac817713bc22740598fea250440b405381da02ea025c01701c900be003815109ee07ac24d8165005e0bf47d9804b003500be003815109ee0394003815109ee066c0d082fb032e055c0f5804f103e0d048329185025a04f4380819119c21c141ab8249160e1e6c02c83631e4a00bc685805304ce31320a8c00703d6126c0a88fbd03de006a0bac58b0035059600381eb093605447de920482af039c27b810e82a3001c0e0412b805229ec1b28a44822f09bc00d40d584360282015c5050055026e079808b817a14140d2408383da055c04d811f01aa05d400381930256020c0b282e5038e1724308808b022d035606a815103ef14340f8cfc70021022e115808a8097012c47b401b8096006a03ec04b00f9021e0258086809f012c0274031809600c20f7c04b139d07b602587a683d7012c44b41e9809620ca0f0c04b0c91077e025884e83b7012c45d41d9809609120e7c04b09b9071e02590f6838b012c4b641c3809648420e0c04b23e906fe02588428373012c46f41b78096253a0dac04b169906ce0258bd8834b012c58941a180962d0a0cdc04b1611065e0258ba68327012c5e0419180962dda0c7c04b1765062e02589d2830f012c4fd417f809628320bcc04b13b505d60258a1682d7012c581416980962bf20b2c04b1735055e025894682a3012c5f4414d80962a3a0a3c04b154905160258ae6825f012c560412b80962bca091c04b15ed04660258b5e8227012c5cf410f80962f12082c04b17d904060258c1681f7012c5b840f380962cd2075c04b156903a602589f481cf012c50d40e5809629b2071c04b15a103860258aac81af012c51440d58096309a063c04b13c502fe0258a3c8177012c52e40b180962942056c04b1401028e02589ec812b012c2c88842811b012c83940838096023404185b30096020c1ae8def0f4d020e025808318260d5c57990f70b921844045822b01362acc5e0897d142e2ec406e8b6f03122564277809501c6004204dc04b011b23cc00d408b80962a82044c04b02d22bd400d40838096020c8e081670a2a029c50b8af3009e172409680fb154203ac36540838b92012c5b78aa100961454053884d15e643dc0c4404180960102040c04b155501ee0ba801080f3126c008407385c60b9c55f406f8b7a104c6ee85f70b2501a61ad82c91e8101867f6801080bf399c15f40498792012202ac4e5002101367e28010803730845f080ad00361414605401b80362e54594805510860d5c6f786611842190c0268a1100c2059c02f80071771017e27b8ae5205a066c0cb8b65012e075c1b788f900be2bb2030c04d00362e541ab8def130a2f842608c21009e2ca402a8a110936210c32191c109d62d9440f902d027a13dc0b28bb90322061c2228cae80bf0a84863401b8036308202ac05f009b3084026801b1729013602a8377009a018202ac0a7009b013402a4061972a0d7c5948aed009e018433081fb16ca0bec54b834113f20e6438083630e0a1e6c5f0404d83f619847df804d183a30842de837700c2) (ReplayFast.packedGroup 6 0x1ee09380910a72481402a80bf02de1044042406d81ca043a01fc03f0335015690283d300aa1984269824715c23ef202ac091240a0f4c2e5800700aa155c2ff854300da097405a83410e9501c624e84ac80db46d402cc1c3041101567a590591c9e48141e981c300f201848f887151d9623e4317404b828a14140714049861608a40184045814a012200bc179002e062a01fca1f00960682011c2fd0b7a190c32787690d4e1e3c391807b0f821e0c23d911104523ffc0eb88e70121005e017801701450036093807f0421002e06984fb016500268718285001200341ac89430062002c316836f11f24704346802311ae00b403e803f13260afa011c36f001618b434683592382438c1428009001a250c01888f9004624c43f581c280470d640e48023007f0a841c64023873619840e1400da1c6002c00688f905020a9470680a1038601e2005c03f0046007c871836f11f22c041428009010609e40178359128606a42ff800b022d00fe871803f00d6070a01fd0e311f20a14004828123820d644a1817d177900c6020803f06e20d640bd83510106036413c80cd008a181c3048031005e08042088d8d22c2006a01fc03100820164301860700e200fc17e806d0c12428c02a801b010600bc2088eed236a15f4580885880e302dc01180590c1200c4054807101b602bc0f780b1056901c602080830c120d64036801b00e217ac15a80f707360d1c00840718c1200c40178279069601c205bc04100b218243fc81ef00a902a602c8609008200fc0f68054807f17342da83050c120d643ec803f01521fe415e81f901630d2c100406d8c0e363202cc0bf00da020c05b8951003614dc2ce85bd0c8601043088031005e0d647fc858b0ed209bc3c187c104f2016447c8621016102ee0bf8505015902de04180310122054c00d85b30c3a16f41ac8f7507ca430c1eb83c7056e05f413c834f22e20422036c06d0156254400d40b380f238ea036c06d01210106059801b008202ae2c58146808302cc00d8083037e071c05582fd0b7a14dc3078031005e0d6414280bf0d4e1ebc3b4867710b209bc3c18dd50e3638ac13c8059118e17c430f8363060e00a40dc825706fa083423282e9008102ae05981bf015502ce05f80b300621844321802f06b2020c05b80ab0ed21ebc17e800d0f821dd47ff8090816f167404140b3817e020c2ce81c70062039c089802f0c223fe4055878305fa0034048810904f2231c1b18eef03ba013a055c031017e00bc05581c70166084c02740ab817e00c401786110c8619dc71587af0eea1da43e080ab06b2020c0439063009d02ce81680fa815700bc07380a3000603a2052c6430201024e81680b0810f17e417c85f105f6016407d407d8392469201cc68106e600e2037c3ad096101a60ab80bc809304640c4814c803b00c400e804900d208a42aa860701e901a603485a900de248c031406f83e2001c03784ef03e901be0f8864700d20d6c03780f3022618448f7864f01f60bf403d406f83e201bc308816480f70b9439186f900f901be850866303e2191c034835b0c9e1be40378127151a05ac18c8dcb06c624ec03d406fa14207c432387af0eea38cc0248031003a0d6c0438fb702ce020c03781f4810f007c1ee89e5096a15642938b328103024c10040498092018a03dc16906ca05aa024c04900f600c42db407d962e372a024c923009101ee3288031011101a60188069143e002400a907f00620d6c0048123025e076c06b8091219a12fc1b180eb05fa0d3c1a6817102e6411430b40698062035c004812f0b4e0bc403d80eb01c20cf4034817709de000c091406986b601a403e830304b6364a03ec3532256364a03dc2fd0062002409780d705ce0384091808300bb169c1ad805d06c60d3c1a6816702ee09e405d400980c600c409180090a1a038a00ec01d1246029a031c031014d01260188014808306ec3c340318106012403d817700c6247c018850d022500c603d81770092124c01880410036018c1b181670c1e0864003891f021e01f430f80c722a50126018836300f605dc08281cf000e065a018c07b02ee05c40b38063123e0074020801b0062124c2d2808300920bf44638279014a02ec0cb404980c6247c03d81770062124c08280830b7a010400d8029092e12642fd85ef036a0d942c5857f0b3e034405f820f04661de2018c063123e01ec0bb8167003a010400d835b01020d348d1860905f20bf401880490106191c30785370ec21d8c3e18ddd010d012605585cd0092148a040c063123e01ec0bb817102ce0074020801b04f2020c0df8537014a02043c587671bba07d2052c2810b6a02ac2e683390092115a043c10f00fa06448c581a080f7018c48f801d06b601ec4d08087019200dc05b4087806602da040c595018201f203dc60900c6247c00e835b1c1e0a0406180a505dd018e1ad80b302ee01ec2da80ab0d46198c3cf82bb00c501ee059808702920d8c0598177027a14848e080410036078404180810822024c8da8eed1cb21fb404881ef002201ec3008605019242ec2be4149816605dc1ad8148827b02cc0bb835b0cc63efc09e8149823e0d3a09ec04100360784059817701020d6c1b1813d054e0d140d681c1010e020c2088e59012218b484e90ab084504f60bb835b06a6047e3048010816702cc0a6804102e9)) (q (ReplayFast.packedGroup 6 0x1d2a013c3ef075201c2006c027001901ce0138aba80db009c095406b804e01ca034c0270c61019e01380c480c7009c1ba4061804e3bd202dc02712f501660138ebc80af009c0e84055804e3da2029c027233d014601381e480071af4001404f804e44ea025c027223d01267098002808b37fc00140438c82000a020c639000500fe32e8002807b18d4001403b8c56000a01bc027171d00d601382048067009c0ff4029804e0bc2012c63f0005008631e8002803f18dc001401d804e2af2009c027067500463878002801f009c0144009801e049401380091ace09cc13a8d9f22763212004c0030012135c6ff4009800600ec00180271bf200248039147000200446cf90d11d7a36fc1ba856106220072008c00f04da0492004c021003e0024008800f024a0d647079045000209b41348d9f2272359a008c025001e04943038037108e004a004c00316c2002408f80030c522d8469e8009001e00dc8588e0f00221814170912b06520c3c6908111037a3b5409f401f8006007c5b0800903d6004200fc027006600d412f8305003e003c09280372162447c17b876b033100d60018305006a00cc315803d001207ac305870f0a9100ee315803a807b0c04001403b8006135c31f4021801e00da004c009001f000c0078c85007635240b180208077000c013803b0396003c64290af1da233ec0b08dbd09b2080c0018027001e321467d81611b7a136401e850700a100ee001800f190a34840ad802189ae36f2007c00f1a9200b46de815902be34847438cfa801f000c007803f004e000c75d8e6704062864028400f8006009c07e8e671d761ad4787876b00ae33ec6908d67004200ec6d98155021a36f426c83fb0406442c6da825b001e0e840008dad062209a4099403d804e01d40218d490082012466d8eb91b3e011401e4049804e080c0d181a710a60882021c07502ba21dc7558cfa807b00f437e8d20807b009c101803d01be01d409d8221033a010c69e404580ea2dd41388e511acd010e0138eb91b3e06f4101818100ce28bc51382df05ca026434886c101e213f408d4041800600fe26a80031b7a1ea401f8cfb1d5634840ac815b190a3aec6a4403f82be05840aa8d49190a1ad46904037804e0274440402fa1fe082200bc079005a2abc00b8210805b135c00140158006135c0018027028201e400a8135005a0d8409b802f0fa205dc100402f8006009c328800b006e00ac314862b159e09841e788d3042e245c2948ef51d7217441f7814f0e962702015c65100f20354015402d9eea04b2015c223057a00b4008400b804e2a8c2ce83ed14f6297c51f8611005e2a440038a6f0016275401584fb009900ae27d81768017042c3bb81e309f6002c015804c8063009c11e8043013e0bc46b0402f8286000a015c12703e5009e0778002801b000c1178229067600341ad81b1014e254402d8c08801b08bc115822906760bf41738611004e00344a881e51812437c322859d0e46193c00389f6801b080c11482f111fe275c00687ca804f000c115833b03620d642c38ae28047349425c8dc0801300244d289b480131434004401d830a2d742828b6c803712ec0c2400d800618a429f81292015002627f899a8007006c0048003001a001c0c8400d80060024097800d01d200a40fb8112801b002408986430b5e05ac27b8ff90dee014a001c00d000601e47de801d005e001c0018079001a077c011806903b201b4308864307a6193c256872300fe07a488840238136001c0e381df003a00bc30886a70e8e00ac00e8123020201dc073401d800607c200ac08f0101000e0e280030c2200fa001c0150006059200ac007004e191c082810f09de0c641b18023003a039c00a804e8047124c32a80830432059c40a4003800e009c0188647043a0034001878f0a1a065c0da847d010606cc0118655100500fe01f81a4804f009c071403189de067a00dc009008100360048041001900560ee9002801b0054004c009001a247c03c84d30fd62abc00bc04d02fa04e2004c00d002e00242c8801b0a1a02aa00bc009002e009e2868122802f005c06e8044802f01540188007005e005c323800d004e077c0cd81870342024c0fe8958808b003433081fb0682060c06540178012005c01fc50d01e5005e00680270b5e13bc00b8647156e024a00bc03100a90026004800d00aa005c018c62d0169005e07185a9034a06d417d81a50c8e19840138781005e13bc0448196801306943088647001a009c1ae891f012a020c01780ad032a3fe43c087c10f060024043400d800e02340e38083002e02fc1ab806b001a1844031802f0f5e1dd43b487c10c9e1c242de8087004a070c104804d02fa00c420882291e6e0c2c00d81271ac62b7a006c61100c600bc3d787750ed21f040db8059010e070c031802f0c22193c384800d009100ae01780610176070c0258209012e03e200bc1c5000e018c03580170c22026a00bc02f007e01ec00b80f3028e03ec0d780e6802f01ec045802f0c86193c37c8045002e03b4015403f807e190c087407b81c60514282812280d7015431680090169018608781970a0a063a02cc1050202039c2ae80fa80ab018402a806b21fe0162030d20500aa01ac1ae81c320d601842e2803080c3481402a83d300f20184003808d1602020c4f98229047201ec008808f1399) (ReplayFast.packedGroup 5 0x5a0014000803b008100060028007000600040088653007e006c00c85050a1a242c03c8211009a08242568aaf215e04541d587d30fc61f1c015802f005201cc009400180120002001c0010012000c09840098b16002a001c001007e13e400780010b4a183c0088653007e006c328801903ce162c41d8a6109e6002427f82ff03e2013403c806f02fa035455780388003004401f8001001e26745d28be3161e2f4c9148a7509e6190c30881e70d35000601f8001137a14144d84001807e006400184c5017a244401b8a890172303430882ff05ce190c00e899504ae057c1b180011519000e01f80190006303401884fb0422005400b4003807e000c01f81930c8600fc3088505151202e45d782e705fa00744ca800d00a100765d789f7001b01746044001801a000200dc03d0001006600f8000802704844c186d48013190c03a8505132a003a002c0130001000e2828036800300b4024804f000212dc00c8065008a002423880268003009401d8019008a0024001806b030a01a40008d9d04c20fe42e58529000a368a000c0450ac609840004019800600a2004c0450092002403880110032009c23c80530006006c02180250ca2194c30185ff00ae155200dc04f000601ac11e81ab0a3223fa00cc003047a013c014851911fe359402a8d58800701c400c8003200e052c08e90b080333be4001c05f00fa000c029804b06b20074294807b00ee049430a8033006a07540ce803f06a6180c0104003800601142e54003808a0064013801900be01f403580cf01b2018423880091aa6000c01a800100ee053c02d8046800711c4001401980be01f400080450036016403580230cb2006202cc07d008a0d645d680010036017c02c806100c6019a011c06b000a008c036406380b2040c083814f0012018c01f853280c7013c02dc51900b5017e02f805900c203fc03180678c2a231c30180248037347c4668dab003636ba02fc06700861944329805e80cf0094300816d008a010c03f83f50092013c012860300fa01ac19f8a411e1e429c025818d1a9a019a03fc447004901f6038804504c101ee0e681d300ef053c092406b808a01ac005858b0022306a038c03b004901ae2c3800a80cb36740328009008a3e242ed8db880cb17846ce4055896e01a2027c04500ca0184027806b00aa0022035c47b0cd9013e027806580e206140328a9f00e2061403b904500ca368403582150bd6010a03bcda100ca09b4000406580ca002a03ac0690a0a01ca038c025007601c42e58dc10abe15846db80010c660fba038c0611b42176c2dd406786c6194c033834d04c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28824 : (runProg 6 (evenMask 217) (s28824,get4 s28824 0) p28824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h52 h56 h64 h76 h84 h87 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4079,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z806 u76 76),(R Z5027 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1859 100),(R Z5831 u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4308 u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1054 93),(R Z5167 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u100 Z2057 100),Z6835,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3339⟩,⟨⟨(R u71 Z367 71),Z4641,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5345 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2405 47),Z7188,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3563⟩,⟨⟨Z652,(R Z4830 u76 76),Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5624 u107 107) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2668 52),(R Z7592 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4118 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R Z5064 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z5862 u127 127),Z1919,Z1919⟩,(R u57 Z3031 57)⟩,⟨⟨Z287,Z4450,Z287,Z287⟩,⟨Z1106,(R (R Z5188 u84 84) u117 117),Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z6892,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨(R u65 Z430 65),(R Z4671 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5399 u90 90) u117 117),Z1375,Z1375⟩,⟨(R Z2480 u64 64),(R Z7252 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3618⟩,⟨⟨Z683,(R (R (R Z4872 u76 76) u107 107) u117 117),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5717 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2780 62),(R Z7693 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5089 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1954,Z6725,Z1954,Z1954⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u7 Z314 7),Z4535,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6928,Z2242,Z2242⟩,Z3441⟩,⟨⟨Z515,(R Z4707 u127 127),Z515,Z515⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5459,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z7398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z4897 u76 76) u127 127),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R (R Z1738 u36 36) u42 42),(R Z5748 u117 117),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨(R u56 Z2832 56),(R Z7765 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5139 u84 84) u107 107),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1987 7),Z6793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1193,Z5292,Z1193,Z1193⟩,⟨Z2320,(R Z7043 u28 28),Z2320,Z2320⟩,Z3500⟩,⟨⟨Z561,(R (R Z4762 u76 76) u84 84),Z561,Z561⟩,⟨(R u126 Z1546 126),(R Z5493 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2620 52),Z7518,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3733⟩,⟨⟨Z772,(R Z4946 u90 90),Z772,Z772⟩,⟨(R Z1787 u36 36),(R Z5805 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 (R u52 Z2897 52) 56),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4088 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5036,Z811,Z811⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5839 u117 117),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4339,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5172 u84 84),Z1079,Z1079⟩,⟨(R u100 Z2069 100),(R Z6847 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3353⟩,⟨⟨Z386,(R Z4647 u127 127),Z386,Z386⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5371 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u47 Z2409 47),Z7204,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3570⟩,⟨⟨Z657,(R Z4836 u76 76),Z657,Z657⟩,⟨Z1640,(R Z5628 u117 117),Z1640,Z1640⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7604,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4127 u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨(R Z1923 u117 117),Z5963,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z3046 121)⟩,⟨⟨Z292,Z4463,Z292,Z292⟩,⟨Z1114,(R Z5201 u90 90),Z1114,Z1114⟩,⟨(R u106 Z2171 106),Z6896,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3412⟩,⟨⟨Z443,(R Z4679 u117 117),Z443,Z443⟩,⟨Z1384,(R Z5406 u90 90),Z1384,Z1384⟩,⟨Z2500,Z7261,Z2500,Z2500⟩,Z3633⟩,⟨⟨(R Z700 u110 110),(R Z4877 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5724 u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7729,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4171 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R Z5095 u84 84),Z924,Z924⟩,⟨Z1963,Z6750,Z1963,Z1963⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z318 71),Z4547,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5264 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z6942,Z2261,Z2261⟩,Z3451⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4719 u117 117) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1487 93),(R Z5475 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2556 u117 117),(R Z7448 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3677⟩,⟨⟨(R u71 Z733 71),(R Z4910 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1743 106),(R Z5790 u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7829,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4251 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u52 Z974 52),(R Z5143 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6802,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3319⟩,⟨⟨(R u7 Z340 7),(R (R Z4619 u107 107) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1202 56),(R Z5297 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7067,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3506⟩,⟨⟨(R Z620 u29 29),(R Z4771 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1563,(R Z5499 u117 117),Z1563,Z1563⟩,⟨Z2652,(R Z7527 u28 28),Z2652,Z2652⟩,Z3746⟩,⟨⟨Z779,Z4959,Z779,Z779⟩,⟨Z1791,(R (R Z5812 u107 107) u117 117),Z1791,Z1791⟩,(R u57 Z2936 57),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4096,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z5045,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5846 u127 127),Z1871,Z1871⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4362,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R (R Z5177 u84 84) u127 127),Z1095,Z1095⟩,⟨Z2083,Z6884,Z2083,Z2083⟩,Z3372⟩,⟨⟨(R u1 Z398 1),Z4652,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1358,Z1358⟩,⟨(R u47 Z2423 47),Z7220,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3609⟩,⟨⟨Z667,(R Z4853 u76 76),Z667,Z667⟩,⟨Z1646,Z5633,Z1646,Z1646⟩,⟨Z2735,Z7617,Z2735,Z2735⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4139 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R (R (R Z5079 u84 84) u90 90) u107 107),Z882,Z882⟩,⟨Z1928,Z6031,Z1928,Z1928⟩,Z3071⟩,⟨⟨Z296,(R Z4518 u107 107),Z296,Z296⟩,⟨Z1119,Z5215,Z1119,Z1119⟩,⟨(R (R u106 Z2186 106) u122 122),Z6903,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3422⟩,⟨⟨(R Z462 u42 42),(R Z4691 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1390,(R (R Z5413 u90 90) u117 117),Z1390,Z1390⟩,⟨(R (R Z2504 u110 110) u111 111),Z7295,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3644⟩,⟨⟨(R Z704 u110 110),(R Z4883 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5734 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),(R Z7740 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4183 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z940,(R Z5100 u84 84),Z940,Z940⟩,⟨(R Z1972 u110 110),Z6759,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z324 71),(R Z4595 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5283 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6964,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3458⟩,⟨⟨Z547,(R Z4745 u76 76),Z547,Z547⟩,⟨(R (R u93 Z1497 93) u125 125),Z5481,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2605,(R Z7491 u28 28),Z2605,Z2605⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R Z4916 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1751 100),(R (R Z5795 u107 107) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z5157 u84 84) u107 107),Z982,Z982⟩,⟨(R u71 Z2010 71),Z6811,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3324⟩,⟨⟨(R u7 Z344 7),Z4624,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5305,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2358 62),(R Z7072 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3527⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1582 93),(R Z5508 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2658,Z7571,Z2658,Z2658⟩,Z3754⟩,⟨⟨Z787,Z4984,Z787,Z787⟩,⟨(R u100 Z1845 100),Z5818,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z2941 57),(R (R Z4046 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5053 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,(R u57 Z3021 57)⟩,⟨⟨Z268,Z4427,Z268,Z268⟩,⟨(R Z1101 u30 30),(R (R Z5182 u84 84) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2102 57),Z6888,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3380⟩,⟨⟨(R u65 Z422 65),(R Z4659 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1368,(R Z5391 u90 90),Z1368,Z1368⟩,⟨(R u47 Z2459 47),Z7241,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3614⟩,⟨⟨(R Z676 u30 30),(R (R Z4868 u76 76) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1655,Z5645,Z1655,Z1655⟩,⟨Z2744,Z7672,Z2744,Z2744⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4154 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z909,(R (R Z5083 u84 84) u90 90),Z909,Z909⟩,⟨Z1948,Z6714,Z1948,Z1948⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u7 Z304 7),Z4528,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z5239,Z1125,Z1125⟩,⟨(R u47 Z2196 47),Z6911,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3428⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4702,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨(R u57 Z2518 57),(R Z7322 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R u7 Z713 7),(R (R Z4890 u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5741,Z1712,Z1712⟩,⟨Z2825,(R Z7753 u28 28),Z2825,Z2825⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4188 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z958,(R Z5120 u84 84),Z958,Z958⟩,⟨Z1977,Z6779,Z1977,Z1977⟩,(R u47 Z3231 47)⟩,⟨⟨(R u71 Z331 71),(R Z4603 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1184,Z5287,Z1184,Z1184⟩,⟨(R u100 Z2285 100),Z6991,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3472⟩,⟨⟨Z553,(R (R Z4753 u76 76) u84 84),Z553,Z553⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5487 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2611 u122 122),(R Z7512 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3725⟩,⟨⟨Z761,(R Z4933 u117 117),Z761,Z761⟩,⟨(R u106 Z1755 106),(R Z5800 u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u56 (R u52 Z2884 52) 56),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4292 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,(R (R Z5163 u84 84) u107 107),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6822,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3328⟩,⟨⟨(R u71 Z363 71),Z4631,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5319 u90 90),Z1235,Z1235⟩,⟨(R Z2370 u42 42),Z7114,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3534⟩,⟨⟨(R u93 Z637 93),(R Z4805 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1614,(R Z5617 u107 107),Z1614,Z1614⟩,⟨(R Z2663 u116 116),(R Z7588 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩,⟨⟨Z799,(R Z5008 u117 117),Z799,Z799⟩,⟨(R u100 Z1851 100),(R Z5824 u117 117),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u57 Z2946 57),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4080,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z5030,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1862 100),(R Z5833 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z194,(R (R Z4310 u90 90) u127 127),Z194,Z194⟩,⟨(R (R Z1072 u87 87) u117 117),(R (R Z5168 u84 84) u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2058,(R Z6839 u28 28),Z2058,Z2058⟩,Z3341⟩,⟨⟨(R u71 Z368 71),Z4643,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5350 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u47 Z2406 47),(R Z7192 u28 28),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3564⟩,⟨⟨Z653,(R Z4831 u76 76),Z653,Z653⟩,⟨Z1635,Z5625,Z1635,Z1635⟩,⟨(R u52 Z2670 52),(R Z7593 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4119 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5065 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R Z5864 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3032 57)⟩,⟨⟨Z289,Z4452,Z289,Z289⟩,⟨Z1108,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6893,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R Z4672 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R Z5401 u90 90),Z1376,Z1376⟩,⟨Z2497,(R Z7253 u28 28),Z2497,Z2497⟩,Z3619⟩,⟨⟨Z689,(R (R Z4874 u76 76) u107 107),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5718 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2781 62),(R Z7696 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u90 90),(R Z5091 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,Z6733,Z1957,Z1957⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z315 7),Z4536,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5246 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z6931,Z2248,Z2248⟩,Z3443⟩,⟨⟨Z518,(R Z4708 u127 127),Z518,Z518⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5462,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z7407,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩,⟨⟨(R u7 Z722 7),(R (R Z4899 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1739 100),(R (R Z5749 u117 117) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u56 Z2834 56),Z7778,(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z969 u87 87),(R Z5140 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1990 7),Z6794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z4615 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1195 56),Z5293,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2339,Z7053,Z2339,Z2339⟩,Z3501⟩,⟨⟨Z564,(R (R Z4763 u76 76) u84 84),Z564,Z564⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R u52 Z2623 52),(R Z7522 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3737⟩,⟨⟨Z774,(R Z4950 u90 90),Z774,Z774⟩,⟨(R Z1788 u36 36),(R (R Z5806 u107 107) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R u56 Z2902 56) u64 64),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z5038 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5841,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4343,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5173 u84 84),Z1082,Z1082⟩,⟨Z2071,Z6855,Z2071,Z2071⟩,Z3355⟩,⟨⟨Z387,(R Z4648 u127 127),Z387,Z387⟩,⟨(R Z1312 u28 28),(R (R Z5382 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u47 Z2411 47),(R Z7205 u28 28),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3572⟩,⟨⟨Z661,(R (R Z4850 u76 76) u107 107),Z661,Z661⟩,⟨Z1642,Z5630,Z1642,Z1642⟩,⟨(R u56 (R u52 Z2679 52) 56),Z7612,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4128 u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z875,(R (R Z5072 u84 84) u127 127),Z875,Z875⟩,⟨Z1924,Z5977,Z1924,Z1924⟩,(R u121 Z3048 121)⟩,⟨⟨Z293,Z4464,Z293,Z293⟩,⟨Z1115,(R Z5202 u90 90),Z1115,Z1115⟩,⟨(R u106 Z2177 106),Z6897,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3413⟩,⟨⟨Z446,(R Z4680 u117 117),Z446,Z446⟩,⟨Z1387,(R (R Z5407 u90 90) u127 127),Z1387,Z1387⟩,⟨(R (R Z2501 u110 110) u111 111),Z7268,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3635⟩,⟨⟨(R Z701 u110 110),(R (R Z4879 u76 76) u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2789 62),(R Z7734 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4172 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5096 u84 84),Z926,Z926⟩,⟨Z1966,Z6753,Z1966,Z1966⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z319 71),(R Z4551 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6948,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3454⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4730 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1490 93),(R Z5476 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2560,(R Z7449 u28 28),Z2560,Z2560⟩,Z3679⟩,⟨⟨(R u71 Z736 71),(R Z4913 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1746 106),(R Z5791 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4254 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R Z5144 u84 84) u117 117),Z976,Z976⟩,⟨(R u7 Z1996 7),Z6806,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3320⟩,⟨⟨(R u7 Z341 7),(R (R Z4620 u107 107) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,(R Z5299 u117 117),Z1203,Z1203⟩,⟨(R (R Z2347 u111 111) u125 125),Z7069,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3517⟩,⟨⟨Z621,(R Z4776 u76 76),Z621,Z621⟩,⟨(R Z1574 u29 29),Z5501,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2655,(R Z7530 u28 28),Z2655,Z2655⟩,Z3750⟩,⟨⟨Z780,Z4960,Z780,Z780⟩,⟨(R u100 Z1794 100),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u57 Z2938 57),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5046 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,(R Z5848 u117 117),Z1879,Z1879⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4363,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5178 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2095 57),Z6885,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),Z4654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2425 47),Z7223,(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3610⟩,⟨⟨Z670,(R Z4854 u76 76),Z670,Z670⟩,⟨Z1649,(R Z5637 u127 127),Z1649,Z1649⟩,⟨Z2740,Z7622,Z2740,Z2740⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4140 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,(R (R Z5080 u84 84) u90 90),Z884,Z884⟩,⟨Z1931,Z6175,Z1931,Z1931⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z297,Z4523,Z297,Z297⟩,⟨Z1121,Z5216,Z1121,Z1121⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6905,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3424⟩,⟨⟨(R Z464 u42 42),(R Z4692 u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1391,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1391,Z1391⟩,⟨(R Z2506 u110 110),Z7303,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3645⟩,⟨⟨Z705,(R Z4887 u76 76),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),(R Z7743 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z941,(R (R Z5101 u84 84) u127 127),Z941,Z941⟩,⟨(R Z1974 u110 110),Z6760,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z326 71),(R Z4598 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R Z5284 u107 107) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u106 (R u100 Z2279 100) 106),Z6976,(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,Z3469⟩,⟨⟨Z548,(R Z4749 u76 76),Z548,Z548⟩,⟨(R (R u93 Z1498 93) u125 125),Z5482,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7497,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3692⟩,⟨⟨(R u71 Z748 71),(R Z4919 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5796 u107 107),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z983 52),(R (R Z5158 u84 84) u107 107),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2013 71),Z6812,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3325⟩,⟨⟨Z360,Z4625,Z360,Z360⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5308 u117 117),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2362 62),Z7078,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3528⟩,⟨⟨(R u93 Z631 93),(R (R Z4792 u76 76) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1591 93),Z5600,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2660 u116 116),Z7577,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3756⟩,⟨⟨Z788,Z4985,Z788,Z788⟩,⟨(R u100 Z1846 100),(R Z5819 u117 117),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z2942 57),(R (R Z4047 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4107 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5056 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,(R Z5856 u127 127),Z1899,Z1899⟩,(R u57 Z3022 57)⟩,⟨⟨Z269,(R Z4434 u107 107),Z269,Z269⟩,⟨(R Z1102 u30 30),(R (R Z5183 u84 84) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6889,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),Z4665,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,(R Z5395 u90 90),Z1369,Z1369⟩,⟨(R u47 Z2461 47),Z7244,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3615⟩,⟨⟨(R Z677 u30 30),(R (R Z4869 u76 76) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1656,(R Z5648 u117 117),Z1656,Z1656⟩,⟨Z2772,(R Z7688 u28 28),Z2772,Z2772⟩,Z3837⟩⟩,⟨⟨⟨Z35,(R (R Z4156 u84 84) u107 107),Z35,Z35⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1949,Z6717,Z1949,Z1949⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u7 Z305 7),Z4529,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5240,Z1126,Z1126⟩,⟨Z2198,Z6913,Z2198,Z2198⟩,Z3430⟩,⟨⟨Z493,Z4703,Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5456,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2524 57),Z7352,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3661⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z4892 u76 76),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5742 u127 127),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u56 Z2826 56),(R Z7755 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4191 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5121 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),Z6780,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4604 u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1187,(R Z5288 u117 117),Z1187,Z1187⟩,⟨Z2295,(R Z6996 u28 28),Z2295,Z2295⟩,Z3475⟩,⟨⟨Z555,(R (R Z4755 u76 76) u84 84),Z555,Z555⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5488,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7513,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3727⟩,⟨⟨Z769,Z4935,Z769,Z769⟩,⟨(R u106 Z1756 106),(R (R Z5801 u107 107) u127 127),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u56 (R u52 Z2885 52) 56),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4296 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1044 u29 29),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2030,Z6825,Z2030,Z2030⟩,Z3333⟩,⟨⟨(R u71 Z364 71),Z4632,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5321 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2402 47),(R Z7132 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3545⟩,⟨⟨(R u93 Z641 93),(R Z4806 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5618 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z7589 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3776⟩,⟨⟨Z800,Z5010,Z800,Z800⟩,⟨(R u100 Z1853 100),Z5826,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u57 Z2947 57),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4086 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u76 76),(R Z5032 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R Z5834 u117 117) u127 127),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4311 u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5170 u84 84),Z1076,Z1076⟩,⟨(R u100 Z2061 100),(R Z6843 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3351⟩,⟨⟨(R u71 Z369 71),Z4644,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5366 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u47 Z2407 47),Z7198,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3566⟩,⟨⟨Z654,(R Z4832 u76 76),Z654,Z654⟩,⟨Z1637,Z5626,Z1637,Z1637⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7596 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4123 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5066 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R Z5868 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3033 57)⟩,⟨⟨Z290,(R Z4455 u117 117),Z290,Z290⟩,⟨Z1109,(R (R Z5192 u84 84) u127 127),Z1109,Z1109⟩,⟨(R u106 Z2164 106),Z6894,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3390⟩,⟨⟨Z436,Z4675,Z436,Z436⟩,⟨Z1379,(R (R Z5402 u90 90) u127 127),Z1379,Z1379⟩,⟨Z2498,(R Z7256 u28 28),Z2498,Z2498⟩,Z3620⟩,⟨⟨Z690,(R (R (R Z4875 u76 76) u107 107) u127 127),Z690,Z690⟩,⟨(R u1 Z1672 1),(R Z5719 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7714,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5093 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1960,(R Z6738 u28 28),Z1960,Z1960⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z316 7),(R Z4539 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5262,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2249,Z6934,Z2249,Z2249⟩,Z3445⟩,⟨⟨Z519,(R Z4715 u117 117),Z519,Z519⟩,⟨(R u93 Z1484 93),(R Z5473 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2547 121),Z7412,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5752 u127 127),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2836,Z7781,Z2836,Z2836⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4247,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R Z5141 u84 84),Z971,Z971⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6795,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3317⟩,⟨⟨(R u7 Z338 7),(R Z4616 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1197 56),(R Z5294 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7056,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3503⟩,⟨⟨(R Z569 u28 28),(R (R Z4766 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1560,Z5497,Z1560,Z1560⟩,⟨Z2632,(R Z7524 u28 28),Z2632,Z2632⟩,Z3738⟩,⟨⟨Z776,Z4955,Z776,Z776⟩,⟨(R Z1789 u36 36),(R Z5809 u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2933 57),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4092,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5040,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5842 u127 127),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4344,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R Z5174 u84 84) u117 117),Z1088,Z1088⟩,⟨(R u100 Z2074 100),Z6863,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3357⟩,⟨⟨(R u1 Z389 1),Z4649,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5383 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u47 Z2413 47),Z7211,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3575⟩,⟨⟨Z663,(R Z4851 u76 76),Z663,Z663⟩,⟨Z1643,(R Z5631 u127 127),Z1643,Z1643⟩,⟨(R u52 Z2681 52),Z7613,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4131 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z877,(R (R Z5073 u84 84) u90 90),Z877,Z877⟩,⟨Z1925,Z6001,Z1925,Z1925⟩,(R u121 Z3059 121)⟩,⟨⟨Z294,(R Z4466 u127 127),Z294,Z294⟩,⟨Z1116,(R Z5206 u90 90),Z1116,Z1116⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6900,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3415⟩,⟨⟨Z452,Z4687,Z452,Z452⟩,⟨Z1388,(R (R Z5408 u90 90) u117 117),Z1388,Z1388⟩,⟨(R (R Z2502 u110 110) u111 111),Z7274,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3641⟩,⟨⟨(R Z702 u110 110),(R Z4881 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),(R Z5731 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2790 62),(R Z7736 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4176 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z935,(R Z5097 u84 84),Z935,Z935⟩,⟨Z1969,(R Z6754 u28 28),Z1969,Z1969⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z320 71),(R Z4590 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5277 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6955,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,Z3455⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4731 u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5479 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u52 Z2576 52),Z7482,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3689⟩,⟨⟨(R u71 Z739 71),(R Z4914 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5792 u107 107) u117 117),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4272 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u52 Z977 52),(R Z5146 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6807,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3322⟩,⟨⟨(R u7 Z342 7),Z4621,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨(R u62 Z2351 62),Z7070,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨(R Z625 u29 29),(R (R Z4780 u76 76) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1578,(R Z5502 u127 127),Z1578,Z1578⟩,⟨Z2656,Z7557,Z2656,Z2656⟩,Z3752⟩,⟨⟨Z782,Z4964,Z782,Z782⟩,⟨(R u100 Z1797 100),(R (R Z5816 u107 107) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u57 Z2939 57),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5049,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R Z5849 u117 117) u127 127),Z1893,Z1893⟩,(R u57 Z3019 57)⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨(R Z1098 u30 30),(R (R Z5179 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2097 57),Z6886,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),Z4655,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5389 u90 90) u107 107) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2454,Z7227,Z2454,Z2454⟩,Z3611⟩,⟨⟨(R Z673 u30 30),(R (R Z4855 u76 76) u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1650,Z5641,Z1650,Z1650⟩,⟨Z2741,Z7629,Z2741,Z2741⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4147 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R (R Z5081 u84 84) u90 90),Z887,Z887⟩,⟨Z1937,Z6387,Z1937,Z1937⟩,Z3104⟩,⟨⟨(R u7 Z302 7),Z4524,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1123,Z5220,Z1123,Z1123⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6906,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3425⟩,⟨⟨(R u106 Z473 106),(R Z4695 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1392,(R (R Z5417 u90 90) u127 127),Z1392,Z1392⟩,⟨Z2507,Z7309,Z2507,Z2507⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R (R Z4888 u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5737 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),(R Z7749 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4186 u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,(R (R Z5118 u84 84) u107 107),Z942,Z942⟩,⟨(R Z1975 u110 110),Z6768,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z327 71),(R Z4600 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R u106 Z2280 106),Z6978,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3470⟩,⟨⟨Z550,(R (R Z4751 u76 76) u84 84),Z550,Z550⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5484 u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7501,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3696⟩,⟨⟨(R Z754 u111 111),(R (R Z4920 u84 84) u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z5797 u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R u56 Z2881 56),(R Z3998 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4288 u90 90),Z141,Z141⟩,⟨(R u52 Z986 52),(R (R Z5159 u84 84) u107 107),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2016 71),Z6817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨(R u71 Z361 71),Z4627,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5309 u117 117) u127 127),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u62 Z2364 62),Z7081,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3530⟩,⟨⟨Z632,(R (R Z4793 u76 76) u90 90),Z632,Z632⟩,⟨(R (R Z1604 u87 87) u127 127),Z5601,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2661 u116 116),(R Z7578 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3757⟩,⟨⟨Z794,Z4989,Z794,Z794⟩,⟨(R u100 Z1848 100),Z5821,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z2944 57),(R (R Z4048 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4115,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5058 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z5858 u117 117),Z1902,Z1902⟩,(R u57 Z3029 57)⟩,⟨⟨Z270,Z4439,Z270,Z270⟩,⟨Z1103,(R Z5185 u84 84),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6890,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3384⟩,⟨⟨(R u65 Z427 65),Z4667,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R (R Z5396 u90 90) u127 127),Z1372,Z1372⟩,⟨(R u47 Z2463 47),Z7247,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3616⟩,⟨⟨Z679,(R (R Z4870 u76 76) u107 107),Z679,Z679⟩,⟨Z1658,(R (R Z5649 u117 117) u127 127),Z1658,Z1658⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7690 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4160 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1950,Z6719,Z1950,Z1950⟩,(R Z3120 u122 122)⟩,⟨⟨(R u7 Z306 7),Z4531,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨(R u47 Z2207 47),Z6920,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3433⟩,⟨⟨Z503,Z4704,Z503,Z503⟩,⟨(R (R Z1442 u84 84) u90 90),Z5457,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2525 57),(R Z7357 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),(R (R Z4893 u76 76) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1735 u36 36),(R Z5743 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u56 Z2827 56),(R Z7759 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5125 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),Z6782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3302 126)⟩,⟨⟨Z334,(R (R Z4607 u107 107) u117 117),Z334,Z334⟩,⟨(R u56 Z1189 56),Z5290,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u47 Z2297 47),Z7003,(R u47 Z2297 47),(R u47 Z2297 47)⟩,Z3489⟩,⟨⟨Z557,(R (R (R Z4759 u76 76) u84 84) u107 107),Z557,Z557⟩,⟨(R u126 Z1541 126),Z5489,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,Z7515,Z2613,Z2613⟩,Z3729⟩,⟨⟨Z770,(R Z4941 u90 90),Z770,Z770⟩,⟨(R u106 Z1758 106),(R Z5802 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u56 Z2888 56),(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4299 u90 90) u117 117),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1046,(R Z5165 u84 84),Z1046,Z1046⟩,⟨(R u56 Z2044 56),(R Z6829 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3335⟩,⟨⟨(R u71 Z365 71),(R Z4635 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5325 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u47 Z2403 47),(R Z7133 u28 28),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3546⟩,⟨⟨(R u93 Z644 93),(R Z4807 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5619 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z7590 u28 28),Z2665,Z2665⟩,Z3778⟩,⟨⟨Z804,(R Z5023 u107 107),Z804,Z804⟩,⟨(R u100 Z1855 100),(R Z5827 u127 127),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u57 Z2948 57),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4087 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),Z5034,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1866 100),(R Z5837 u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4334 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5171 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u100 Z2067 100),(R Z6844 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R Z4646 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5367 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u47 Z2408 47),Z7203,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3568⟩,⟨⟨Z656,(R (R Z4834 u76 76) u117 117),Z656,Z656⟩,⟨Z1638,Z5627,Z1638,Z1638⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7598,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4124 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5067 u84 84),Z859,Z859⟩,⟨(R Z1922 u117 117),(R (R Z5871 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3034 57)⟩,⟨⟨Z291,Z4462,Z291,Z291⟩,⟨Z1112,(R Z5193 u90 90),Z1112,Z1112⟩,⟨(R u106 Z2166 106),Z6895,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3395⟩,⟨⟨Z440,Z4676,Z440,Z440⟩,⟨Z1381,(R (R Z5404 u90 90) u117 117),Z1381,Z1381⟩,⟨Z2499,Z7258,Z2499,Z2499⟩,Z3632⟩,⟨⟨Z692,(R Z4876 u76 76),Z692,Z692⟩,⟨(R u1 Z1677 1),(R Z5723 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7717,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4170 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5094 u84 84),Z917,Z917⟩,⟨Z1962,Z6748,Z1962,Z1962⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z317 7),(R Z4540 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5263,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2252,Z6940,Z2252,Z2252⟩,Z3446⟩,⟨⟨(R Z540 u76 76),(R Z4716 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5474 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2548 121),(R Z7413 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3675⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z4903 u76 76) u127 127),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R u100 Z1741 100),(R Z5789 u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2838,Z7822,Z2838,Z2838⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨(R u7 Z1993 7),(R Z6796 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u7 Z339 7),(R (R Z4618 u107 107) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1200 56),Z5296,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7064,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3505⟩,⟨⟨Z599,(R (R (R Z4767 u76 76) u84 84) u127 127),Z599,Z599⟩,⟨Z1562,(R Z5498 u127 127),Z1562,Z1562⟩,⟨Z2651,(R Z7526 u28 28),Z2651,Z2651⟩,Z3739⟩,⟨⟨Z777,Z4958,Z777,Z777⟩,⟨(R Z1790 u36 36),(R (R Z5810 u107 107) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2935 57),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4095,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5845,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4352,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R Z5176 u84 84),Z1092,Z1092⟩,⟨(R Z2080 u120 120),Z6868,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3359⟩,⟨⟨(R u1 Z392 1),Z4651,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5384 u90 90) u107 107),Z1341,Z1341⟩,⟨(R u47 Z2418 47),(R Z7217 u28 28),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3579⟩,⟨⟨Z665,(R Z4852 u76 76),Z665,Z665⟩,⟨Z1644,Z5632,Z1644,Z1644⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7614,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z879,(R (R Z5077 u84 84) u90 90),Z879,Z879⟩,⟨Z1926,Z6029,Z1926,Z1926⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z295,(R Z4467 u127 127),Z295,Z295⟩,⟨Z1118,(R (R Z5207 u90 90) u127 127),Z1118,Z1118⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6901,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3420⟩,⟨⟨Z457,Z4688,Z457,Z457⟩,⟨Z1389,(R Z5410 u90 90),Z1389,Z1389⟩,⟨(R (R Z2503 u110 110) u111 111),Z7283,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3642⟩,⟨⟨(R Z703 u110 110),(R (R Z4882 u76 76) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),Z5732,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2792 62),(R Z7737 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R (R Z5098 u84 84) u117 117),Z938,Z938⟩,⟨(R Z1971 u110 110),Z6758,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z4591 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5278 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2267 u36 36),(R Z6961 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3456⟩,⟨⟨(R Z545 u107 107),(R Z4732 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5480 u107 107) u127 127),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2585,Z7490,Z2585,Z2585⟩,Z3690⟩,⟨⟨(R u71 Z742 71),(R Z4915 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1750 100),(R Z5794 u107 107),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4278 u90 90) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z980 52),(R (R Z5147 u84 84) u127 127),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u71 Z2007 71),(R Z6808 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3323⟩,⟨⟨(R u7 Z343 7),Z4623,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5302 u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u62 Z2356 62),Z7071,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨Z626,(R Z4782 u76 76),Z626,Z626⟩,⟨(R u93 Z1580 93),(R Z5504 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2657,(R Z7568 u28 28),Z2657,Z2657⟩,Z3753⟩,⟨⟨Z783,Z4983,Z783,Z783⟩,⟨(R Z1817 u107 107),Z5817,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4103,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5052 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5852 u127 127),Z1894,Z1894⟩,(R u57 Z3020 57)⟩,⟨⟨Z267,(R Z4366 u127 127),Z267,Z267⟩,⟨(R Z1100 u30 30),(R Z5181 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2100 57),Z6887,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3376⟩,⟨⟨(R u65 Z421 65),Z4656,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R Z5390 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u47 Z2456 47),Z7234,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3613⟩,⟨⟨(R Z675 u30 30),(R Z4857 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1652,(R Z5642 u127 127),Z1652,Z1652⟩,⟨Z2743,Z7639,Z2743,Z2743⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4148 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R Z5082 u84 84) u90 90),Z897,Z897⟩,⟨Z1945,Z6713,Z1945,Z1945⟩,Z3116⟩,⟨⟨(R u7 Z303 7),Z4527,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1124,(R Z5238 u107 107),Z1124,Z1124⟩,⟨(R u47 Z2194 47),(R Z6907 u28 28),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3427⟩,⟨⟨(R u106 Z484 106),(R Z4696 u117 117),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z7316,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z4889 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z5739 u117 117),Z1706,Z1706⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7750 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4187 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5119 u84 84),Z943,Z943⟩,⟨(R Z1976 u110 110),Z6772,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z329 71),(R Z4602 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,Z5286,Z1183,Z1183⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6988,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,Z3471⟩,⟨⟨Z551,(R (R (R Z4752 u76 76) u84 84) u90 90),Z551,Z551⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5486,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7508,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3716⟩,⟨⟨Z758,Z4930,Z758,Z758⟩,⟨(R u100 Z1754 100),(R (R Z5798 u107 107) u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u56 Z2882 56),(R Z4007 u76 76)⟩⟩,⟨⟨⟨Z162,(R Z4291 u90 90),Z162,Z162⟩,⟨(R u52 Z989 52),(R (R Z5160 u84 84) u107 107),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2019 71),Z6818,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3327⟩,⟨⟨(R u71 Z362 71),Z4628,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5312 u127 127),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u62 Z2368 62),(R Z7097 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3531⟩,⟨⟨(R u93 Z635 93),(R (R Z4797 u76 76) u90 90),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R Z2662 u116 116),Z7581,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩,⟨⟨Z798,Z5006,Z798,Z798⟩,⟨(R u100 Z1849 100),(R Z5822 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z2945 57),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z5062 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,(R (R Z5859 u117 117) u127 127),Z1908,Z1908⟩,(R u57 Z3030 57)⟩,⟨⟨Z271,Z4443,Z271,Z271⟩,⟨Z1105,(R (R Z5186 u84 84) u127 127),Z1105,Z1105⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6891 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R Z4670 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5397 u90 90),Z1373,Z1373⟩,⟨Z2472,(R Z7248 u28 28),Z2472,Z2472⟩,Z3617⟩,⟨⟨Z680,(R (R Z4871 u76 76) u107 107),Z680,Z680⟩,⟨Z1659,(R Z5652 u127 127),Z1659,Z1659⟩,⟨(R u62 Z2777 62),(R Z7692 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1951,Z6720,Z1951,Z1951⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u7 Z309 7),Z4532,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨Z2213,Z6926,Z2213,Z2213⟩,Z3437⟩,⟨⟨Z514,(R Z4706 u127 127),Z514,Z514⟩,⟨(R (R Z1443 u76 76) u90 90),Z5458,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2535 121),(R Z7358 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),(R Z4896 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5745,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u56 Z2830 56),(R Z7762 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z967 u84 84),(R (R Z5126 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6783 u28 28),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z335 7),(R Z4613 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1191 56),(R Z5291 u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u47 Z2310 47),Z7026,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3498⟩,⟨⟨Z559,(R (R Z4761 u76 76) u84 84),Z559,Z559⟩,⟨(R u126 Z1542 126),Z5492,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2619 52),Z7516,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3732⟩,⟨⟨Z771,(R Z4945 u90 90),Z771,Z771⟩,⟨Z1765,(R (R Z5803 u107 107) u117 117),Z1765,Z1765⟩,(R u56 (R u52 Z2890 52) 56),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4307 u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1047 u29 29),(R Z5166 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2052 u36 36),Z6834,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3337⟩,⟨⟨(R u71 Z366 71),(R Z4636 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),(R Z5344 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2404 47),Z7158,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3547⟩,⟨⟨Z647,(R Z4811 u76 76),Z647,Z647⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5623 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7591 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3780⟩,⟨⟨(R Z805 u76 76),(R (R Z5025 u107 107) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1857 100),Z5830,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u121 Z2955 121),Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28824 ok28824)
