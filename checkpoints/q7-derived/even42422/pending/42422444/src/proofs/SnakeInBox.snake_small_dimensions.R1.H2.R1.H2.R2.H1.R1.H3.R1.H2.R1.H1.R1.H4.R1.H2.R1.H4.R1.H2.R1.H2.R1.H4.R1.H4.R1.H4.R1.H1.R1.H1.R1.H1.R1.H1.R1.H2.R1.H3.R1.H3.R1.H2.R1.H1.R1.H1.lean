import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 127557308121156) (lf 57349)) (node (lf 12013838499) (lf 1117012562409111563) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1008911876090232884) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 1044943974328483848) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 109960827576454) (lf 1105960) (lf 109960827576454) (lf 109960827576454)) (node (lf 846773498378748044) (lf 12214517814) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 7449731147) (lf 981886979388571706) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7674593213570546450452) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 119856096297000) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 85767678656540) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930377) (lf 1053965465221333068) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 828753601639006240) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1026922978950807610) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 100060658843688) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772442819) (lf 5903624711100845686792) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 1044953871946547238) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 3441003) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1053968765970890854) (lf 15369281699) (lf 15369281699)) (node (lf 128107668906183) (lf 119852807929908) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726117) (lf 6493920523659648335884) (lf 15906726117) (lf 15906726117))) (node (node (lf 9887797112474035109892) (lf 622603) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 981890277923455040) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456441) (lf 6125012669280108625942) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 109960491499572) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 8043600157037493141532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 1053968763756265558) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 1035933474257109003) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 105558217064488) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 5903651732698609958920) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 96763332034608) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3424627) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 125354795368476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 8043645207327418089526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1076488969238724782) (lf 7453178237092054122508) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302673) (lf 15704342539) (lf 1302673) (lf 1302673)) (node (lf 3288670225) (lf 136352864600136) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 1026930672914759752) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 855785094336987158) (lf 2105533) (lf 2105533))) (node (node (lf 84023517546408279781031942) (lf 136348502523956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104749883086422042) (lf 8633977032190565351452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800657) (lf 9150621011627589025888) (lf 53332555800657) (lf 53332555800657)) (node (lf 3375389) (lf 972867685774458916) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 119855827861580) (lf 12819095703) (lf 12819095703)) (node (lf 6644392003) (lf 126450683002920) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526599) (lf 7674584199774221926408) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457353) (lf 108863999754308) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 12214255668) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 8634058111277509328950) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 7305766414088694906892) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1008892084880637963) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 9150593976835685220424) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248821441) (lf 6125039693076896153626) (lf 17248821441) (lf 17248821441))) (node (node (lf 102815008792731) (lf 1053942377691824182) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548445) (lf 9150566931048665137180) (lf 1548445) (lf 1548445)) (node (lf 140752589553824) (lf 127554087247904) (lf 140752589553824) (lf 140752589553824)) (node (lf 3309863) (lf 101166210596902) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 125353654517846) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687899719) (lf 981884780365135924) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 891813890416492552) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342673) (lf 1071971072872398928) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548869) (lf 3514795) (lf 936857580453101638) (lf 548869)) (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 109956934729780) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 936823495592640520) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 352267) (lf 1138740) (lf 352267) (lf 352267)) (node (lf 1062952877562298508) (lf 126456051843126) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14027448523) (lf 1053944574500241466) (lf 14027448523) (lf 14027448523)) (node (lf 2040055) (lf 891813891221798932) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 126453166161960) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 1053928081825529884) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1117018059967332428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7453250305681208459296) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 1053944576446644282) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 1035927976698888232) (lf 12819292319) (lf 12819292319)) (node (lf 55531981545509) (lf 1044916486537379848) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391803) (lf 127555698245674) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3260783) (lf 1204363) (lf 1204363)) (node (lf 56628003282983) (lf 1117021358502264843) (lf 56628003282983) (lf 56628003282983)) (node (lf 119311039013001) (lf 1008926169741606964) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960551) (lf 7305577262904345001996) (lf 7449960551) (lf 7449960551))) (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (node (lf 123709085524113) (lf 1035933474257289280) (lf 123709085524113) (lf 123709085524113)) (node (lf 1153058410315186392) (lf 6125057705276382412822) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1220629) (lf 9328754740) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 837755297698627612) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 8634085152666482901082) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 828755800930730020) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 109960223178824) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 981894675969933352) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012121219142) (lf 7305604282303086018568) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3547567) (lf 891809489551409200) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 12214255656) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 8265042165009354391606) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657385143260282928) (lf 1044923083875680268) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1433739) (lf 85770966990876) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 15301640268) (lf 12953460881) (lf 12953460881)) (node (lf 14564352149) (lf 1008916274136924232) (lf 14564352149) (lf 14564352149)) (node (lf 17248936127) (lf 972878684648833046) (lf 17248936127) (lf 17248936127))) (node (node (lf 100066162565254) (lf 837769595577647158) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911211163) (lf 1008892084881031196) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 666609718516678668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293649) (lf 123151745384459) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 1026940568519524392) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 747672309497905160) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 12348801092) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 1105931) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 622644) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939109294114947140) (lf 8634103147273783115830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023635) (lf 1044949472155140108) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1116978478555529244) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 119852807929932) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227907) (lf 747682205102555162) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 864793387331960843) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356211759) (lf 9150593952646429409308) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 114361558327376) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 936839987327434790) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079184) (lf 128649974693899) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821732469624815622) (lf 864793387331960884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093896) (lf 101164197330952) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342681) (lf 130857454469230) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 1044949476315889738) (lf 286739)) (node (lf 1351717) (lf 1117015861950873696) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1035937872303685684) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071985919098699946) (lf 1071931485487611912) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 12483354682) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8412697184591615311930) (lf 16040714443) (lf 16040714443)) (node (lf 2023607) (lf 936830091722784788) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 136348770959400) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 900805692213329948) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698561738) (lf 1035947767908483158) (lf 14698561738) (lf 14698561738)) (node (lf 3260685) (lf 127555698163744) (lf 3260685) (lf 3260685))) (node (node (lf 103914386186381) (lf 1116994971498381370) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 102259682132008) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382180388) (lf 6124994647185017716744) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522875) (lf 891813893100847152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747592) (lf 1026943867054456884) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449927727) (lf 666609716973174796) (lf 7449927727) (lf 7449927727))) (node (node (lf 385035) (lf 15033491552) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 136352327729216) (lf 12819226791) (lf 12819226791)) (node (lf 123159329751184) (lf 8634058116775067467840) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007723) (lf 828753600967917590) (lf 1007723) (lf 1007723))) (node (node (lf 10537312403) (lf 119855827861556) (lf 10537312403) (lf 10537312403)) (node (lf 16644571321) (lf 864776895462899740) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756454942) (lf 9150612001129799385178) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 1044931881579446308) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 1008916274136809483) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933595480224) (lf 5771984936) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407277777123) (lf 828750301493461000) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227973) (lf 936845485825196080) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 622632) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 1008906378532192310) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 958563) (lf 7674593209172499939340) (lf 958563) (lf 958563))) (node (node (lf 1695879) (lf 837755301926486044) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 14630469718) (lf 3959857203) (lf 3959857203)) (node (lf 1720468) (lf 1117002666804428872) (lf 1720468) (lf 1720468)) (node (lf 17181884606) (lf 936831191234412566) (lf 17181884606) (lf 17181884606))) (node (node (lf 32437539397651) (lf 100061329932299) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844155546) (lf 1116978477548535836) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12986944727638820388896) (lf 891789700288266252) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 1044931881713664038) (lf 3277089) (lf 3277089))) (node (node (lf 10625756967207516225552) (lf 128649974611979) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181763) (lf 1026943867054456872) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 1044926382142177288) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 108863999950918) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 102263641554955) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906201741) (lf 15301640244) (lf 15906201741) (lf 15906201741)) (node (lf 100344827939109294114897932) (lf 8486367067296275890234) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1728691) (lf 6125012668180596998164) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 102258474024971) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461588500) (lf 128658162139236) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769431) (lf 128649974693964) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 7674638252865355120666) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 102263910137914) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 105557411659816) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459523) (lf 7852507204) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 7969885243834116915238) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 1026940568519524363) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 981886979388424244) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 891787497708224520) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 7969930293024530235454) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 127557845106776) (lf 1106053)) (node (lf 55528088969221) (lf 1053967666190827620) (lf 55528088969221) (lf 55528088969221)) (node (lf 12101460473106039078920) (lf 123151745384500) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742797) (lf 5903624713299868942348) (lf 7315742797) (lf 7315742797))) (node (node (lf 9887580933094851559428) (lf 12885426187) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 8634103149472806371386) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161204) (lf 7674755343157132083220) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013707411) (lf 102263641554996) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1008892084880834588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 1035951066443415638) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211535) (lf 7969885240535582031904) (lf 3211535) (lf 3211535))) (node (node (lf 846764701413228692) (lf 981890277923356683) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115691421873) (lf 1026922976333217832) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062977070778040484) (lf 7305586267904576503816) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3309887) (lf 7674701315354766327856) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 127005338427555) (lf 10469605404) (lf 127005338427555) (lf 127005338427555)) (node (lf 50033081294923) (lf 8043618185729653817398) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 6125012663782550487052) (lf 16040943823) (lf 16040943823))) (node (node (lf 647215) (lf 15435874311) (lf 647215) (lf 647215)) (node (lf 35737416622121) (lf 123158724870216) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 9150611986836148224064) (lf 6107619411) (lf 6107619411)) (node (lf 1007709) (lf 1044926383081701398) (lf 1007709) (lf 1007709))) (node (node (lf 47832447049751) (lf 125351036878859) (lf 47832447049751) (lf 47832447049751)) (node (lf 32439015923739) (lf 900805693153017884) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690051153) (lf 8486529217773582450784) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244315) (lf 127555698196516) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 1117002666804314123) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 128649974612008) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777095) (lf 7969714090555602108424) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 891817192172601406) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 15301640232) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140427) (lf 1053942375477067830) (lf 51132727140427) (lf 51132727140427)) (node (lf 974899) (lf 7305703363693911605260) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 85770967367708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840803) (lf 15704342614) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 8634058121173113978952) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105569) (lf 1044943975268007958) (lf 2105569) (lf 2105569))) (node (node (lf 85231410240267290920763402) (lf 1026920779927552054) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1548475) (lf 8265123215508996046876) (lf 1548475) (lf 1548475)) (node (lf 141302345375905) (lf 972859991139221526) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))) (node (node (lf 106113677893777) (lf 119855827861590) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953832472922519257092) (lf 837769590141796404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835916005) (lf 7969786148149640167432) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539277) (lf 127556906319946) (lf 3539277) (lf 3539277)))) (node (node (node (lf 79174032212100) (lf 10470088732) (lf 79174032212100) (lf 79174032212100)) (node (lf 12685025421) (lf 102266795671606) (lf 12685025421) (lf 12685025421)) (node (lf 6376005711) (lf 8043681238323460374586) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 7674584206371291693076) (lf 958517) (lf 958517))) (node (node (lf 10805715081) (lf 9328754728) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 85765396955164) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248486510664) (lf 1053962166686400588) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3482023) (lf 7674737332057157451802) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 981886982677020730) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575607) (lf 123151745187880) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 7969930279830390702118) (lf 3391797) (lf 3391797))) (node (node (lf 3422871587) (lf 1053962166686400523) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 900825483422728244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261412394) (lf 127552476184584) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211615) (lf 127556636950596) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 127557845057604) (lf 90117)) (node (lf 15235063971) (lf 1117012563684425818) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1026926274868150324) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 7674755336560062316552) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1138699) (lf 1138728) (lf 1138699) (lf 1138699)) (node (lf 1062952877965000868) (lf 119858981978166) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6375989319) (lf 1008908577555447866) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 7969741118750436147220) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 123154362794024) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 981870486713860124) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007624) (lf 1117015860944044108) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 7305658338692754096160) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521685) (lf 1035930177937129530) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325111) (lf 100061329932328) (lf 12819325111) (lf 12819325111)) (node (lf 15772442787) (lf 666607516205088776) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 1071984265803972646) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 1117019160485757030) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 125351037157428) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941739) (lf 828743704692031500) (lf 1941739) (lf 1941739))) (node (node (lf 10537279629) (lf 1106006) (lf 10537279629) (lf 10537279629)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (node (lf 6510223377) (lf 1008911876090331200) (lf 6510223377) (lf 6510223377)) (node (lf 136905775325369) (lf 1044919786011836438) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 5100699655) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 8264961085922410414108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1117019159478976598) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 7674593222366639472676) (lf 3178773) (lf 3178773))) (node (node (lf 2214846491) (lf 1053947873035026443) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744801) (lf 981890277923356712) (lf 141300197744801) (lf 141300197744801)) (node (lf 56631493189671) (lf 6125012661583527231496) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473729) (lf 1071953475719954480) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3473779) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 126454307012636) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 900819986133090358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449747505) (lf 7674539165976971395084) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 704588) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 1053952271081635912) (lf 1728659) (lf 1728659)) (node (lf 1941693) (lf 891813891356016662) (lf 1941693) (lf 1941693))) (node (node (lf 819742003734659206) (lf 136347495333899) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 9150485866255372320796) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332555800609) (lf 9150639028225121796196) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391773) (lf 1071984265669754916) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 119856096297036) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 128649974693928) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143526567) (lf 7969732104954111623176) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490121) (lf 111063023042628) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 8633913991695749628042) (lf 12482723892) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 9150566945342316298294) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 7674737324360576057356) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1026906486007955484) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 128657491050586) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 9150611991234194735176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7305631313796454940698) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 1116992772206690358) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8412724189696705167388) (lf 1564735) (lf 1564735)) (node (lf 1153045214162190496) (lf 127554489901094) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3457321) (lf 127555698212902) (lf 3457321) (lf 3457321))) (node (node (lf 1008894837821505680) (lf 126452897726550) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687883331) (lf 1008906378532012084) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355080093924) (lf 909828288926007304) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359063) (lf 118759604600920) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 1044949476047454278) (lf 155659)) (node (lf 12013887651) (lf 1035951066443415563) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 981894675969933364) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458690218) (lf 1044949471886704648) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 614411) (lf 12214919222) (lf 614411) (lf 614411)) (node (lf 1062952877964951692) (lf 128655075131446) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14027448519) (lf 1026922976333447226) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 936849887495585812) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 128649974317067) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 819740897712701468) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 1053968763756265548) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 7305703374689027883040) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 1053944574500093963) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084410014100092207262) (lf 1053942375476805672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604257418382426180) (lf 5682272789415183171592) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440955) (lf 7674737340853250474026) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 1117021359777448042) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 1026940568519524404) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 7453151215494289850380) (lf 7449960527) (lf 7449960527))) (node (node (lf 385041) (lf 14630469643) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (node (lf 123159329751240) (lf 8265123235300205346880) (lf 123159329751240) (lf 123159329751240)) (node (lf 1153058410315186360) (lf 6493992586751244533782) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29139004465171) (lf 5771788295) (lf 29139004465171) (lf 29139004465171)) (node (lf 136352328261814) (lf 8043618171436002656284) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 9150593986731289870426) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 981894675969933319) (lf 2080595991) (lf 2080595991)) (node (lf 141300197695665) (lf 1008916274136809512) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400242012121219110) (lf 7674539163777948139528) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457347) (lf 1044943977012838448) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 12482723880) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 9150485880549023481910) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657385143260282928) (lf 828752500785184780) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1695883) (lf 85770967089180) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 15435874380) (lf 105564995960976) (lf 105564995960976)) (node (lf 1769682) (lf 1026930672914841672) (lf 1769682) (lf 1769682)) (node (lf 16577847487) (lf 101165136855062) (lf 16577847487) (lf 16577847487))) (node (node (lf 819742003734659206) (lf 864791188308672523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816351084699) (lf 1026906483658948636) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 666609718919331852) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178785) (lf 7305703377987562766374) (lf 3178785) (lf 3178785))) (node (node (lf 10625612834976808796176) (lf 123154631229516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 1035947767908483112) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260747) (lf 15570763844) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 85770966892555) (lf 1122313) (lf 1122313)) (node (lf 15906250923) (lf 704564) (lf 15906250923) (lf 15906250923)) (node (lf 100344827885064449117683724) (lf 864793388137316410) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2023603) (lf 1044953870201716748) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 1116978477548142603) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703204) (lf 128657893703776) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 103367511432038939215151126) (lf 123151745466444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 7305658335394219212826) (lf 3252619) (lf 3252619))) (node (node (lf 120409073901723) (lf 900822189384204346) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211743) (lf 9150611967044938924060) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 118759604838488) (lf 6778806339) (lf 6778806339)) (node (lf 3244331) (lf 972868784883269670) (lf 3244331) (lf 3244331))) (node (node (lf 1008911880453062800) (lf 136348502523990) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768226848774) (lf 900822184887795764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080077512) (lf 127555697967112) (lf 136355080077512) (lf 136355080077512)) (node (lf 3359067) (lf 104459913429054) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 972891875030270032) (lf 548883)) (node (lf 55528088969251) (lf 1117015860944044043) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852041) (lf 1117002666804314164) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 1071984263790706696) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 12482723851) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 12482871354) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8634058113476532584506) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7674737328758622568468) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 100059182432263) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841239) (lf 85767007666204) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698561690) (lf 1053962166686400598) (lf 14698561690) (lf 14698561690)) (node (lf 3293453) (lf 7305766425083811184672) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 900825487919087680) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 102260353220648) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474425509) (lf 6493929528659879837704) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162431) (lf 936849889374634032) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 102265050841116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 1117015860944044084) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61030076833839) (lf 1044916486805815308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385031) (lf 15033171979) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 13422395464) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 9150566950839874437184) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007707) (lf 7305658333195195957270) (lf 1007707) (lf 1007707))) (node (node (lf 10537312389) (lf 119852807651339) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 8043645193033766928412) (lf 1531963) (lf 1531963)) (node (lf 12913153249393488019486) (lf 8634112174264247173210) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293463) (lf 891813892295540772) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 1035937874518523976) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 119852807847976) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108608643271) (lf 720650711733633032) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 1044949474571059248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 704552) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1053962173196812426) (lf 1026920777310109750) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1007735) (lf 828755799320117260) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 864776894657298443) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 15033172054) (lf 3557187619) (lf 3557187619)) (node (lf 1769620) (lf 8265123239698251857992) (lf 1769620) (lf 1769620)) (node (lf 17181819070) (lf 82469680873494) (lf 17181819070) (lf 17181819070))) (node (node (lf 50029725442067) (lf 981884783385329718) (lf 50029725442067) (lf 50029725442067)) (node (lf 846779546229620890) (lf 981870486714236956) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 141302345441489) (lf 936830094205911060) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178789) (lf 8781442903887011250214) (lf 3178789) (lf 3178789))) (node (node (lf 106113677910173) (lf 128652189450316) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505150531) (lf 1053965465221333032) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 828759097586614280) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440973) (lf 127556637884486) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605864921497911300) (lf 9060401163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12685025445) (lf 15435874356) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 8633941019886220738618) (lf 1695823) (lf 1695823)) (node (lf 135255098540210) (lf 1044919785877618708) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10805715085) (lf 102263909990440) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 136354743648356) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 1008926169741606988) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326211) (lf 101165405077530) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539944263818) (lf 102263641784378) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 109955995041832) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 8255160388) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 891803991993270310) (lf 3260721) (lf 3260721))) (node (node (lf 3422855203) (lf 1026940571136852058) (lf 3422855203) (lf 3422855203)) (node (lf 127007486189767) (lf 1008908577555300404) (lf 127007486189767) (lf 127007486189767)) (node (lf 58830516477995) (lf 936823494653018120) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 936857579513495620) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 1053967664244621323) (lf 55528894275589) (lf 55528894275589)) (node (lf 119311039013063) (lf 125351037075508) (lf 119311039013063) (lf 119311039013063)) (node (lf 893029) (lf 6051198665889813790732) (lf 893029) (lf 893029))) (node (node (lf 81000833945388945089052676) (lf 13422878792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 125356808634426) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 9150611983537613340730) (lf 5436448841) (lf 5436448841)) (node (lf 1693419988264583256) (lf 7969930269934786052116) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161191059) (lf 102263909990452) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1026906483658752028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1035953265466703958) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 7969930276531855818784) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228684) (lf 1008911878707740736) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421857) (lf 1035930175722176552) (lf 106115691421857) (lf 106115691421857)) (node (lf 127558718603428) (lf 7674521149379438624776) (lf 127558718603428) (lf 127558718603428)) (node (lf 3350935) (lf 891809487940780080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 10469687324) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 8412553067204515938358) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943791) (lf 6272586616372495335436) (lf 16040943791) (lf 16040943791))) (node (node (lf 81605370723245044590002182) (lf 15436144742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719401) (lf 125357748158536) (lf 3288719401) (lf 3288719401)) (node (lf 5839151171) (lf 109956934762568) (lf 5839151171) (lf 5839151171)) (node (lf 893021) (lf 7305703369191469744150) (lf 893021) (lf 893021))) (node (node (lf 10256632915856606773254) (lf 126450682724363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909034) (lf 8043681221830785957916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018385) (lf 8634103170363527299168) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277083) (lf 7674737337554715590692) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 1117002668079775816) (lf 12819112095) (lf 12819112095)) (node (lf 6644342851) (lf 119852807929896) (lf 6644342851) (lf 6644342851)) (node (lf 131407277777063) (lf 720650713478463496) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 936853188446388286) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 12550758563) (lf 15435874344) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162635) (lf 1116992771199778870) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007715) (lf 891813890684928012) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 85767678558219) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 16643981398) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470535) (lf 9150566955237920948296) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105537) (lf 7969930271034297679894) (lf 2105537) (lf 2105537))) (node (node (lf 85232590831888008332066826) (lf 1035927976698888203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685107357) (lf 8412697168098940895260) (lf 12685107357) (lf 12685107357)) (node (lf 140752589619408) (lf 101165808181280) (lf 140752589619408) (lf 140752589619408)) (node (lf 3211559) (lf 909828290939273254) (lf 3211559) (lf 3211559))) (node (node (lf 123705863938193) (lf 123154362794070) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 864791188308672564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608659657) (lf 1044931879700398088) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178833) (lf 972891881070067792) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 10469212171) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906250893) (lf 105565330604086) (lf 15906250893) (lf 15906250893)) (node (lf 7449747535) (lf 8265042167208377647162) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 9060401192) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 819740897712603164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272265) (lf 1117012562409111628) (lf 15101272265) (lf 15101272265)) (node (lf 3547567) (lf 7969885237237047148570) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 1008908580172857402) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575599) (lf 125351036878888) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 5682227753418909384712) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 936839988267057190) (lf 3424565) (lf 3424565))) (node (node (lf 6644097059) (lf 1053962168901124186) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 105558217064500) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 7674737322161552801800) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277151) (lf 127556905418820) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 15570026564) (lf 155653)) (node (lf 11476983971) (lf 1026943867054456839) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1035933474257109044) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411765419) (lf 1044946173351772168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 106507) (lf 425991) (lf 106507) (lf 106507)) (node (lf 1062946280492531852) (lf 123157516910646) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 7449731143) (lf 1026922976333365306) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 7305703368091958116372) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252833928) (lf 125353654517800) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957911) (lf 1008892084880736284) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 1035953265466703948) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 7674593220167616217120) (lf 3260681) (lf 3260681))) (node (node (lf 10478164982626875818004) (lf 1035930175722176523) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819325087) (lf 981884780365135912) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 7305577260705321746440) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 7305703380186586021930) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 1117019159478976523) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 126450683002932) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 7010429357724455305228) (lf 1941733) (lf 1941733))) (node (node (lf 10537246853) (lf 1138774) (lf 10537246853) (lf 10537246853)) (node (lf 11879702695) (lf 12885524544) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1026926274868248640) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185273) (lf 7305631311597431685142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161240211) (lf 9060319284) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 8412535038512355262492) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241755165) (lf 8412724223781565628506) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 7969741127546529169444) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1116998269764829248) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 1026926274868150312) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 828747002958528520) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 7674737344151785357360) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 136349911810076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 900819986804178998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522370640) (lf 1044919785340747788) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1695889) (lf 16643981323) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 14630469708) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 1117002666804346952) (lf 14698569923) (lf 14698569923)) (node (lf 17181802684) (lf 909828289865531414) (lf 17181802684) (lf 17181802684))) (node (node (lf 86871553228934) (lf 837769595309211702) (lf 86871553228934) (lf 86871553228934)) (node (lf 105016045559963) (lf 85767678951452) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555735073) (lf 891787500862357512) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440925) (lf 828755801064947750) (lf 3440925) (lf 3440925))) (node (node (lf 53328528777233) (lf 123151745384455) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 136347495612456) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 1044925282630533128) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162443) (lf 114361557975108) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 11879669925) (lf 12885426228) (lf 11879669925) (lf 11879669925)) (node (lf 59928820162629) (lf 8412724203990356328502) (lf 59928820162629) (lf 59928820162629)) (node (lf 111830139851395718072385586) (lf 7969885229540465754124) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731785) (lf 1035913683047514123) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 9150620998433449492552) (lf 65427317907479) (lf 65427317907479)) (node (lf 3187075) (lf 1044923084815204378) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 1116992771199516683) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 8486511165991677591580) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 127555160989744) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 1071957877524906022) (lf 3522857) (lf 3522857))) (node (node (lf 1008911880453079196) (lf 126450683002891) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98530627489893313900199942) (lf 1026920777309929524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541542600) (lf 936849886690279432) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178841) (lf 127557845844056) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 1044953874094030918) (lf 286731)) (node (lf 15235113123) (lf 1053965467167572064) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1008916274136809524) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458493610) (lf 972852292611670024) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155211) (lf 12214951990) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 136351656640566) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 1035930175722405946) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 7305766418486741418004) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 128652189450280) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 837755296490618908) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1117021358502264908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 891813892027105312) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1053944576715079738) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 864793387331960872) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 5903633718300100444168) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473723) (lf 7969885246033140170794) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 10469310492) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 1035947767908483124) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 7674512144379207122956) (lf 7449960495) (lf 7449960495))) (node (node (lf 647185) (lf 14630871130) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 8412697187890150195264) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315055288) (lf 1044925283570057238) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1243008891726479364) (lf 9060401204) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16644513974) (lf 8264979100320919928860) (lf 16644513974) (lf 16644513974)) (node (lf 52232909938719) (lf 8486529214475047567450) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211543) (lf 7305703376888051138596) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 981894675969933323) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545776) (lf 1026930672914726952) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400238163494748198) (lf 1044919785072312328) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178821) (lf 8781541988576371720240) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 12885426216) (lf 26940786647049) (lf 26940786647049)) (node (lf 981897982089117834) (lf 100061330112566) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317522141232) (lf 828753600296828940) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1302663) (lf 85765396856843) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 15704342604) (lf 1466419) (lf 1466419)) (node (lf 14497235092) (lf 1035937872303800392) (lf 14497235092) (lf 14497235092)) (node (lf 17181884654) (lf 127555698081814) (lf 17181884654) (lf 17181884654))) (node (node (lf 1269787) (lf 900819990092513334) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 1035913683047907356) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12986944728738600452128) (lf 765688910319009804) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 7674638259462424887334) (lf 3211553) (lf 3211553))) (node (node (lf 10625756950164884652048) (lf 125351037075467) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 1053962166686400552) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 7674593206973476683784) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 936857586492899398) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40134926016521) (lf 9060024331) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684976293) (lf 14630469684) (lf 12684976293) (lf 12684976293)) (node (lf 100344827939109294114947084) (lf 8043645209526441345082) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859795) (lf 5682272796012252938260) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 9328558120) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703188) (lf 136354475212896) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1777753) (lf 125351037157452) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 7969741122048971030554) (lf 3260675) (lf 3260675))) (node (node (lf 120409073868947) (lf 102259682131975) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576148511) (lf 100059182432296) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 12349038686) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 91265773895718) (lf 3260715) (lf 3260715))) (node (node (lf 1335331) (lf 136347495612427) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 102259682132020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 7305766411889671651336) (lf 1925227) (lf 1925227)) (node (lf 3391835) (lf 7674737351848366751806) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 1044953874765119568) (lf 548899)) (node (lf 55528894275619) (lf 1035953265466703883) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101460473106039095364) (lf 5771984948) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 893035) (lf 5534689831825006821388) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 12483387450) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 12482953274) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7969885233938512265236) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 100064618266676) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 85767678754844) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698496154) (lf 1117012562409111638) (lf 14698496154) (lf 14698496154)) (node (lf 3326221) (lf 891800691847757856) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 105558217064459) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 981886979388424232) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307766132901) (lf 828744803935240200) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244351) (lf 127555698294832) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 105563585773596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1044953874766045320) (lf 1117018059967332404) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13503516619794991923246) (lf 8781316788803793485836) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385055) (lf 15033524320) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 13422477384) (lf 16040583343) (lf 16040583343)) (node (lf 123159329702032) (lf 8412724209487914467392) (lf 123159329702032) (lf 123159329702032)) (node (lf 1007675) (lf 7969741119849947774998) (lf 1007675) (lf 1007675))) (node (node (lf 85771907383428) (lf 123154362794036) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115755) (lf 8265006121918684200988) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913148743045081579550) (lf 9150621008329054142554) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326231) (lf 909828290805055524) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 1035937872303685643) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 123151745384488) (lf 1597507) (lf 1597507)) (node (lf 128108608643239) (lf 7305631303900850290696) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211591) (lf 972874282844225584) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 14630469672) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634058124478159274122) (lf 1026920777310191670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7305676342096147333132) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 900805696709787676) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 15301640278) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 8412697192288196706376) (lf 52232775721031) (lf 52232775721031)) (node (lf 16510730430) (lf 7674737329858134196246) (lf 16510730430) (lf 16510730430))) (node (node (lf 50031738724379) (lf 1008906381149601846) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 1026906483659030556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622460577) (lf 936830094608564244) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 855785095410728998) (lf 3195173) (lf 3195173))) (node (node (lf 123705863954589) (lf 136348502523980) (lf 123705863954589) (lf 123705863954589)) (node (lf 55530505183301) (lf 1117015860944044072) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266164902) (lf 7305703361494888349704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 936859785516154954) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205152082650513412) (lf 123154362793995) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879620749) (lf 15704342580) (lf 11879620749) (lf 11879620749)) (node (lf 5436465227) (lf 900822185156345914) (lf 5436465227) (lf 5436465227)) (node (lf 991349) (lf 7305631310497920057364) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 109960491499560) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 136354877866086) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1026940568519524428) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 102260353220619) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 5100699688) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772459235) (lf 936857581996605510) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 1044943976341749798) (lf 3309873) (lf 3309873))) (node (node (lf 6644080675) (lf 1035947770123173978) (lf 6644080675) (lf 6644080675)) (node (lf 927851487757353094) (lf 1026922976333217844) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609034) (lf 972852292208853000) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539291) (lf 972886377069330500) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204357) (lf 3359083) (lf 1204357) (lf 1204357)) (node (lf 10773132748219717271556) (lf 1117018059967332363) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035271) (lf 126450682921012) (lf 128107132035271) (lf 128107132035271)) (node (lf 893005) (lf 6124985642184786214924) (lf 893005) (lf 893005))) (node (node (lf 9887797105876965343236) (lf 622599) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 126456320278586) (lf 4228243495) (lf 4228243495)) (node (lf 6510223437) (lf 8043681241621995257920) (lf 6510223437) (lf 6510223437)) (node (lf 206716307144792) (lf 1044949472692011028) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10403111059) (lf 105557411659787) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1035913683047710748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869901) (lf 1053967664244621398) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 1044949473497317408) (lf 3260687) (lf 3260687))) (node (node (lf 846763051944411276) (lf 1008911876090232843) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 1053944574500093992) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741858980) (lf 7969669054559328321544) (lf 129757741858980) (lf 129757741858980)) (node (lf 3375425) (lf 936845484885573680) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 119857237147676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 864791189114060854) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 693631312992616460) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 15436177510) (lf 1187979) (lf 1187979)) (node (lf 4362477615) (lf 126457259802696) (lf 4362477615) (lf 4362477615)) (node (lf 5839151123) (lf 981894675969966152) (lf 5839151123) (lf 5839151123)) (node (lf 1711434936395595868) (lf 7969786155846221561878) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10256777031044682629126) (lf 126453166161972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909018) (lf 8265042150715703230492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018337) (lf 9150612004428334268512) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293467) (lf 1044943976207532068) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 9060401228) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 123151745466408) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 828752500516749320) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 972881985465417790) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 15771984035) (lf 15704342568) (lf 15771984035) (lf 15771984035)) (node (lf 44535388921869) (lf 8265123229802647207990) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 936849886958714892) (lf 1007667) (lf 1007667))) (node (node (lf 1140957193) (lf 981870486713761803) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 123159932829786) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470487) (lf 8412724213885960978504) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018081) (lf 936831192174034966) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897410068490) (lf 1035927979182309430) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581245) (lf 8486484144393913319452) (lf 1581245) (lf 1581245)) (node (lf 123709555343520) (lf 936836691678330912) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454621) (lf 123151745466379) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 100060658843700) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 8781442887394336833544) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211601) (lf 114361558089808) (lf 3211601) (lf 3211601)))) (node (node (node (lf 900799099506311300) (lf 10470121500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684927117) (lf 109963377180726) (lf 12684927117) (lf 12684927117)) (node (lf 5302214727) (lf 9150485882748046737466) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 747678906567671828) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 5771689995) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 864776894657396764) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 1026943867054456908) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 1044949473094664218) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521691) (lf 1008908580441292858) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953575583) (lf 126450682724392) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 7305541231908302716936) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 1044949473899970598) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 1117012562409111559) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 105558888153140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 7969885227341442498568) (lf 131407546245323) (lf 131407546245323)) (node (lf 3318163) (lf 972891874627551300) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 7969930297422576746566) (lf 286725)) (node (lf 12013854883) (lf 1026943869403299936) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 109956263641140) (lf 48933703852103) (lf 48933703852103)) (node (lf 129207851638955) (lf 7969930263337716285448) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 1105972) (lf 221195) (lf 221195)) (node (lf 1062952877965000844) (lf 125356540198966) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 7449862223) (lf 1035930175722324026) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 7674638249566820237332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 126452897726504) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 1026906483658653724) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189259) (lf 1053967664244621388) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293449) (lf 7305676353091263610912) (lf 3293449) (lf 3293449))) (node (node (lf 10478164982626875817996) (lf 1035930178205564986) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 1026920777309929512) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 7674512142180183867400) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7674638261661448142890) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3539307) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 136347495612468) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 666609715228344332) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 14630469639) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243183) (lf 12885606464) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 1026926274868330560) (lf 123709085573321) (lf 123709085573321)) (node (lf 136904835801273) (lf 7969714098252183502870) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 5100699659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 7379535384781250838556) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034775) (lf 8486511200076538052698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 1044926384021225508) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 1116998268757737483) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171361) (lf 109956263641128) (lf 106115557171361) (lf 106115557171361)) (node (lf 65427854647335) (lf 7010456377123196321800) (lf 65427854647335) (lf 65427854647335)) (node (lf 3522881) (lf 7969885249331675054128) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 426024) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416439491) (lf 8043681236124437119030) (lf 120410416439491) (lf 120410416439491)) (node (lf 202317522370608) (lf 7305631306099873546252) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 1302667) (lf 16644137080) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 15033172044) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 981894675970048072) (lf 14698569875) (lf 14698569875)) (node (lf 17249001711) (lf 936849887629803542) (lf 17249001711) (lf 17249001711))) (node (node (lf 100065692762246) (lf 837769590141796363) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276699) (lf 981870486714155036) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 891787501265010696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 7674611237864660615206) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293661) (lf 123154362794060) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 1008926169741606952) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 828753600028393480) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 118759604551748) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 12685025451) (lf 13422362676) (lf 12685025451) (lf 12685025451)) (node (lf 44535388872717) (lf 9150593966940080570422) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 1044943974596919308) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1053928081825431563) (lf 3288473609) (lf 3288473609)) (node (lf 837769598262853778) (lf 125359358771296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426780905495) (lf 9150639012831959007304) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 1116992772475125814) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 8634085118581622439964) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 108864000188486) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 891803990382641190) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 128651921014870) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217785703672605851654) (lf 1035927976698888244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 972878683709308936) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277145) (lf 15570763870) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 8781623065464292442182) (lf 548875)) (node (lf 8338730055520019054755) (lf 1053965465221333003) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1026930672914726964) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062978719843958954) (lf 127552476397576) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269899) (lf 12482723847) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 105565599039546) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 8265123232001670463546) (lf 13893198023) (lf 13893198023)) (node (lf 2023655) (lf 891794094777991188) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 136348502523944) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 864776894657495068) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 1026940568519524438) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 936849888300892192) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 1116994970222805003) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 900822184887795752) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604253569890156580) (lf 6051207670890045292552) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506491) (lf 7674755355251759988778) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 10469408796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972891882211819656) (lf 1117012562409111604) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449927759) (lf 7969660049559096819724) (lf 7449927759) (lf 7449927759))) (node (node (lf 253963) (lf 15033171975) (lf 253963) (lf 253963)) (node (lf 16040452267) (lf 128655746220096) (lf 16040452267) (lf 16040452267)) (node (lf 114912791167120) (lf 8486484164185122619456) (lf 114912791167120) (lf 114912791167120)) (node (lf 1121531562716496056) (lf 6494001593950499291158) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1243022085866012676) (lf 5771788299) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 136352328261814) (lf 8412553052910864777244) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 8634103167064992415834) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 7969786163542802956324) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1008916276754251848) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595545760) (lf 1117002666804314152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012120989734) (lf 6125039683181291503624) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195205) (lf 7969930285327948841008) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508196) (lf 13422362664) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1053955576127045770) (lf 981884780365316150) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317387923504) (lf 7305658327697637818380) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1433735) (lf 837755296490422283) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 16643981388) (lf 3691421747) (lf 3691421747)) (node (lf 14497235092) (lf 1053952271081717832) (lf 14497235092) (lf 14497235092)) (node (lf 140753999085758) (lf 891795194289618966) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 32437673631771) (lf 100064618528822) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1053928081825824796) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12986944728738332016672) (lf 891789699885613068) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 7969786164642314584102) (lf 3244321) (lf 3244321))) (node (node (lf 87046201075363972919820304) (lf 126450682920971) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1017928978064261315) (lf 1117012562409111592) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9076870068535266394278) (lf 7969741112153366380552) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375437) (lf 972886383511928902) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740061023700435124228) (lf 100064618266635) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11476967565) (lf 15033172020) (lf 11476967565) (lf 11476967565)) (node (lf 100344827939107644646129676) (lf 8412580091001303466042) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 7305586274501646270484) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 100059182333963) (lf 5436219409) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 126459138850916) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348809) (lf 126450683002956) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 7453250302382673575962) (lf 3293443) (lf 3293443))) (node (node (lf 6862900449933387776138) (lf 102259682131979) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 102258474123304) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024067) (lf 15570763899) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 7674737338654227218470) (lf 3309867) (lf 3309867))) (node (node (lf 2617548835) (lf 1008926172627337306) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 102260353220660) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930564976683) (lf 7969849198544423469064) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 7969885257028256448574) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 127557308235856) (lf 77978150488493595035746308)) (node (lf 55528894308389) (lf 1035953267949748324) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460469257547055112) (lf 119852807847988) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315742821) (lf 5682263784414951669772) (lf 7315742821) (lf 7315742821))) (node (node (lf 42333143965709) (lf 12886007872) (lf 42333143965709) (lf 42333143965709)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 8486529196882861523002) (lf 6510223439) (lf 6510223439)) (node (lf 1693419988264583256) (lf 1044943975133790228) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 100064886702132) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 981870486713958428) (lf 135802505322663) (lf 135802505322663)) (node (lf 120410617757850) (lf 1026943867054456918) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 87967239012384) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 105558888153099) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691421881) (lf 1008908577555300392) (lf 106115691421881) (lf 106115691421881)) (node (lf 129757943210210) (lf 675614715459846152) (lf 129757943210210) (lf 129757943210210)) (node (lf 3277119) (lf 7305766433879904206896) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 109961632350236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 837769591349788726) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 7305586270103599759372) (lf 16040943847) (lf 16040943847))) (node (node (lf 647199) (lf 15301927012) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 8634103152771341254720) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 747680007824130070) (lf 1007725) (lf 1007725))) (node (node (lf 47832446984211) (lf 123151745187851) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 900805692481929244) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 9150639022727563657306) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 1053952271081603083) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 125351037075496) (lf 4765294659) (lf 4765294659)) (node (lf 135805726957799) (lf 7674566185375712411656) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227975) (lf 1071984266475061296) (lf 3227975) (lf 3227975)))) (node (node (node (lf 738671712145571973) (lf 3219847) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 90068884532267569981440010) (lf 15033172008) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 1035927976699150390) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7453250294686092181516) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 85767007469579) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 15435874390) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 8486484168583169130568) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105593) (lf 7969885235038023893014) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 1026920779659116598) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 1035913683047989276) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441441) (lf 101165137092630) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309861) (lf 101166210383910) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454623) (lf 136347495530507) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505150469) (lf 1053967664244621352) (lf 55530505150469) (lf 55530505150469)) (node (lf 9076870067985174806694) (lf 7674638242969750470664) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490125) (lf 972888582535184458) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205152083120300038) (lf 10469212167) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15906250917) (lf 16643981364) (lf 15906250917) (lf 15906250917)) (node (lf 5436465223) (lf 900822185827434554) (lf 5436465223) (lf 5436465223)) (node (lf 958565) (lf 1044923084412551188) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 9060319272) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549291054346977352) (lf 1035947767908483148) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3449251) (lf 127553684144154) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 102263910219834) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 119852807651368) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 127557308424272) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 7674755353052736733222) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 1035947767908483083) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1053944574500094004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 74773099479048) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162463) (lf 108857959956548) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3391851) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 1053968763756265483) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614601) (lf 136347495530548) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797112474236461066) (lf 1105996) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7449468967) (lf 128655343566906) (lf 7449468967) (lf 7449468967)) (node (lf 5436448785) (lf 8265042170506912530496) (lf 5436448785) (lf 5436448785)) (node (lf 136905775456473) (lf 6051225692985136201750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 109955995041803) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 819740899189112860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869853) (lf 1117018059967332438) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 846764701413179532) (lf 1026926274868150283) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691389089) (lf 900825483422728232) (lf 106115691389089) (lf 106115691389089)) (node (lf 129757943210148) (lf 675614717204676616) (lf 129757943210148) (lf 129757943210148)) (node (lf 3408193) (lf 972874282441408560) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829174300739) (lf 864791189785149494) (lf 58829174300739) (lf 58829174300739)) (node (lf 16040911023) (lf 7305604284502109274124) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 15704580202) (lf 1187975) (lf 1187975)) (node (lf 4362477609) (lf 128656283091016) (lf 4362477609) (lf 4362477609)) (node (lf 1794259) (lf 1008916274136842312) (lf 1794259) (lf 1794259)) (node (lf 2105581) (lf 792716004097916950) (lf 2105581) (lf 2105581))) (node (node (lf 10256777044239291965446) (lf 128649974415371) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957843482) (lf 8412616103305648078876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332689952801) (lf 8634112177562782056544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326235) (lf 1044949473765752868) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 9328836684) (lf 12819095707) (lf 12819095707)) (node (lf 5570650179) (lf 125351037157416) (lf 5570650179) (lf 5570650179)) (node (lf 128108608413863) (lf 7305649318299359805448) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424585) (lf 127556101013566) (lf 3424585) (lf 3424585)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 15772115115) (lf 16643981352) (lf 15772115115) (lf 15772115115)) (node (lf 51132458688581) (lf 8412697182392592056374) (lf 51132458688581) (lf 51132458688581)) (node (lf 811091) (lf 127555697999884) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1008892087498440732) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 125358956118106) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 8634085142770878251080) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 1044949472826228758) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421711769747) (lf 1053942377423388726) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559197) (lf 8634058096983858167836) (lf 12953559197) (lf 12953559197)) (node (lf 140752589619360) (lf 972865488697360416) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260711) (lf 972878685722574886) (lf 3260711) (lf 3260711))) (node (node (lf 123708011454609) (lf 125351037157387) (lf 123708011454609) (lf 123708011454609)) (node (lf 47834058006599) (lf 100061329932340) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 101164197117960) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244369) (lf 127557308973136) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960357789828) (lf 327687) (lf 109960357789828) (lf 109960357789828)) (node (lf 15906152589) (lf 12214435894) (lf 15906152589) (lf 15906152589)) (node (lf 6375989323) (lf 102260353368122) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7305658332095684329492) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 119855827861544) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 85767007567900) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1035951066443415628) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 7305649331493499338784) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 1026922976333217803) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 864791188308672552) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007331) (lf 7674476113383164837896) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 972868785286086694) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 1117012563415990362) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 981890277923356724) (lf 1646665) (lf 1646665)) (node (lf 131407546245291) (lf 891787499318853640) (lf 131407546245291) (lf 131407546245291)) (node (lf 3342687) (lf 114355518177348) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p35399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c00e90928e5f0aa4165472990561ca238dc05b0176016c38d88450e5e44e409d516b81ee067a8b4c4e109b640c28b3c7b30dfd1bc602d808b0de245128b2c83b0f521e9c1ca51638e6e1ed28b0c067083a16fc1fd515f877a44ea862d0c50175426614b9098a2bb1494818515b8206455a8acc7b50f8f215c3e3515781220a8c06c44518126114238bc05b01761c5c42a86ff00e6001c84d50c78176431c09e4455812611528aac067054a03628a9c40f0949453e0d68087229d454617b90a6a29f044417b90eaa29b00e404e514b818a0b2a8a4c7030ed5451623a805b077a45128a3c05b228b10241f35141a28202ea8a1c6f50131450638d870300e544fe2aa84b28e431c8405d513d80b604f289dc5f1088944e6179823ca26f1c0c3ef46eb80b61baa89ac7170175426e84d8230a25744ac05d51338d4e0caa41fc85d107e1992898c05b049200f403747718e061dc2897c0e504960a44853512d83420304069837121a70e3416550a780b6434c3fe8761045e004400390a6a1a7016c383873321a543168628234a2571c743cbc82b0f2d44a68648738a15b005c05d90ad0dcd1dbe3fe876e828f01940a3512780ca045489347b1908a1ec2893c1b902891ef63cd87bc8deb1bd405d47198e3202ea892d10b0729448e87681caa16f07f485b512180b6037404c8071223f1c0c3874253866e094a88ec51b0972149c286483780ce20da88dc08904a544661278763109d445e07f83a922191e2642e87888e571cac42a87230259445602d80e5034a072c09d90c90e9d1db6415876ca22703fc16551118fc21e6c38a510f8ede1ff4389510d854a0b2a885c84b0f4144263fe86eea20f0a9411e51058d32440e35e884910ba216a3b1c8390ec5425e05d909700e1440606080cd00f143fe0328115028d20de1528836a1fb12d42a547ed90ba1fb287dc41d095d43e615f839090972134425471f8e3e02ea3c3c67905a20bb237ec6fd0f0d43de16882eaa1eb123406c50e98cf243a2879c06503820c240a150e985a243a23b4c0bb215a1da23b3c8550ecd41a60289068a1e307dc2d28236a1df21143ae50ed8e9e1c0e4228702a1c3017c12590e0a1d7017405d90c7028143a6175907d0679439e4338786a1cb04042aa81e8a1c719e4175908b0d31438601d806e8e1b215c38650318cca1af4818883ca13f199484f880aa1b3022402f81f721b209543ad90df90ae1da2862d0c50eb943060ee83b28eb3017c86c46f58e2e215438546f18f7a02ec37a87208dcb1d643b086e50de21bfc3dd90c08f6f1c6c05d46eb81761c5c38d86e50dd61bfc3db90c1a18201ca86ec8450f6d436e3b087fd0f7543660fb8230a1af0ef427183eca1ab044486150d380de001409d50d180a2411203cc04f00f1433e04990cd89120362865d0c70175430e86180baa193211439750c78e5e4316422871aa1871c7482c813a8eeb1bc43ba50c180120f9a85fc8550e5542f602e803d01ca42ee03790b98176425e84b86fea16f0ac40338307047942d6415873aa16710b426550a3a1461d62858c1ab027542be42a87588e6f215c39b47b390aa1eca856c8570e3142ae3a581cca15303ac0e580bb212e1d2a0b9c08f02e51cc6398882b0ebd429e09d806f214b1cac851c8550dfd428642b8724a13f219c41e509d8de21d8240fc85d103d426e3b080bb0de21c7a0bac08f02e942660fb822e82eb04740ba509790aa1c5a84ac067056220de0fe823c80ff018c03f46f98df220da42cc8590d79424e07c80788f0b023c0ba46fb8df61e1283ed07d0f0d082610382090ce5424627f908f8bba1aa2846c67d0d2d41d683a8786a11721243bcc85d0ef11bde42586f70f420e42844c2b70721421e25f84cca1031af42a6908110b5421634686df064a1ab23cec20100691bf637e879ca1071e743c0c8670f01420642e8800a0ff071c1c9507d90ce1dda828c2ed0ef71af4828877aa0f70b3c11582fa9083210433250798d121b3a83bc1230ce51fae43387eaa0eb219c42347e390ce1f8a839c84d0ef5161601780310b091eb627e86dd0d511b8e1ec80170f5a215437150718d2e152425ac84b109a200a255c4ab018a12d2837c6d70d5541b61bb834ea0d7018c07d8078a0d3018c216807ea0cf046409a503b878a40ea832c135005e0892831c35906a51e4e42a8792a0c31b6c82fc35d0d89417606280d503c50fd603483f480f7018c07c807aa0b71ee482cc82b0e61415e1fb85bd8b6616f433950558196034401a50538d7a203c828c84d10bd080610082030ce5413e034848f07e9413603486a90d160ff2825c063020210a403d50498d161aba823c0f90fef018c03c41eb90aa1fda0f3c0bf019a079a0f2c1eb01820792822c063085601f2821c6890d59410603180fb00f940fe07f83a9059540f625287b310aa1f6a81dc093091e11322acc5590d8940e635e839110b621743cf503786c21b1281ac35f0d8940ce28586bd0fd640c64338858a05f1acc30c843d0bf140b633a86990b1a40ae424880d90ba2032814c6b30a3a10f428744a7894e12a406c5027824a05c2812c66d0cd2174c2e682b304791a6e33a86810d35408e26084c30069408635a82d706ca0cea80fc2050556091280dc51b0d66149c25c850a893313bc24c901aa03b08ac12746978cea1a5a80dc3e10829) (ReplayFast.packedGroup 6 0x42bc3b390a12132095c17b882d025d483608b81b7031205ba905c0e3008a119c04e51b78c4246da904c16f02e60494288520780a210b403e52058aae1b12901c4290101460e0e08144a1b7109c86d45c78b06460a2e0c5c10b8e19ca900c4bf0a2d47fe34886cca3fb140419851fb87920f1c339471d81120a6419b871c8eaf1d5c37750a3a14608c28fcc2a7073a47aa8fbc5a107f147d624583f6a3e7411c0dc801d028947c60dc8144a3df07bc89890a3045d47b6211807ca3d7040c16551e981fe471a8f3c4790f89479603281c101b1478e0178134a3c30e9436251df85e605228eec039081e119c038911f0135476e07d9134a3b343cc00e87f6a3af15d42cb51d583820a9c1ce83090715474e28d87aa8ed301943b451d1883e01f28e7c103095d47361539112a39703fc25751c98a0a05728e3c3a10595471613d86c4a3870e7415382caa38315ec30751bf876e0f928dec6230511461e0e08065230d46ee0e6809b23731c343a643c3878619928dbc5750c1d46d689b84a4a36743b40e6510f8072037488751b185a20cea8d7d0f720fa0cea8d6c467013546ae179838aa08b03f482251a989160fd28d3c5b907f909fe24584ac84fb09fc13e86c4a34b138c0a050ab8f8a42aa8c6d18d039944a609e912902b5466e8cd838aa34707dc8578767045e095c17991a186660e2a8cfc5a107f946763818072a2db039c147916c8e4b00ec392519b856a1b328ccc22f05e60c9a8cbc3b707cd46562ac81e8850b188c1414281850a1b0c14051938c3620228c8c7db0949463e0e5918da29a1d3a8c0c72500e145d60e081488617217483381350b26046c339830b0d420cb28b6c1f1007a09548a4806ea2bf188c1435153808607c4887c099221e09528a7c70f229b1c9c09651478d7a1e9c1c9513d835e1f1289dc06f214a42c2821c6d7208544e607c9135809e1fda897c85b100e1522890c7d710b543c608a8144a1d30ffc28150db8d4e17a2190c0530326460218cc3190cd60c8286cd0db07cd1c6e033871a8deb021437a509b80be426a862c05f2189415e03490568de311f437846e580c21b9285ec1a52179094e0448252a1af03a48a95065811644ea433c08b22bd219614e914e90c70184878486188fe435a42fc0852241217602a906490af06948ba485580d245b2426c069227121160d2913c90870694897484188ee451a41cc085229920be14b90d8905b1ad4874407380b601ca037c05b00dd01d602d807480e3016c038407780b601da2fcc6b10bf117ee35885fa8bef1ac42fb45f58d6217d2285c6b30a15163e33b858e845f017c117409d810a0272050c08501410956044825482b7021c0ad415d810e05721f4c06107d10f9e03083e68133021404c44438116110a1f2c06107c90fb603083ec87d701841f5423380be08ca11bc05f046d08c602f8230846b017c11a414180ba050209ec05d027904fe02e813e8277017409d44418116110204dc0850135027e042809e85df19e417742ed8cf20bb2178c67905e10bae33c82ea84af022412b44458116111234cc6750d310cee35a833a8a1f1acc287450d8d6614321a0c6b506810cfe35a833e867b1ad419e469d8cea1a722c8c6770b21162e33b858a8b1b19dc2c6407980ca01e2415c84d1081206642688188f7f21343df480f909a203a404c85d10851f4642e87d08e8721743a146e9908a1ba2393c8450e4d1f1642a91348f5321543e247a78f521e9a3c8c7a90f211dfe3d4877e8ecb1ea43b247498f521d22403c809100d1fce40487f28faf20243eb47c390121f0a3a3c8090e8d0f0e41c83c2904720e4411481b9072206a3eac8390fa91f0641c87c0902320e440846f390ce1bca40ec8671039205e43388168f371e6c41747ff8f361ffa3f4c79b0fd11f863cd87e08ffb1ff441647578ffa1d5a3fdc82b0ff51f9e41587e68ea320ac3a846e790ae1b9a3d7c8570f5d1d5642b87548d7b219435e485b90c61af2421c85b0d7920f643086bc8f57217c35e466590861992379c83d0cc90f0e3d583c2802f1bcc00b46ef8dde005a376c6ed002d1ba637480168dcf1b9c00b512381ca016c891518b866e06b414c836ea133017c84c50b1822201748584159834605628b0c48b22c1441e0339106a1ef19e487b511d8d664472848c68b2121419e02a9066889b024c226423d80ce08f2227c093089d114e0498452848b019c122424180ce090211fc067047d090e033824284c7024413143f780d20fda0a5c065029502060318080828b01940a2407d80c601f2813c08f204d05c6047817082df023c0b743f980d20fe21fdc06907f5413e1e2904ea083014482050d181fa434280fc067203d462636c86c4a30f0ad487a47258e02215c392812ca30b15dc1e75123a24601ba0acc087021605e40ac51838b0200d2870c0e721c1460607980a7811a029a8bfc1b9029301940a4414380ca06e40a1517d852603ac1c782c4a12701940dc9092a2f7013407887f6a25744ac1b943fd80d20ff28bcd0c90f291db61ac83508e771db439d47998ffa1e623aec75d108a1e523e6c79b0f9945de028906aa2130214070804301311d8600b91090ec145d6084813aa2e703d41655171842e40b23b4c1b901b11c763b4825681771c7405d516f80a2411a8b6c42500f944e6081848b01b11bd637a809ca127)) (q (ReplayFast.packedGroup 6 0x2f43fb80c71112225444188ad02aa229445e8d7b1b4220b427e81e31dc122f644180bd00361fdc015808f1d42362c1158249117a3a7c75185d90449368605e801b0fee1b7c065802d011e35ec4168eed1dc213641cf8eeb07fa41342dc9078905b0bdc124882c9af702340478da31af60bdc0c08da7073e3682736c87d240200a400d8135019200ac11e92e3111a225416b808f111222b417681550eee39b473890e705ee0cf2900c093011e4802975c08d011e066a974c35f011a024404782810752066a973c62520c14b9625c9028a5c7031c014814aa5c300e403752df8db61b422d8c5b10ce53b86046808f1dc239c40c08e38a5bb20f437c8644a5b720f4408858aa5b30a1c06480bd05954b5e00d802b04494b5692785f6a5a70bf437d8698a5a31ad440452cd8d024b32967c61d10b54b263bf92c8a59b0bf434b86fb8df6214a965c2d120a1447e01c8071223e20e2964c8530d314b1e1558205047d4b16852813aa5870a9495f420d8caa197c274420b8416083433952c181120a3c38f52bf83fa08fa95ec361014d456623e83bd07da456422252bb820612c295cc111218d4ade045847f0f894ad614e81b50f6d4ace29d8532a56306fc957c34902dd4ab607f92ab83760362954c49307f54a9e24584aea54b06ec15383a107154a8e30d926ca54340ac34c529f88ba115c713529da48a17da94dc64725331be44275219a4320f9294bc44d0c214a563f48708a5270c9c3565291820203cc716528f8a121102946d11f01314a2e403885aa5130124096528781220ab406c518188224602942c1090222385a941c1230f09431e02e90c6a293452488d528183ee446a93fc6d90d9949f62be927b8d2619ca93cc28f03e2095293bc0d7018a08fc00f807ca4eb06f408e814aa4c3123c93050cb834a432c09f5273837e0d24156838aa4e30dd416e834ca4df0f84805526d8ace1632935c817101549a636f86c4a4cf045c0b752658e862002931c4bf099549861e283f6a4bf189436249f7a48227dc235525d907a1be432752598c2e490292bc4bf09a1491e370855aa47b1e2c8398786944b097c8314a1f8aea1822505c1dd075d27de40e87ce939f20042a4478d82d2144a19fc7af0fb906460c886d91416022c042833f0f1a1f5492389cf13cb127430e846c9343495c1764985826613424adc5790aee00d23ecc52324790cfe19f89f703221b5c51286d91416256c42487d909e227924adc1910db2282c04387ed223a27923ecc33f13ee1f640c886d91416146c35986d7144a19d4360869b12b61a444d0867324b226141c186d5069a189c3018a1f0c2a493c4725259810e02241a092578cb21a5a4d0c08701120b3416e92568fb3064436c8a0b0a361acc36b8a250cea021c04584b70a1e1fcc42d861d139d0cfe25f924703221b5c51286750db2282c36d89a10116021428989cf093a187423687d90faa1d2441e923d0d6a0cfa923c1910db2491c5055249897e144250ac169136b12fc289493b8cd214420c8c1910fea1e443f88823136a287c30a9241142a189449d49b583221fd43c8862312771b14043808906b24922472c08b011218542fc4651a2160e4a0edc1db03aa036219fc98502d223920c8c0870112064449d89f7139e149447284bf0a2605a44c2833f0322194449d89f7139e12fc288852511ca1e2c4258361136a1b142fe86cc936b19ec3448699144924ee28e89ce8ca3287c4e786bb010e022428e852513ee239425f851302d22614328833f867e0d041b182d70da21a444ad4651811602243c5878d1096208c2fc85fb0c4e195436684cb0d1213b434b8a24832324ec4fb86511416064433d8689144a1a6442487d1139e18744da524f904620f24dac08b010a11b424a849b0ab613ec4da4191897e144c2888087010a022436886cd06c606fc15a84910c8218042fe8605139e19cc362861d068e048c4c2816f0d6a0cfc0c887911a9a1af249dc0870116143c25c89e48ca349744c2925911ca493c35d8651010e0224830893b13420b4491e834121ce1d0292ec65124a9496e12f860aa4b3194481b524f8ca2493c291903711c9495e1a08984a49f1944927898524ab0d64362524fa49e1ad404380891276494e42c82d121ce0d02928c3570d89493e33c893aa49b097c1a65121a24248fa925c7d50fe149264c2893b104b0b441a04651a48e184c4128651139e48fe0458085247d1946309808b01121f549248a150c42287c35885fb0ca220f2924c6132482188c50f52418116022491c4825a48e184c0458085104a1f5c92052478a42273a922c84b1041490e8818696a483273c91fc49d08d948f60438085030f071c0c3523ba23a1fbc4258696a47315a42fd523780be1eec86e909d246b1edc0068230a467022c24087c4a463023407980d88ccb16ac40d8664a45f0cdc1b9522d80aa0892915c70d0f6948a61f3916700e5489e02e84e310c2416c0a052258082017406f922310ae42fc3855223830202621b7c293071e0dba910c57b0c11487e149838f0e3e1e641b7521d81c2118402286f4a43700fc20283e72433459c0384f9f9f3e3e9c2088f9a9f3f10142058f9ea42f013405352158552484e2468640a42304740a1520f837a04740b751b9813246e40e6516d83620bdc09d412f849645b414b81f70076438408486ff0e02) (ReplayFast.packedGroup 6 0x944a682251b86091c6ec839d1bde0bdc48a821712ad4dde1cc9375894222c247bc903093a23da9b9c3991dba12540348063085d4dc615f8394a6df1364754521b876e486a9b6c06900ce018c6e5936b9e4209347a5536980d2019c03184070826372a9b3c21726c525362ec85df12994d9612382491bb14d8e95193619cda0baa9aec3b707b14d6e36b86a89ee7221c44080670032009411288b7042e3c927a0c5dd20113b76458889b09de228a75bc2491e5d0e661cc806700320094451935d1d6e3dfc440824920323d0411285df26b13ade1cc88a300ca3dcc76e935b1d6d4d7e38087af07b13ade9ae806500ce3adc0678881049647ac75f535b80ce01947b98eb70732228c9ae935b0dbe0c94804868b0d5217749ac534f92aa28241158902a01322049a7888a9ee7228c9ad806900ce13647b990090dbe0c944588881111613bc115889b212222ea804c06911461364804839926ba220403380691ee6033c12591eb1f514d76034806500c638346cf84d91bfd4d6e1cc9042a6b3019403480d1017e12cc8098edd2012102c26c89a8828308dc3988140a6af0e349aa4ddb848e376a795c16903310e661cc86a709fe3caa9a7c22b11753cae36b80d1017e220425980671e564d5c7be824b1f6609cc9a7535780c6382a9aac0cf017e0b2a9a9c37706ae0ec29a8c88721ee22429a5c06700ca0e0c16e83229e57019c0318e0b1efa092479f43998dae1a24033806320de3cac213934b1eba37949a08881049609247c98f3707324d3e13b86c48733019c7ae80651d8e0e647dd82f711154d3645d889b07c2228a795c0d1017e019c03184b31eba37949a58881049609247c98f3704ee41824d9c24b04923caa4a6c94d045626ca9a5c0631bca019c7ae80cf017e0b2c7c99349849622029a3c06900ce15cc2e94f3380d2018c6f082491e654d1603480631bc2092c7c8534381a202fc259534180ce01941bc8318a67f10b4040533d8fee007c11e533b8e0a1ee420483e5001201c21b7c1a706dd4ce6148909a8dcb1b9411853378cda19c4107533586b20d3a999c1bd02894cc61db840307c94cbe0f7932d853e08c28cec4a5233a1f7a995c04d26054ca60108027005a00cc81184cea64f11d422b932588820f64991c7b10f914c8682a83f6a63f124c1fb531d8af6184298dc5bf257d4c6606a80c503d14c5e34886cea62b0a5407087b6a627082411e531186b61b12987c50902b94c360da82a106e54c2e0d5811102814c2602e81b30e3d0f361e68672a60f0a5c11b5305831a499a981c0f100f94c06328869ca5fb063c93352f986c2066c0cf81170f0949c62488601079a113a8e0c1db0ac13cd641e88230be93ca641187f09d47053419e4e4b86ae49c2682c067047e00ac06c4a2b909220342c54a278ad215b46824a218d1e1b324bbc61f12ed285e370905e9323013c03f49878ad2162a4c0c69106f24b7a4bbc3d50b15259e4b388110b1a1954330869921160bba4b3c77d109e0bbc4aec6590d3125662b992f692931f5c409493d8c5215b42fa48ed812602448e04649905a192448b86df0d1223b248bc6df1d451dee33c877a920b371c7ab84051eb123b647986ad09fe1792324c0c90c920d7441680cb0126023404889050bc646dc3128641050e0a2415b821111d924467a28f5b0be23d92476c0c9005608f44768a2712ce2444515822b0c523d92476c95d0d32212442787790ec643dc48b893d203a23b2482c35d105a024c0468091130225244ac91b70c46183c4828287051218342b2861b056e0844313864712c216324acc9090196032448686410c523fa24a4c95d06ba20b406580c9012602444a48f891fb21a64424880d12b2190451085f11fd12566049808d012246dc311860f142e0a242b2861b042216324a4c0c9005608f41ae882d0196024c0488977129219048db89870c3625624a4c0c9005608f44bb89491fd1261e4a48093011a02448db862312b20a1c14482b70422191c9518961901e20d24a4c0930122189c314894912c12606064802b047a20b45138967122225de1158f629293188c306491b8d1623ce36f86aa8c930d744168093011a024448d894905020a2415b86130c4618944798971131a26042b482170b1a3cd47258f29101a11742f888330c9125264a492fd012602449808981236e2634358861512ee35ec4c8497d82520bba4bbc82d2602260406580bd005a1b7c97c897d12ee4c0c2ef85d912d612cc1fa898709420f847e653038d121aaa980c01b0056161c11252ffa0e60baa97ed2ff12fa2294468851f25f9428e8518072a5ff146c97ed20112f14bee3f184eaa5f320b4370868909fa1ab297bc5db0b2d4bd6342856d20614bce24d8644a5e3159c33b9030a5df00ac11e51058cea1ad488252eda5921e1a974c8490ef21e1a971c2ed209b1dfc42986969dd7184c3624ee18c4e1b3a751c35d24bd3a860468091050e0a0431292d69d3f13ec2654e718b1a39b6408877c9b4f0b3c1764da1811a023c0ce48a586be023404788a488770b3c8714439887210ec856495d8d0219f44ae477b8ef643da6c5c8490ef243da6bdc681117b19d4882482d905a0cb2452c1dd033520b636f882d06be1b1400d802b25d21894112488d8ad2163243ec43d0a1520b6064802b047a4b8c736887d111a4804014801b026a))) (q (q (ReplayFast.packedGroup 6 0x33c034806500c601647378d891b6206546f88db51b3236142aa81b31bf60c8423c8d7d008a038c233903f277237520cac3ff00c635fc6c18db3032a13f49cc8df89aff018c6bf85551b02154c1ff8e751fd535fe20084830a6e033c03180591cfe365c6db81b309c60c846bf903f1bae4da4042829101c21c826d8cd89082a21cc03480631bc2377c6d884010aaa37926c4c41507fe01a40318d891bc2377c20093a51bc936260e18d8907fe39d26cbc06500c6365c2008d9a9b1310544398d89231139fe0318eb71b0d39d635f93a50ac136260318d890d861a9c50b83309b133e846c44e6f882a0ffc034806700c6372c6e48401274a373220ac3ff00d2019c9e08415081e39bc9d28f6e9cdf4f0443988b100d23f049c693a70aaa154c73a81a91cde3fac7444e6f8aa601a401180191cde3a5c362813509fa4e52737c553272e1b1403480651cde39fc07280cf019a285c1ac91eb1d0a092c421915105e60e2c74653978d4e008c00c93969ceb01a47f58e74a74f4e9c9c6cfc1082a103c9e0887307fe01a47e6938d2015481617b8842832b065490251b3a36601ba9c6c6a70662285c2814fc19f8210542078ff787fe034405f8069095e4e327e0d3c11f8201a4440824b04923eac13b8f3c9f8321cc1ff8ff69d1f15549a14415a78221cc1ff80691f823a3c20a8ff90d4e4f149e48f15032a155c9cc86c4a793070c9e3c6d90ac14f160348ff921d31a9c87447c18ae6165a20ad3c100d221cc24a8fc109da3fe420a86a70f82230c9e1c84f0d394f06204840511620ffc06880bf00ca228c27184af1da14efe3d383908a671ee43fd8532a77b4e648f0d35507570eac8f053b985221bd29dbc1ef045d4ece0c580a69cff019c0348e7f05220a747428e8d073a4d529c3c4e311454da63ff8532a397472c6f084111f81472e20584031bbd36e633f869690e722c40318db9275221cc8e59369270d4e0e36c855aa6d3472c26a88a2a39701a403180651bfa3c6c6cc487380d2019443993692766104c76a8fa509ae472a439c06700ca102c2048f791db621cc7d7508b8d32422c1764873890601640d984e310e64d2e073824b05221f1486386ff000a01ba8e5c24b11f53c6e26b88a29b730ffc6dc93a500d24d2c78d840b08123f6a78dcfcf08263f326dcc8b11b720eac9aa4edd9ff210448064db987fe472c2af935507fe4d0c1ce93b71e363b7403280631b72381c6ce853f1fe3138c4ed4f1b8906019c03280590812102c78d8f791db63fc407284e310e64e0a9dbc3ff268601a476e9375200d472e06880cd017e0ea40f491cb0ab54d660fb909a916322c49ac93b9276d4eee7368590a7734ea420584051ffb10247fe53b791624d6403493a927664ed620884131fe54ece03493b1a00e103c7fa4759852e1d628f7c24923dd4e8e15b824b26d94d66458806900c64ea49ac8dfd1bf610346f8535980c64d649c3ce07080237d29acc0631be7101c2018df2832b008c00c819502694d2e03480631bc2379c2038de4a67336a4826c35902dd0e961d291ea9fff091c99c4d71a592369a458c3ff274a22c40318d711c1237de2008df69fef1a9c9cc4feb8d8a3e86011801906c204d27b6c16905ba0d3a78bc6912695083610685a89ae322c403180691bfd22c64588d71080a13f427693869ae322c49ac8d709ae741343c34d719ae235cc2048ed39ffe155478b4d7380d23fda6b8c0691fee0394276806700ca01642048fff09fa228c43488c31da635c46b98fc91eda0f841ef867f09be1a5c42381fb27460a741488feb23f23e829d7c21712694eb632c82eca7570bdc7f6536980d2019c7b893691edd22c69ac88b0a7530ffc9d253a787fe4d0a9d2c0d1017e12ba9d1c1a501761c7c3a8909d034a08dc179832f071a07420fdc1fb03f21bca9d0c6970de6211a9cfc4d911454e063dc90dd20b21edc005813ca6b314dc9ac490f8456243a9acc39927024d629cbd3970d894d661cc84a126b20ffc06880bf00c612cc2818e06a73b15a430b858c9bb715cc2cc4dd19bb637429cdc7c310a1269647481c713494e6631285eaa72f04d49cac35f06614d669ac83ff0732140a9acc4a107fe4d629c9c5670b154e4614e91508bab1de417845d18baa199c2e8538f819a02fc0f4538d9f9a4e2e2028fc4a29f06048a74ee3a7163b8c0bf8e46a71706040bc8e3ea71342fc09d53879186228c33f869d1092211c3bc87e3110e0bb433184e8a70b21b43e2538385ee0a74865538189ea13bc4f5537f873e07a29bec3bd08814ae60d592b8a6f721249bcc77905d54dde10b90f6a5d34ba434e514fa29e026a9b9cdef1bc14d6e44088b726ce22ea914c015000e48a2837c68920dd3cae1ad8f2a91ef13fc44d439991ee0e6427f935a8f5f00fc03883db0f5e1c02767c40f1d9d4d6e9ba889a9d6f01a475b8409081e3a3a75bc06900c636142008d829bdf10242078fc091e71a3419288f292af497c11248f791ee1b7c4ab8dd98d121aa24abd377113623dc84293730bbe17748048f7291ef23dc4a6c327208523de4a6937726e60e6434688f726b6033c05f8019004a226c44b85df059608947b982bf1d6d25369bb9373019e02fc0338063003200946e790430d121b5c354894d1136177c1658dd9044a370c1238880929b2204842806700c6373c0328d9d0032) (ReplayFast.packedGroup 6 0xffc0338f69032a01641e893bd1f392326097810d07fe23226a2d38702192326464850289cf04bc1a2810d00c6139c46186a71146138c70744e7825e13b4086819502520ffc034806700c6228c9a684e309ce134434b86690cda213c2eb86f90c4e18dc45f86151bee191246fc51308a923269c3839890df01046be484383de3ffa3a6c6f70d391c9694585508e2712cc2b8c5530d89155e88d876f25810f7e179927287a30694072810921c2092c14886ff0e0642fc857884507c20f7c91a412f8aae04341e8840908164ea41a286d90ac615c40978fae8ae3019c9a48f788aaf0ffc06880bf096604341e884090816228c271901287a30f449cf810c89cb1b642b143d187a2043221fc3950aa2201c3d243d180c64e1c70643c38252134a1a2c06300ca0d146ca810d1146138c6f44345821a10247fb431983660bd6271813c821b0d1417a806907fe065408680651d860f447478fcd01d2019c7ac80591fa206cc23c83191f220f0c14890e1270a1bfa18cc2f5068a065403280691d8604241ff810d07a23a3c7e680e91fa206cc23c8319019e02fc8e3431980ca01a476180671eb2016418c8fb9053a0bdc43790c2882f442c34e43d180ca01a417a8ec31f9e3c6c7e842f5821a0d1403483ff05ea3b7474782f885eb04341a2819507fe01a41e882f50d4e140c1a28069032a04341e882f5019a02fc2ab84170d8a0e9c1b081e0882f0d140348195021a0f4417a86a7118613b40948613082e077443c867509a212fc45188a90cfe1acc28f9242882f04341a28069032a0f4417a86a7082e230c08484ed007604a406680bf03c205dc34e88470fc604b42688723096e228c85f867f09d206cc09d82f32265105e03480651d9e3b521e8c12907fe3a3c26942f99ff2103c80542f5a76a4ec2097c3a926a904361a2819500d20434786812f1e160bd413d91e085eb01a401d8e4701ba0bd417c870f01310be617a806900ca3a94084803b22990bd60348e4701ba0194752810900ce3c0c01d80cd004605dc771816f06660be478981b1053a45441248eff04ca0bd217cc023019a05bc199806925620bd6783806700d23c0c0fb829701ba021402c911b0ed61dbc374871310720f4478a412f868a0434034806726923c0a086c195068a00ec034806700ca4ea409782f905ea02d40d281a71d863acc76a8ebb082643841258ed71db21bfc38086a7215e42840968011021a08bc96688c285eb0d140ca806900ce019420b8f6f1daa3e9417a90e0882f0d140ca80e5007601a40338065094207343a787030e4e10fc87084171d6510fe03480651d76105e084812c878701a403393451eb10be609784e5068a03940ca803b00d204a403380650786105c25082f91eb23b0c0d291b3033e09d479942f987fe06541a2812f082e104c17c810926ae10fa17cc06900ca3b5c17c8ed8887f039401d81a5231d105e09793a9068a0654034806700ca3f347b78ed502124d541c6839d275644521e1c12f10f10be635393bc85eb0424392412fa7520d140ca80e5019a01a40338065004605dc0c08179025e3dbc76a8e631df206940b7833305ea09d41348f3b1f1644c40f7829722910bd601180cd02de0ccc03280691daa019c7b78fa51192438412591510dfe3fb43b392b125023e2a097c195030205dc03480bf00ca006409780a71c6d04be0bb8195030201a405f8067003204bc0538e4e825f06940ca810902ee008c1a2840f0e9a104c0bc818101ca00ec03483ff00b2105c6a88d4f1cb6399c73286a7277a396446490e10496210c8a886ff0e020be417a8e61217e4ac44228e55011204bc20a87c5097610fc2b883c2919301a40118291053a0a5c7cb92b11f091d360bb8069017e00643a644e5a7521b042b084e48e9b029c77144e5a7520d140ca803b0252351c272809503021d340cb8d450942019c0348f6f119235fc12582731f4913969d48d47032a04a403484e5032e3b8c73184a111bd13966a386c1068a065413e8d7f0942240c13c84e49aff039401d80cf019a01a403380651ede3b5477c8f3b034a05e41249123119244ec1c6835b05e60bdc1c58fec9a8f03340118361209935160d280e523711d360ca806900ca3b5471b84a103020d8446f44e5a74601a49b684dd84923cb220bc0bf0032029a1a2c3451145105604481f70dcd0d16031806900ca36641a28dfd09ae37fa1ddc7270e710d16276806300d24ea46fd841500ca36641a28dff0366139426e847909fa230c434841700c601a46fd819500ca366408480671b96351c6a28de1019e01640248697207e211c6ea81fb052203bc3db90c30dd20bd41dd86f2868b13b420a84fd0db2065403180691bc2105429b8db5275237ec07683450d8a184c461867f00d2018c6a38d45032a105c34b874d1092060c404474d832a01240318069275237ec07680651b32069420a8537021246321a2c06300d201946cc81a50212019c6e580cf019a01646bf81cd0e9e1d34864873710ae45b41798ded072e0e2c199834502b236a26bfc0cd00d2018c011817702f24ce26bec181237522c602080df229d21ce33684d0882f1a5c9cd8416882b018c03483ff26864dd46fd419587fe034405f819509661054034806310e637846ef84011bc921ce20a887300d2018c7008df90802382a439c87321d2065620a88731162)) (q (ReplayFast.packedGroup 6 0x2cc65988ca30a4a2cd2598c5210a462cc29efc52516092d8e67e852516c52c669ef8c190a4a2c629efc5210a462c4a9eec4bf27b7015426853d985ba1a3433953d7828a0c8a37bc6f70d314f5616e8354a543185c9508986a0a7414c4c353d18efe4f429e9c67d26e94e8616793a0a7a3196417553cf9c524f362718e30a7970ddc4fb53c5803e441a9dcc3e109e64ee20b5c16b070a144c33486d0a78349142fa53b9a7721a5a9dec817108d4ee6427881b0b514ed62b3867d205942261b19088a6934d2434d53b1838e29ba9d6c6890d994eae36686270be94ea633e8698a74f0b3c17543cd87960f329d2c35724d14e8e3348512a7330b3c9cc539f838e451a9cdc0f7014d4e6610882eaa72f131c0b68512a72b085c936538d8cd63c0a9c3c489089d4e161c1937b8d221b429bac67924854db61e2848f089d27de4fb86d0a6d706dc0dd8350a6d3418c1a681bf02e14d5e35885690c2e4d36829858ca6930b3c9bd4f358d6215a430b8f34a68b13cc34b533b838e2b9a99cc4f11a254cb69118696a64f2b9c27a8abaa62b0d74934530f822e04d2983c6750cee30d2981d20d0abd4b2e36b914c928319d433c8940a24719fc89149cf8fda273a960c61b22654af609482eca24b449434b52398c2e48e295ac6810d314a361c1928ca5671b6451052ad8db61b32946c6910da94a2e34785730bad4a0635a86792595494e24882af24a5499634785d6a4a7098c01984549d0b19f4742893ca49f0c74920c1bd023a05c291fc2110b3948d69bd869ca29f0ddc8a7522f90121eac4249073275a1a622e6c5d90ae61732914c5670c364b6a3e0c5d90f81489e2b4846c8b9b1a2c2e64417882e0e52911c5d51091485e0108224a3ff00940678262a3c30b24145514f8db6453a25ac551096a1a7283ec82520fa43da8eec3e10b5147662b4883ea38f088c2ce51bba0e60bb28dcc1b701b1432e02e90caa367186c35e51ad85460b2a0c2c1c7030946760e3855124ca06128c7c2050556098a8a7c6d30da21a3c730514d8d121b428a4c6b524a544ce881869c9433185430d8a1897ef1ad43588bf6a24713c4921510b838e1c92874c0e523654386074919ca0f3037c8dc471d835a1c72437c0df10dd41b6074933aa0cb03e4040504d87724c9a809c0852629259e30d89669fff017c95a4ff781ca07327f6c47925653fae0d992269f830a6491746f181d21bc2236c61b08d90be624a82f89b03188c6c04faf8086027220ac05f08293e860d7930e9f3b038c8d64f9782064a9a7c8c2a725593e2e02092229f0b187491f4f3b81c64772129c29904a53cce240906490cf11f443348638536218a430c06110c1217e01c885e9d2f081c74b4d9988ea36626c2c2a51b093c6e154903e9e2b0474999493d8c2a24f2789c0f725793c1e07d91d890af017442b485581f6215241cc0dd10713c0e1ab906c9d9f1b6c7674a1f8c42287a6bfc5b51afd376636b8dd89dff1b5c83c4ef9a4ae1142771c5a50dc93b760b48514918305a4289867106a51f5e04380891049118e23186230fae230276cc49d0a913b4e09484d093d3022c4f4901b13f13b4633c86b5107927de335834c927f18943118a1a926f13ec2ad493390961a62493c1dd0ac11f5e30986bf011602243eb85f9127a189c5108190923f07f411e47d78c261ac433c924e8f9f0b7418d446d842e1632231c463123e184c0458085124e126c3128623127224fc1ea89f688c711b423189270a421f5a236c9271266189449c86130116021423687cf103a4904769493388c6249c24e87d79daa24da231ced10c26022c04280891266249c28e87d70fe21f54236864308c6208c76e44639266249c28e86130d6619dc231885a8faf24cc493851d010e022c28784b9125d118e49989270a3a3b6449b8613011602143eb87f308de118c2364edd927240bc310893e9db324cc28d808b1dba1fc476c4edd8c261f5491f89269db3406c4974ed589f6498a231c0870116118c27d8ed509953b467688ed38c4624fa768ced11da60642768ced1103e20cc30986290c8d3b5625b84bf0a1e24ca769ced11042203c76989430d7e184c3128939124e15a42c583d52122247a769c623127e3b44410884b0d3219fc4974ed18c26490431289389d9f0de498b4eb7854a090a759c02f003a089274bc30304813a360fe82409d13186c2c54e85a48a1a5a73fc66f0ba539d632792990d3939be07386e49ccf19c418f4e65a14a01c21f4c3b707d1398624882af0c0a1902372d2290dc9396e0fb93069cb31b643684e558c2a187430d8d0685f3102417c4e4f8d2615cc2e64e4781f60b2a71bc26506a5365601c8d949bef25843234ded809a10ac9814de188524caa6d9c1ef053a08ba6d8c0f1242d36a62bf80349b330ee422b84409b2f16e498f4d9581ba4a3403744dda6d6092c26e4d8981f24cfa6c2c5bb0485360e8ff838a9b03097c1414d7f8cce19b41048d7d854a08fa1ecc7550eb50cfe1ec833f094935460438111035642b26a7c0fb267d351e040807f018a351601083f49457187c2c548c98cfa159c515869889cf0b3c81843d18c3e40b21a2c4b1085d06562d2932c825f1c043aa821e821b4ea4097810d00ca365c20284091da104be086812f09ce101420488c9032a35147694195825e0d1408684e7080a10249d490010d4e) (q (ReplayFast.packedGroup 6 0xd5ca155437838e148c2a54d0d8c2a187468651e181464782093c6690cd6049a614d437185115de2bb8596a9bb1cdc38054db86be07740cf4dbda85e36f2a6cc5212245535e25f84c30f0936f66de8034a9ab06dc3c254d385c21e12a0bc51b282d5346a688c8f0a3a320aa68c51b0a4232026cac6c1033d309e1268d9482cf059c6134fb585460aa43054f9d808a3e727bfc1bf0f0938367068f7f04963ed2a67c109027953361568262a99717c412a43cb879611328c1c31f23060c6aa64c2b1047d057e0af81990372049a95cc4e3257150ee19b8a4aa86b131c2888513089e059c82a4dd382c6144a6dec13102ca50ea4d9cdd31b7a26cc78f5431a86a50c2a63c31f024219caa5dc2df298d374ea5d8dd2a98f0b8401a54c59e96138c75754c39baa138c6c954bf856608fa9a5c05f269552ee12682471b8d52e66f58f95296f092c7b151498cf245226e9cf491366374a08cc119023619ca95dc5d90d16174a778c3371de140763538fc48e3b07dc38e4d41857e348e24d89ce97ab2f541158d409867076c06c80a325f1309e2638512983f175441949cf8c3a4972460c61d24850bbe30e88bc804f0d8412f88c1298215d4311825f0c16183c248844d0796165ca5f859d004e00cca5c903b296a024c21b83610c7618dca5b94bb047a028c1668287056e391c95d80ff04221b140cd819f0dae05340948d03065217a421784ed2986273c177877d0eee1d8c3f5850f0972316c5e2901d1a45273e60f8c27139e30caa61ccfb179e34ac6318d35093a08ac7ae54c18c460d848c454b98c460d84a5f9189297152fe12f94bd86c2501aa5cc6230aea097c307860b092211342ce94b50d2a165c10883cb004e40ec31383612972030c0518287056e4aec72386370bd210bc276869d1092213c3bc87630df252ec16686470c3a0bac5ee8b75203a3072a5dc34d0d9619caa5cc5750c46097c305860f0922024c1b094b78c7603641c294b2a96b188c83054b382c20d42a58c623142d52be262844ea95b12dca4e54ab9986147466c54a98ad225daa53c1690a2d5296572851d159d528e2b485f4a3bb18a48ee450d8a1a2162a50c68b0dba14048474f299e5240a2a4fc4f115a9527609484cca24719d489153618c2e4d82a4dc51d1a01506e358851d28354ff69fe858c9b5315f46d453c3a786163297dd2fb108d48ee278923aa933444425254978f521c2a9e1c81127852236446869c8aaf0a3c2ab53a18d024e82a4ac67725812236815888ca9271f8c4234df78c2e0afc6fb888ca8c7205440687a710660e44a318646a9232ed428e8bc6a91f0c9c837548d901e4a8a415c2cf0d0e20aa409c14d03311f0e3e18812a917127439254898ad217daa43c217290d414e3589052a90f4e9c736888ca6c34d8444654858f5641cc40782eb0cc216328b2d1650c9d51c6a388390a907258432754818d661ac4697547f81f2067aa3ec56d0d0a18a4a3dc22b0b5551e679485f4a8ef47ec1fe49cf893a273a9abc67726ad11a624d8468a77319fc9dc54758bbe3762a39c4a11ce951c637c87a2a47719fc91d546f855e51aaa36c2bf1ce951ae36d86d2a8d304840a354678d1e1b3aa32c10103d2035425854638c4e51861b18efea8bf4a6432750a1a1421ed2286c7eb0a19517635986b119f1516e1b192ca8cbf10f4814865f0bea516631393ac8c9712743255457887a24f2418c81710615156427881b0b55514e31386cca8a30b3c828476b83e21ba43b5911a8b3715cc2cd544f829a4e32a26c6b30d6234a293dc57324f54a7694e8698a8970b3c34082faa77315b431493b8a893043444d54478a36273e88e8527139d11469e58450a88b15b431485f697bf1a0433f8bdea887140c26554418a06134aa1fca6f287b13c4535543b86b6509c1a781bb033150e633a9132a86f148428d8c16a86b13c427a8ab4a86702f406381e925d550c655c84f315a550be17182e500693b662908ed8a85b14848284c3f8d2e1a0433f8c3ea0a319e4828538da71a5072a15c377075d50a6290851b1589509e0cc819d01e607a2a12c6b30d6234daa11c69d109648d432e87aaa843148428d8c4ea83f0b3c340908aa83b1b6c1bb86d0a83721643f59028a8331274290912ea82f149c4e7901aa82b04a48dd50d580ba4352357c5d90d5d504e27684d2a7af12dc33192bc86eb0dd416e93d6a82312dc265540f8ba6173ca06c49307e94af695e84d0a8170b741c1834ea8130944a03c2dd07060d32a02c8090f3e0e52a01c5230a422d3a9e5c491275b1b5c9d6514f86ae453c36d93caa80313c456c51bba376194c32e92e2a7ff40b4424866126f14ff632c9360a7f704a427692230d391d26290851b19f11d1633c87450e9241cc35e93f98cba0bb2936ce6d24d906162918184a33b148c8ce53f78a42146c67a4d03a7ee147428d8d02a7ef34ac2908cfaa7eb0cb41d753f38d2615fc3394b69a7e634ac28f8b68a7e7146c2918b609853306428e8c28a37719d48dd53f19eba092c6f253efa7de328c28e8caaa7df146c2908ca0a7db33f428e8d24a7d7146c5814b359666146c59a52438cea490a9f4c66f06992d962908b64a3774dd43d58659237539c673882f0a7cf0b741bf834ca7cb4f945a8852116d14f9629285231a054f8e27693e11b4d2d8e5b185210a462d2a9f0c129210d) (ReplayFast.packedGroup 6 0x245434b88490f1219a4289814d0586071c43588790a520d946ee487981a2137c33482c30ba6071c43582f30d2a033c066832b10f21e341c5889106ca23fa435c69111150b0e33484df0ba6245433d869710921d0c3c4886b01a20b0a294c8d90f1a25ca161c5d30cf61a5c42987a7072a0afc161852911f50b0e34b88530f4e0e5416182bf07260a4c0da88490ef2043402c80bb0f2e24643c392e3059e0dca48cc059036a1f1437f871f213a02ec82c806700ca018c48c8005000e011c01d93a7218608bc6c84919836a01a4033806500c601cc9c78d8d1b6a36bc17b8109234921ae3ec886a922b137c2e986690d22245434d884910a2214c3c488070f4e24b42938931128a0d9448c878d1196071c2918551093a24924a2c9450f1a246428982d71d45251683f88ca91ff01a40328ec109c63ee22a7c5211011072642987a710a2201c0e4854f01de0e52275c109097a13aa26fc4df114521d624281ef29e5137e06886950d1e1a4419588870cea01a403380651ada3b2c7e88f6109be22ec44585a3274121c621b860883f7181422740d18cf626bc2e988870d1e0d1434b88490f121b6c438866901a207ec288851312f610dc0a68a110da60d8c6ee89831d0a188c4c441fb8cf61a3c348869710a2201c4238781109219d41c6887506c61b2c4d485490a9603b447f81fb0d661fb43c4867b0cce253c4a284b920360b448d8883f086e17cc128861112bd07ee08686b30fc61e043f687890ef219d402c82cf05f60bf44a989e3130612e480d911d0f0e43dc8d884e903f60ef423e8047052e35424a9c22b12a606943f6877900ee1bfc38290bf0ea2072c6d38179223a533a4a9c06900c637fc2d28e1091ff254c4fa82cf11fe0bea4d4c51b0a42270243ac6db0da61a3c43a43458ba613c41a240d18db61a3c1ab837713ee1b4c06880cf24a217fc3204871910e174c4de89ae90d721ac3eb878d10e10d160868345135126f64de84f1114526f633489bd0032008c09a84d093b33aec45149bd8db619ec34b88490f120d7c756881f1d76276428d8ec712e64e341bb89f712f61b4c12885ff0c4e279c81789bc9d8f19ec35a8eeb24853aee29388a89d5b1a3c334878d0a22144c362814d14221b4c1b188911bbb0b4419e4a1181a2033c2fe864091ff08ac47f4a0d85ae0bea504d2fb1b71281e07281cb21da01c24eac405200126be344899b93361a44196499b8d22258c3478a230ba6034405f806900ce01944ea84b1093a3f347ae8ec705ee16947dd86cb1fc125ee066802324a21b141af816e92ab1ad416886f292071de435a82d127ae1bca2e9c5d3120524d627188448ec70b5c1b282fa8ba7266c49a810d135e28245088ddd0ba6176c503861b042e1d8c5068569273a45c440a86810efe255487b8f1712f51d8e4cd86370ec53776347899a94330d6492645d39412284449a899b00d2019c2e993470aca15ec5038a19042e37749e14a09821a26bc49a899b00d2019400c8025073228242ee8a07044a085c7568ff11e7928262b9806900ce4aea4cdc99b1422282408689af126a271c5038567042e11b440a877f21ee25ec78b93a712a9271e27f9474933728243b186270cfa1a6442786f91d76266c15f86470c3a271a75dc76310eb034406794b50c811d8e43a87630d2a3aec504867d0d32213c40d8f530c522834a5a87629ea73b3c9a78a0900ce3e0c2d585e30ada2834310906090e71894439859c9e973c2c12f93e89e17188c92d4ebb821a26bc03380690ba2176c503861b0ec64994767856512aa1a04a7b476380ce01a43b1928b140e174408689af0bba28446ee94f9275e25526eec10d135e0d1606880bf00d2018c27683448ec7266c15f8a090ec64d3c9d68a110cfa1a6442987a70d220e444edc3630da91d8e3b18875a75a28423b1ca09017e033c165806713360afc7a98629141a01a47a580651d5e1d8c26c89da8ec7266c504867d0d32213c37c8763021a26bc05f80cf05960afc43a94fb140e15d43108ddd247e093a6eec10d057e53f4034806500c601641148ddd1f4e375475d8fad084e4e3c3178fa51e163e6c07481a5007e425a6eec10d00c61694323864d1bba18740748fa3076e1ebaa7ec06900ce3edc7d585a51ea153ee34a806900c6161c30d85e328da125421854f993360afc05f80cf0596161c34a806705e653e450694fb269e178c7a854fb80d2019c2bd9264a9f31a0430d856929ef45c449a53af80d2019c0328693275e175c337832306c61a744298ecf0f4e43e44cd53af8c3618dc5068569275e4f0aa7ac5c9297d1d860f787611b653f060d68fc0a8571b6ca1554a38c2e528aa44c6172911249e3708926a4a7181492949878c2e261a6c0c3591b013ebe0708fae9f2f10747cb4f8b81be3e2a7c2c5211f09453636b914ca60f19e498344e78cf2139a97ac6b125e910e60458438a25b0a8489650c380ba430a90fc1a7243d468e14b91a2a70301749c054f38b4a43640ca5219834a533a836c40f007e01c23afc75f0e0a01bc0038230908b41b42049059108a004c0029218a9e30b2416380d8a9df14743d5514d8d121b3415a914ca9db013c03e54eb89f6157aa74c68f0c7e1b3aa2fd45f0d31539e36c855ea9cb485436954e3820243d2a70c6d909fa156a0efc1df29bd19463288698a9bf0df41bd80d8a857))))) (q (q (q (ReplayFast.packedGroup 6 0xb7ca178a6f150a2a64067857d15d90fc626584ed09a22b1c6ed8ae70cee188c57586b10afa2bb41f88131147e1494960457d958e13fc55c84ab07aa126c80e900087e3376c7f0862315d61ac426584ed09a22b1c5738677116a174c57683f1006a04cc4968a3e87e3376c5738aed0d1e188c57584cb158e1afc2be867307e22ae425583d5093617ac80043f18afa376c57384ed0d1e0fc41e78ad3086e19fc34b8849103e528c31386cf0bae3fc6158831104793f8e10b89629fc3376c7e8c61b15cd376e4358dda9f7718dc7674f518a3a12fc56e4ddb958e2ae424d8fbb0c3a376c57694311ce9376e7dd8ac71572126c2558f511f6641bc9d686270c9a20cc3bc89170c4a376c108826504e629bc19394071f7b43dc54c4fbb9f764b9c5554fbb857e295a7dcc6250b313d4652b86251ea2176457685db28621a7442786f915722b1c30e8fad8936193a7a8c2bf20c22aaa798c63727593c9ea4185909ba31a3c31b85ce941b08ac5064dc59e4e37446e24f279e4e092c1248f309e4f3c9c1268f5085a70b4c17641cf8a7e073a7d2c05b01ce0a3c05d4fa38d86066a7cdc1fd24593d4e33f852720e13d0608481a5231921f61dc844326460f6a2b5c4b910f90266070801500121d6c386875501323ebc10f85250c3615ac1e992da9e7b045c08d85129e1b024415794e29c7306040bc8e389dc712147714ee587521cba76dc0dd00e53b2e0d380ed0e413b2615782629d8f1a1411587629d87122c1fd4ec19e723e541238f629d7b1b6ca6f86d09d77156c080855e9d6b46a4756c02100f939de20183b703ee1214a794e739cee38cc0bd8e729d4f06040bf8ee49d4b4bbc06c4d8d807a36323b9c7510ee50c3e121823f061e0822751c0c3095d39be088813c8233046409a4e63840248b271dc11102b538461af819a9bff14142984a07834a281a6ddc2050b7608fa6dac039013136be28281709b3f0a3c16247718ee20b126cec489095d3636126806e9ab3136427b4a3b807201c2515c0c101aa12ba511c2d70679284604480871c7527fe23d84851cc527d60f7823093d703f490149e780a20894312859693c71b742b149d9840a0aac11e49c1923e014406187f6937b03ec88649afa84e06e40cc49a981f207a24d2c48f078a0ff24cdc00f002a426a4c4caa7038e28ea2a4c48708f615220e4c6210391260e243863492f7017402f82fe92e70acc121496392c619549fe4963a7fe1a624b0c6792741257e33685128ff314bc0ad87370ff1254e24d83d50c8a2584515494f88ae19124a2d023099525062258510926319d4496c52522652496a2d83929233142477349158b4a3f4a487c2911cdd241e0db808f0202433247dc1b702dd23de1dc804b0dd922fe02d9140913702440468280912300ec085817901ca21e60ad94dd00e121a674b83fd28ee00cc187824090af120c99845f988ee1364998454b81f2158a275c0910556036226fc47d077a0f921d1c10b0346056a1ccc53d03523fda161c03b230107d61d1839b0d89079e0d991a4839315d4305405980b2228a09bc3790659033e3408d7280b3033c2e9806900ca13ac09b88870cf20b3c02c83990dae376482186d103920b0c0e4839905e604342e9806900ce23ec29f81e709c6226c7a08f7083cf0d8c1cc868700d2019c03280631dae367475a8d5905fa3b6c26d8783268647e441f85dd1d7a168c12589068393033405f937e80b3174c0fa81c900b2174c27581f5026e0bcc034832b09be079a1e0c1291e5501662e984eb03ea072446188870cf204dc033805911ee0ddc1a28f5f05ee3ef20fac4f11185072609b84eb05e601941968ec8826f236427684eb0d0e0bcc4a0888711860b3c09b832b112e174c97181291b72211c3f188490fda1de4033806327ae134425f88a90d66149c80d883f03923f242748de91ec211f42d1921a826f13b44618db91092207c4a084eb0d0e243c2fc805989d604dc09c86db0ba636e44288807108e1f8c3c088490fda1e243bc8887059e21a434380cf00b23aec45486d1283a1acc28d84b920360d8c44893510a92152c41f84e908fa0f04a2591b110f207d40768297008e42b22fcc4bf0db6221c06780230032215c2688891026a0ddc1ab9251294e05a43678613086e17f41a88627117e09442fc490f8db613b446184eb110e0b3c06792cd06c61b4247fc0e700e523de44388c311ee224247dc06900ca3a9c2718f1890f319fc6b944eb8ba613ac293810d110e222c44d88a91e2e2244168887911ee230c6ec94750bba4d6a47bc4f10cfe4f846b948798ba6222c78b889109d6149c454888710f2236608688f690f3230c33f885789da35cc394c12924ad13ae08685d3019a02fc03280630732230c443888b09e219fc6dc89811e2e2124423885103d2225c44887790fc6201c0e48d7321ee50dc2758047025a1c8c39490bf0e0a01c46dd88571b3d21ae31289588a5315ec785434585e60cb2161c4d709aa14f475241e79fc613647e840cf8d12033c1a2899a819f0b0c067839911850346334878c819f0b0c067868913d5033e34482c30d2203443478a230cd20ca44b185d30a4e27fc06780cd00d2019c03285291d863d6417b88ff07161e344d281e71e1914a6033806509c6243c75844df80d201947e784e31d910b0e068889709be174c4ec867b0ba6) (ReplayFast.packedGroup 6 0x5506948953f88ee11d423d8e291c56541671a9505134954f61248e23061a3872a9dc03f1c4d54e60d8951d9c4653e61868e14a423007c3fb51599c2a3c5470b4dbb851a0a3c14882951c3e38746dd8e3481df091c0f7829108ee018407784911c6238ac04591591c3206a429f87c50fb6546423b929f09494566045847700c254648ac87bb21ba42743db822f036606bc1798e152422385a8acd51d1c653fdea8c80611c4203bc126803d00e61bfc8578ff71c3a0a440f7950b045e38d417984911c6238ac95b8f07836606bc7838e149fef546471080ef049a00f403986ff0f6611cc8ac85a12a6a38d42488e311c56022c26f84e31c2a3fdc78a83151c2e38940d694f8aa6b190c7105159a28a38ac2489522847308e4103820503fa0a041ac834d23d208140fe83590512188c10390630502387c11c823b0b4200cc0178067033e05c428295351c5a040c9c38ea51c6238ac246814b1c6a38542f884e322b154d6102802f1c32387c11d833303da11dc07695391c6a0a6ca9a5539840a07f4140823b1b0a38caa9bc39d1c4554d603080892236437c38c81a52a67052c70a553188f638d2a94d529003e54bc03e5529818a54a4a97c4251c6554a601983f4aa070fd4062807c9aa3120c7184037aa4a387414880f900c236247178e27076e388c8b790470102386c01b842b03de091c716847701de17e46a887b50f76385c86f8755213a08bc17982f71c4a540c1cf92731c3d54968bb8e35056616ec11f801f208d45de31395251c2a45dca978e20a2ef389c242951f1b1238bc99887bb213a45dc70d9531054a54a2a98ce1d053e16940f782371c460bdc1d491cd1c4954be07c808108565482a92c0f92a4a54b6716952b88560202a92ce3501f206e4a918e21208e006ca9280d72a53444ca93c3a91c455496031915522ae38744ff8e1eaa47190c71a55218c8638b2a8ec4df1b1238bc26c951caa3f4f34a8ed1f31c2901ee00e807aaa3703a403955198802389aa8bc30d1c454f169e2807caa2b2764a89c3071c4554461dc8e26a6b302249ac550f9c3e49cc70b52878112022c70f8e2b09124a1a868d0d11c655436123824b1c66386c6bc864321a238b2a85c0ef053e092ca84c4091dc5541e0da8e30a147000c00690a2aa0b16e47195151a2a2385286cd2c71c3d3c1e93a8e169d9706840a449ff9c664f841ff8e27084a10ac71489ff0b4a0edc86c8e2701f6022414f805f0b4a218c24283b705e6424c70c8e231e0e389404083ff08560f9c7658e2caa0707c410e911b247b48f46ee45b18b6e16c27fec3610146067a6fad5031ffa37d2a81c401080a381aa7dc6b129f554069d493bd0b5b159c2d654ff81ca072aa3cc35928f153f600f80a7050153ee35986b519253a66a7d8e9908c238b2a7dc46708ae38aaa7cc293117d53d624994f50b9200cc1fe54f7834a136409f537f81124dfa88fc0dd223d538e3ee87c70885531e1798862a94f124c1fe549ba58e4b0c144443f8a4610faa45d0c72702521e00983e4a8f73ce47b182491bd551e683181bf069950de1738672a83708446c0540594ae29340e38a2ca7ff048c0b753fd81fa53b29f4c409080237e29f0c0fb01014f5630c941aa75f1484a4550758d6a1ac44c649ef893a154234dc69b20ea40824e5c4fb09a5270e4f789cb0a36270a4f7c51d0a4227ba9d0c33106394e7e046809122bd4e3e293912e8a1710f430c94790a154dfe14c90c291db188c4764f358cee3cd298ec09301224c729bcc523273d42b63128a1682a3148c35a81c72809053e0a7815121594d6e1b092eaa217148c8854e7f8cd639fa9a7c091011e0e0c9ea534782f60732765c7bd1d954d0e048808f26451db6048808f0ed94c8e1ab8350a2c721848b18fa0a5f70b2c14042e7806600c417352ef8d6218642928808a5c7185ca4352cd85120a2c8ff9156a5770d6413482a706a606fc06c529d8d763f8a59acb350a46147c6554b2d8a42149459651b78aea00c412f82e51e1646dc831849102da11323a4c749293634a2945c091012646da8e3c625238d496e12f83591b020a2407a80a6a49b1ac430a9242a47f0b5409582eca407186c32351af95da1274567502ba0564a8a8d2c4910a21163e9bc86610b1d463630f896283f307bc0fc82ea846707bc124823288771a0421d51818cc20baa8b8c7b30fc9450630d8962a267033c5745103a2ce137a6cec0f71b39433688193a8a13f07742af509784be392a838d09f0b15414e1488230a05f03a4836501d8c2e414a328c6810ca13fde0a5802f04893fc6311857b0c153f86342947a9ea33d8c76682f71f7d376e2b686292539253e0db938c925b18a44a7893c89cf15ec31b860a87e31ac42b484e6819f033c6ed8ae707e22bb436b8a5714de085c362892d15d64e7440a877f15ce295c537821721ee0d6454c492d87e22bb436b80cf0d8a376c5738a5714de085c2bd86370c163bfc128836306862a6416891ae87e329bc6ed8ae71fc20fc44b148b586360c7c0e094c7028920ae1bb83ac8ba719cc2eb82091fe1033e56386bf019e12dc7a884bf14de174c56e86b315a63f846ed8ae70cee15a421e8a210c4e528c410882310562a149c28ed11531174e3118aea8afb189c76743f1842e295a067cddb15ce1a3c45a85d309961344276812907e2007c019857f0ce6)) (q (ReplayFast.packedGroup 6 0x10747138e29007e399418c42079c6601b470e81a101aa0304069829d040e38540de81b91c2e38c470c808701ca0e94710875f20b61d2c389505b80da387402f81a1256e1f147158487090638d4714841d1b670f146cb475f871a47aa1d2c2071c2a06e470c80e51c6238cc0368e1d03420354060824b071e0e94389c1d10a6e14f425984271c5d0e961038e150372386407281bd1c2e021c718806d1c3a0a7402f81a10e961d443e2875f0906168482d8e28840f01b470e82f7053a068406a80c101a636cc103813f1c3203949028e3123de388426b84e31c46386c1d28e2f1c5209dc20d87129b6701b470e82f7053a068406987330f3242746d9824b1c4247aca1dc38d06e136ce0368e1d05ee06849c88db32132039c99ece1b1c3e4c6e1328e20a14b429403b51c980da387402f81a12176021c70b81bd037e4722908c20b04c547268a88e24a37b0bdc71250bd84c6115419991c8a0b711fc4d28e2a9dcb03ac073871b9c3200dc6bc42f5834207040df8e15250a0bd47184207837206dc10345f9838206fc103d57d1c2901b603680d32a4a388a036c06d1c2a1c6c71a85f91af23b9485e82068bf317e47194869aa2638922fcc86905e61c6c71a8e150182034c8de8e2920b6168411f801f006617e403e51bd81a654a4896c5bf047d3b9670a806d0342034c6bc820701ca46f47179211027e4164382807700de102c01e8e331c524c6c70d471bab2e030400f87f70e3638548de95931c5d1c6e0fe8205018238647118ee50501081e70c81bb1c4a38c40db8e1701a6081c11e959705e638d4858848705421ccc38d879901ce44b2103ce19037638940db8e1700da081c102943b1c3d46f66bc806d01ca4cf471a959703fa386c01e806f0dfe1c1c85f87752a2a46f47125515834206fcab9928502794cf66bc958b267a00f4ac18e1aa67b01b485e80e503424cf4037800b25894cf602d806d0342039485e913b2176385c15081bf1c49484671784d71c6135166a2807c90d30304069933c80db0304069806d267a5474908886900d94846069823d003e03043fb806c90d321a42d08e330b7616fc71a8e2920b7030471382f3006e3864a968485076e03b4200958707ce38943dc81bf20b24a140f38e3090d303040699211047d17e601b8e19085a55342158e2f1c4e38a471694f720b617e2036c1a101a635e403692bf258e090c70d95911c3e0bcc126953d1c6a022414d8e211c2a388ca8a830723d621a47168e192aba03a40db9285218501b67198d790b4216ec2df8e351c5212140368e1503723864072957e80db38cc2dd8e350b7e38a42428d792b3201b471855999af20304069823d03fa386c1268e21059654566bc8e23049a38841d4839d10d23862036ce2909c638d42d081a105e604fc39a87bd07d60fb4036800f0026430c150829b2a2a3892acbc0d32b2b555411f43e987d2389aac9cd79034207f470d803d2b22564c71281bb038206fc70c8e15250a38c407284d700de429409e55939af207f4ac882051c3e081c1b195931c3206dc70b943b86aa50eaac9cd7903fa564470d803d01ca01bc3838775237b45f48de55919c3609348dece33237a3882299c4d50a66215aac7c3f52b1b0f1c2685525861a5492ac5c48508f612047148e2d1c56560620d904ea25b44b471043eb89c60faa7e0cfc11c3d44fe213913ea17b0bcc4ec8e1f05360224069823d03fa386c00f824301821fdc6bc90bd1c6612142df8e2890d338cc6bc80e501a621a417982430b4216fc2dd95811c5121a67198d7901ca389406a95831c3609347108e23237a38d4ac38e290b7e21a28dec0d50182034c2dd82cb0c824b1c1ae91bcab0f06841508485279a561aac4c0872185561e9c090cb011256160078e1f07da168496355839c6635e407280d326364afc71485a10b76560671a84852aff486c713557da162385a6c6cd8d1c3555ee4ec80891c3d1c6e08880870342034c38d557985e608f2abbd3cd1c2955d63fb8d78aae7555401994a7279d556614d8e35051e3884aaa9558aae307040a55515aa2a387aab7c2930542388471a8103091a4552ab6c9d91c3d549611e802f028d547e15292c3048654f470d549b81fe1da28bbc4750772110a8b7c00b027500de71995711c5245dc71a80372ad936161ae85bb1b0a526c84286250bc500de6c48e2f1aa2389ca928e1d22ee38d46dd951f266200dc3dd8e15213a424c179916f2ade386aab8c42520c955be0f7822f048e55b67118f1b1c4155a62d095691c5a0aac70f805d01ae030caa190dd1c6616fc71483eb2ad70ffc2575569854a38841599522802306c402e82f702821edc87590ef002208da0a0c00b001a0502985c2370e624c2a4fac24913e9559e1c787c50e961c7c3cc82f3061a0dbc8c58e150666385c86194ff020e5512ab2c1a5034e558e70a9561862a3892aafc31524e955660818e2d2aba03ec6bc81031c5a03fc70c95591c3a030cab08e292abe08faab0c0ff1c3203ec6bc81031c5a036c9e68844aabf00cc06283fcaabb11d423b955b9c562694714555981120a5c124953f2179555e2719532a03f544c80f95558b7638caaa9ce2d2aa31074719554f8bda098aaa6c4250b7e49dc1fb554b80c603ec06c554984ca387aaa3c3332a8b05dc0b7554381120a643db515b85220a5c710915b1c3d) (q (ReplayFast.packedGroup 6 0x385449a8e288163387414f8e35092238ac2498e29077a38c4011915b1c5a0a5c70f82911c420a7471280b9016a02cc058828d020e00bc31c826304ca0ccc1a48e1b1c2e07bc2848fa10e721cfc37487ff007a14c46bc853f0bf1456e14f8e35002212348ad46038d96180c3395525836a3b2c1848e24a2b306cc0d79158a393016c23c871b2391547e0a28e14a9c711ec24a8e2b1d3245bc2f883b929c54a7e01983fd134a529c1fc84731c5638d4718951f1c3a081470f85f11c6610842128e2f1af2389c94f853b0772538c86b551f9c6211cc71983ff084210947178d791c4e4a7c29d83b9007e435c87087dd04921f1c70d844303fe17c470f5515883a46a2a82c5e31c654c2e14f84e30b4a4c2aa7ac47b090a12047168e291c56024c42647958552260416543719c32069417980db017a3884159801100d6041471183071c4a55bc1c783711c661e542dd87031b1b4afc6c654cb83621c0c02e871b2a86387c37f800b0f8a0a7470e9555258d43660d8805d0e36531c37f87030f6642fc09d800b00264cfc71a94f51c5211dc42095430b424362a63c71b1f814e060d8805d0e36000c0048005007a04ec70d873521924b0c3de85a1108238a42e48e35267f11ec15087b6a663017c70f80890dfe1f14902d5071c4947360088144882b1bfc3d9870107fe47e420e8e251c52389c14e83b704ca387c0fb8415020e47341548e35090a16941f351cd84ca387c8fc8e250e0a1d4437f8767002247ac81f838d1c32446c12981a70666385caa281ca91ff092c47f442d8a7e06a471484771c6610b42998e2ea36b1ef471391b51c5211dc99884d51c6146d63219504a32b16e44d2516f8e3612547158e9908ea12928b6c49300220aa4aa5801b10aa38ca88bc42b0206020287ac2a921e9429612390d11c3539de1db8485080616841f387bd0e1200fc7328e191cee3874375950d1c4139de01f83b7090a100c2d083e70f7a1c2473b8e2101ce01c273bc403007e399488b8e189ccb039403846eb806e35e408180111c3a1bac1248e231c360ea4139c27704e64652375ce1d1c4640fc1518e1f1cee389a1f5c3eb036a06a47128e192a6e47321f5c4090e361214030829b011202ec3e2872120b21bfc3de8e6507d6169470e92c31d6e386c179803d00e6547c70a84e3290e079a1f5c0890536121473280610e361c7c84e87210f7a102400886eb07d63854a8f8e1d298e0522732c0610e361c843de84090022168437583eb1c2a05140a482e1024254f493d8eb31c3536ce2f886349a8b387c0f688658536532a17ac29d00ca38540d882f726aa0e341b887950f2e43248b780ba845b4b1c70e4207a7020f920d0c0fd010100460d08d7900220ffc17a8e2901aa03046a241a18022081c716840f1c4d00461038e2d2a7e0042036c423209d00461038e2d034236cc70c80111c4a07040df8e15250a38c429f806d1c5e135c3f4813c80db39944324011840e38b438d822d1cca35e40088db31c3201b470e805f03420a7405d87511c6214fc0e880c101a60e341c782cb1c4100461038e2d0e360bd4714806d1c3a03540458087016238ac70b83c5037a06fc70a8e251c62004426b83f5084638ba732c2071c5a1c6c0368e1d214a021c001800b1c2e06f40df8e151c4a39948b650a59c6636cc70c82071c5a1c6c17a8e2900da38748528e350b72389c90282971c3e3984718906d1d3214fc8da52059c4e081c716871b00da387402f81a123931edc381906ca14b081c716871b00da387402f81a1053e416e3db87031f8341b47134db3840e38b438d806d1c3a06840dc81b70376416c70a471b81d203b438d45f9806e3862116c5a105ea38a41168d792a5e0bd471480d507f508b66d9806d1c3a0a7411682291c4a42942fc4db39c4e081c716806d1c3a017c0d0803f20da472437f822b217e1f14043800b1c2e04ec0de8e14874b108471942f5840e38b40368e1d00be068423b82f51c2a07040de81b91c4a385c7188e19053a021c29f80ed0f6e02ec3e290dd0f2e1f6c1d28d79081212949028e351b661684713803f1d3222fc730822b1f8148161038e2d074a35e4204806d1c3a017c17a8e15037238640768477037a385c04381a10382389414e87b70e0643742d291bd80e200241f34db387ce0edc71343a59b660e927f6c401237d36ce1038e2d08ee0bd470a81bd1c2e021c0d0806d1c3a017c0dc8e1901da0704712829d01761fec7188db31c5e13547f642f5a79a0bd282dce251c2e4a1414e82f72b1121964328d789b6710b4719440787fe020217ac2071c5a101c70c847701da21146bc82f51c5e2196060933f1c65101e1038e2d08ee01b470e8037036e06ec6bc8e171c62389407484e310c90bd61038e2d08ee01b470e84d905ea386401b81b7037635e470b8e2501d2219217ac4d9040e38b4203854705ea1fa639a87e909ed081e1038e3285eb01b470e94f705ea46f23afc4831b6638a2103c2071af210ac1d2c0c10101081e0368e1d00be068471982071c4a06ec0e081bf1c32385470b92851c62039404383a50ebe38a46d98e2323f238847138291049600fc85d4db3890e11fc71a8db31c551d7e1038e25037e385c04381bb1c32039471881c11c2a4a140368e1d0342120c271831926964ae482c8e21052e1c1470f91310e27099470d43a587fe) (ReplayFast.packedGroup 6 0x56e08e8e170346168c2228e2b061238d40ad80290046004400a80d901b60d0c70e805f010e02c40838031005e02ec38f90b50ffa4d6431a8e1f0bda42f22d1c1ad1c52111419cce2b0b4226920d6c3091c6a056c01480230022005406c80db035a38941a18e1d023a385c05885a5090a0ce2222c3091c6a056c01480230022005406c80db035a38941a18e1d023a385c0588481088a38a42d283398b4638640d183388b47036c01b92912a323b8c6bc4445802a048408f803107fa1a3c33985b31c650ce604390c505e645d2184c15b0052008c008801501b2036c0d68e250686387402f811d1c2e021c090811f0162041c018802f0d9619cc71881af061238ac23f850901761c8485a87cd1f420ccc19c82631c3e4d642d08640867317b42bd931e82b700a40118015035a38941a18e1d023a385c0438121023e02c40188e3302b638a482b841d084a389c7168d79049638847c88e1903464724718415b8052008c008801501b2036c0d68e250686387402f811d1c2e021c05881070062056c71a85a52a1a1214710954b1f22040c6bc8e191c5a068c71180bb0e3e1bc48ea90b50ffa38ac199815d0a0a18d42f6845482b7005471981ad1c4a056c70f811f024216c4301864082b700c408e811f024200540148023002203641a18e1d1c6616c44ed80db035a389402f8e17010e02c408386cb0ce638c40d780bb0e4242d43fd87cd02b638ac184c60111bd056e0d78d491a960ef42848fa1088a11040ad83390be617bc29291690a6900560d68e250686387402f811d1c2e021c08f80b1020e00740148d491a9603142398309002a387c2e8871d1c5220a471a9187092238b47188e2b035e1424a8c83bd01761edc39090b521ba1f347d0815b0e72137c22284410672168c2d3915c905354347108e2320c6475238ec3431c3a0c2400a8e1f08e6017c08e8e17010e02c424784931c6238ac71a81af0a121c843e695111e6517461a18e1d0612005470f811d1c2e04842e88e29091e124c71885191c5638d40d785090be21c745e645d1905238b41a18e1d0612005470f81f708e6017c08e8e17010e02c40838d491a96174471a84911c6238ac0d785092a320ef405d87b70e42426c85a90dd0f9a168c2d38fa102b6137c22284410672457626d85ef22b91746239811d1c2e02c42e850e5835e38c2414c309002a387c23980c5035a38941a18e1d023a385c05880290916461c7148e350ba338c42d281af26b10c260d68e250686387408e812100221c6c3e58e2d1c6a122c2448e290a320c242e88d7901ce03947108e1907421bae87286eb1c5d174670b871b1c5a12247158e310a12122c71a80371c3203ac7108829222e1742414ce1d0e3638b42458e290b4a2f2a184d50d1c4207168fc8e22802b06b471280151c460c24765401588e603140d68e250686387402f811d1c2e021c058801d01761c7c3db8721216a427486e87cd038a38d4414848f091238a471685a50e7200540ca950d1c4254dc165473988e603141f388410e7120a608e8e17010e02c423983431c3a017c05d90b5020e00bc715871d04c60ccc7d08e308e7335e41ff807c8e3b38ac23980870162017c39087cd0bda1c742848e308e3b11cca888444838b11cc083802f092612447148e311c5614247d083bd0e7106b61a18e1d00be047470b8087023e02c4083802f06c606b40e287cb105242d438e8473092612443908e291c6238ac3e685091f420ef419b94dd08891c760e28121023e1cfc38e486983ee094a38ec1c50f96047470b8087016206b41a18e1d00be00c408f812113b61c843e68829216a0d8c083802f1c621c7471585091f420cdc70f88690bda4c7e22283bd13051c7670b88df00be17b4302871d1c3d276e71884831307529c71448298062047c09081c5023a385c0d6808701620d0c70e805f0f9602ec7188479090638a42e09553263d1f2e01180290022036c38d80d9091a38b20e2c11d1c2e06b41b183431c3a047c0588107004600a401780111c6a276c06d871b01b238b424584891c5238c471585a50a12071441487cb1306219ca6ec5ed10d2387a0e2c71b1c5a38c42448e2b0a1202b485a87fb02b614c40bb8537038a417470c49db9c6a276c08e8e17010e02c40d683431c3a017c89887210f9a1c7c3fe909d006238c4a6e85a51c5238cc4d295151c5638b42848d991c4d53761b183431c3a047c08e80b1005e00444c185ed10d2387c8ef8e5aa2b74c6c70d5131890a1204aad49db8d1e276a49ac03108e6113a434d33504c50d0ea8b83428b9717142e586728e731114199954e8bf300440a44343805e08f2058c0b1051a00bc11e80b1068638d41508868868702c4146802f2b2902c6055828d020e00c400e80230052004470e829f053a0a4414b8e351c4a388470f80b12a9635e42fc8333285e0d241a18e170e7238dc70d86411c621cfc26384551c5644c4a6e8fa08e7f16c471947399c62387414b8e1f053e38d43028e2b0bda0a7471285f90692385c19982911c420044014828d0162552c6bc80231f22386405c8107006214247d087390e7e1c0c3e6844500120ef4714940d07fe39922fcce1d052238840088029051a02c4aa58d79053a38940118f911c3203648ad8e2d052e387c14f8e35017202ac018802f04c60b241c582e10c0618dc7188121294e)))) (q (q (ReplayFast.packedGroup 6 0x3b942d187210f7a049c248848d1c5638c471681ad877a138ca8c83e4824f388477280151c2a06ac058808700ba168c39087ff0e32437c0938e1d066e388c17b8e2505e606b471883431c3e049c70e81f700fa38a400a8e1509c6065471a81ab016200c400886c90a6a14142848e2b08aa17b42fe825706660e2c1cb86c4868701f471480151c2a065471a8e211c62138c77281ab0162021c02e85a30e421ffc01885350a0a1424715860508a90cde03e8e291aa238847728354835b3b940ca8e35024e387400a8e15035601f471481070062035c15a82af1c4a387c17b8337035a0d540ae847d0a0a38ac31d8454832b049c70e80151c2a06ac043807d1c5202c42d28485032a16d47108ee506860fcc6bc82f7074a38922dac19500fa38a40938e1d002a385415182a71c3e38940fb82f7261638c20cac07d1c52049c70e85a5002a38540838023005200442da819501b61c6c772830901b238b471082f7091238947118e311c560e748d09162832b01f47148485024e387400a8e150356021c02e80b10e3e42742e88e212a1a0d0c0ca8d79000e42ea2e8c0151c2a049c70e83f31c460bdc712807d1c5212140d580b1010e017439087bd0e3e1ff438c87370b6a1694083803100220e741c583330c6a05742f685051c8e35e416591eb018a38b422a91451c5516d603e8e29090a049c70e85a5002a38540d580870162041c17990c3061301f471480151c2a041c01180290022036c38d80d91c5a12247188feb1c55049e017812706123b946be8e208613049c2d1802f06120d522d1c07d1aa238a2093c02f024e0ac411ad5130479049e00a814d024e00bc71982350e363b947168e21220e0a9488b91eb05c20c746bc83a901ca386211ac5a11c4a38cc2dd8e350b6a08d41f9c07d1c5212141aac07d1c52005470a80870356041c05893cd21d508d603e8e291c6a121400a8e150356021c02e80b1020e00c401782f3088a3884772823d13b21c6438f80d71c3e1cdc3fe833702ba141494b84551b6638aa119c48b1c5901f600a8e1500fa02de0d98e3080fb005470a807d06aa387471182f71c4a08d46bc8233016e168417980b100620074011802900220e941f98e21073a0e2c347942f0b4609247198e1b0b6619cc09283591c6d168e01480151c2a01f417b8e25016202dc2d08233046a35e41d282f30022388c1f98e21073a2134716871b26b2387c9398e17010e426c0f7871287e708d46bc8233016e168405880311dca092c1f9849307ea0ffc851871687e738cc71a80310c86545471643a5854e0ab47108e1f1dca092c9ac4355816e16fc7194235aa5e00c400e9502846708cca9f8e2c846700c423985d0816f00c41fe80151c2a02c40838473091e122c7188e2b1c5a06cc045871b218e122c716871b002a385402e84731c6206cc058848f1c56022c3e286ff0062135c1fc8e2f084602b6713906d1af101f600a8e150162041c01880ad08e6123c2458e311c5638b40d9808b0e3643ac26b8e2f00fa0e941fc407d815a38c400a8e1508e606cc2458e2d0e3602c42478e2b0116017438f909d018a00742d083f300fa35e471985bf1c3a396c11a82331c3e092c8ad40ad80620fd405b90590e0a1bac6bc80ad1c3a0d5471095511c5a3b947e04355805e00441aa82a50b4502b63758d79016e41643828733213a0ffc05885ef0bf2388405683548dd702dc39a87e107fe00dc20f84231c3238b47138e2f0a8e45bc8da8e2106aa45b4a9845f99c6610747e08e2c8b4f169c03945ef849623fc2d3c007045d02de00a8e150b4e02dc0d58e1702460494aa983551c4200c41fe85c12a45169e00a8e15020e04ea1aac0151c2a017405880310b4e0a9415382a31c3a389470f81b101120d543db871b1c5a1746aa883f48b931cc472d45a7802a385405881070062008c014801101b2552c06d80ff1af238640d2813b2186416404380030e0a385c0388123024a0ffc82b8e328b4753d471a85c9047d1116152802f2af10d56877919f1cb50c261798240835b1cf43b78868802b00c41848e3506aa260c00a83091c6a0acc70e81ad055e387c00e80c305523884222909905e617e2222c24b2ae906b600a83091c6a0acc70e805f023a385c15a8e25055e387c19b81f70552388477281ad01ae021c058810700621d6c87790df0e6e1edc12b815d08fa17b42224355861238d4090811f0e7d0c260d68015023a385c0438121023e02c41848e2105460a9470f8e1d0b460d544ff8d791c4638cc2d385bd1c51169e70e805f0022121438c871b01ca38b470c83a90dd50d5600a83091c420a9470e811d1c2e0a9c71282a31c3e0cdc08f83550b4e38a42d28a9c8b4f005406b803107f9168e08e8e17002a0c2471082a71c4a0a8c70f8337054a38740fb81ad01ae02c4083803121be1cdc12b815d0bda17c4222c50508aa38aa184c3091c3a388c18685f88613543418443439dca16944218e1b0c864344716430980620c2423d84851c5a38a4a8a8e3286133b9400e83091af2190c71990451c590c260d6811d1c2e021c058801501ae00c400883091c5216948ef90c486130ff41fa85a107fe1c5a0d6c11d02b7439470b40158052008c008801501b2056c70c9291061238d4a4d953482b706b471484451c560c2471a83430062056c23d9131126a38b42bd95151ba1) (ReplayFast.packedGroup 6 0xd7414486250bca54142139084846716849638e1f0022115471a82a51a0a08cc71480371af20fac71844558f2a3ada222ce2309c653e4aab4233854a0c24119442d841208fa20ad51d2aad0fce1d08e18806f00dc719436f86de05ba01bc3f31c6a00dc71484251b2e008403f43718b764b1a01bc1e71c2a4f3401b8e1903ce38541aa8e2d0e360dc47108dbb08ee069420a9519291510561b88e211b76079c70a83551c5a11dc01b8e19034a1c6c0079519040d0fce1b88e2106aa54821f4c4250b7e49dc1fd4371a7c2389c1aa8e2d006e3864212842d1c610d5621581a0866b05bc70b420588ee10048cb40ef9c5238741028e1b01de548a102c29100c21c6c23980c5002a00443218e35092238ac718808b077a54648ac871f0f8a1edc84e86ff21ba38cc1f2955709aa0bcc71785a7240e35e2077c2b701ae00440778ff71af107b671a84911c5638c4a8c83bd011607b4030871b08e600540088d491a96089c0fe82051c36387c14783550e3e1edc2ab876f21ba49e41f283e70be6555c27084db09c6199470a83352ac10d567838317836606d4ab143099c664a7c896407d9c460c5c71082a505320224ab280e505e6004418683091c2a38b403e90cb26fe4a14047884d279d01f608182a5002211cca7a915500fa38d218bc2990112559407282f300b600447118e332ace0c5ca9d835500e10c5e1c786ff062e1e4c1b7c33306dd0d561ff875f1c610c5e00a80110dfe1c143c98751231653fcaa28e16861f388c184c2f3061a0c1c70a90d91c49095e70a81b122a1049e2428e2f052a3b9420581271c3e022412b8e1d2a1a3b8a12bce2f081642dc7468e25061a385426c81b12915049e14a8ee5024e4b1ca868e1c845b15d42ce41419c3e069caa1412788163b8c116410d824e03f46bc82571c4238cc711810d0612387412582911dca0c3c2d085b91c52050437284051c4d05060a08e30861f049c07e8d7904ae38847198e23021a0c2470e824b1c320c3c86d8e2f149e10747148e271c6205040d4853d0a650c3e1ff830f0bd21a9c7174309818616ec121830d06e23852093c48d1c66004418482571c420a4471983171c46043470c8ee5002a00441aa8e2f084e1a9c2f485a10b7238c471481410352049c1d2c4e32a3d0d567198e2304ae388418b952b1af20a4402f810d1c323b942468011061e01dc38387751c4e00fc1aa917d1c4a220406c83a5011e068c70b43a5891a004406c928700fa42ea1aac2b522fa389218bc48d0022050c70e824b214a35e2086c48d002200dc0808d79021a092c184ce1d02870acc2dd8d04821b0cdc71781011dca123408683171c3e1bfc3b381431c3a0acc18443378202123489f4317806e35e403b830f8822389a0a1c015002242bc3ac90990b420bcc0a18e1505ee389415a839f0c8217b48d1410d806e35e4080848d002202441578f0d0ed201a40868e151c520c5c71784d900ee459c1874317884e3a3a187c4df1c5639842d083e88613004403385bb09d64afc3208e1f1c3617b493c42579c6612340818257095e16ec70e91171af216841ff8e27007e388c78d91f91c3238940728e65053a1bfc20a90af13ea386a12bc2a9242a52d48f5424585e60c548f5943b1c4908d6a938e1883cf00548e641ad854a08d20cac1a9256d05062418e29083a1d7a058c10321e901f600a802b003600b40498e2b1c6611f471485b9083a4c8200ac07d1c523544718802f028238740ca82b12af20052014c6db144100560a08e1d032a0ac400a8e15036601f471484e30052385c09281230162041c01781e70e6a1ef40d690eb0112022c0078e1f1c560fb41a485a1231e091430383170ce506b60178256832b050470e802f1c4a06540d68ee51c420a9412bc3090b4208fa0d6ce25035a01f47148107002a38540ca81e70e6a1ef486481411c3a06cc27180291c2e048c02e80b1005e43acaa1800f1c3e0fb415585a1048a1a4418e41ad80fa38a408380151c2a06540f387350f7a43240a08e1d0366138c02e80b1035a43acaa19584835b00a470b81251dca3884152830f0b420c220cac1411c3a11147108ee505e6005470a81b300fa38a4271802f048255a411e4141802a38540a082f7066e38920a0c2571c4201f471481951c6a16940d680151c2a06cc27180b1020e0c240a090ea866f095c710819505e6388c1ce93ad065d06b603e8e29002a385408382a3054e387c71282f70b92079a0cac2571c420aa40ca80291c2e00c401780890116387c0d68e2a832b095c71082a90f96065212bc0151c2a06cc03e8e2909c602c40838ee504ae35e401b8e1906aa38d4863802f0112022c70f8e2b066e0e5e3028ec886ab3b9400a8e15036601f471484e301620d0e2d2950d024d0cde0148e1700fa38a400a8e15020e0ccc1a48e2505ee079c8bc836e84af3b9400a8e15036601f471484e30052385c0588031005e092c09385a51c6a0654044808b1c3e38ac15781ad89221814131816d08a9065600a8e15016206cc03e8e2909c6041c8634127a46e266c1f64029824e065471a80151c2a021c03e8e290162008c014801105521f2c0d680d9020638b423b92b91c6106b60ca8e35002a38540d5808700fa38a402e80b108e6124424687211c5638c471687bd0359049e0ca8e35002a38540d5808700fa38a402e80b11c42)) (q (ReplayFast.packedGroup 6 0xa3477280371af238cc20e8e291c4e121401f9507117d050e044805b007a09340f880730dfe1c1c3b3877524f2446c16283670c561f1203ece3300fa4584714407d828604fc155812f056e01f4746828080fb00dc6bc8e27080a00fc0a1813f056638d424282ab1c3e02241588e25051a04bc03e8e1902ae093470d8e23024e1a9c2aa850282af3b9401b8d792a7222fa0a1c13f056638d41558e1f01120ac4712828d025e389c1db85a1090a3b9401b8d7900b600540088e27080a0f9c86e81450f6e06c470a413f80ce004409f8e2d219e38ac0ab81431c51055e09f8e2d00ce004424580d9005a38cc2df841d23e9050e718813f1c5a04bc00a8011021a38d40a18295077a11f40458ee5006e35e402d801500221edc86e815710c210541f64157852a3b9401b8d7900b648cc37f85a11b19050e18b81b32a6504fe719812f027e05062dd9522827f050c714812f056e0044a9a823f03da3412097ce211c6604fc0a08e2d025e387415281438b7e0c22097c1411c5a388409f80690022055c097847b08ea38d471582a901260362097c1c502ae050c70f8297011200dc6bc8e23028238b438d8e21027e01a4097805b00221edc8778e5b05e608cc71a82a90e5e0364416839d268508ce710812f0286387c14b81411c5a1c6c01b8d7900b6071404487b721de396c1798157027e01a400a8011046638ac04980d9054e0c5471242339c4204bc0a18e1f052e0504716871b006e35e402d81c501121c843cd8db2838b388c71091c32409055e0a18e1f03ee0a5c01b8d791c460504716871b1c4204fc02d8473091e124c7188e2b1c6a055ca9281b31c29055e044871f0ede21920a1c0371af2050c124915a82870504716871b1c4204fc034812f0022388c0a19157263611cc24784931c3638c47158e3503de022c997829f213a071484d41439c460504716871b1c4204fc034812f1c6600dc6bc805b0022387c04482970eb243bc84e815702860364239871f1c620716a9293091c29050e70f80931212050c71541579c3e022438d80371af2016c15482a71c6a3894902933e828716cc2dc86111c6a17c448641419c4238cc7cb813f825e38a409f8143021a38d40a084af1c4e0edc01b8d791c4e00fc1ff848507ce1ef4384823482830eac71480371af2389c2028e290286389c1db810d1c6a121409780371af2016c1f3815721ba071411982cb1c4a386415180e5028108ce0a180371af2004412482731c35055e24294f310ea07dcaa48e1a828704fc714812f002238b411c8e2b0286387c048915722aa387417a80651c2a00dc6bc81570de20a741224157834a06c411941439c5204bc01b8d791c5a08e471591450f7642741d281431c3a0a5c72d82530de20bcc7658e1482870e941288e29025e00dc6bc8e2d047238ac8a287b50f8e04fc719801100ce35fc1528ea5028645543088e4b1c6a023c14d85f110ce385c378815713190e9611c8e2b1c5238b41d283aba21a38721d2c12f006e35e48a287b521be07dc39788651c6908e67148e2d08ee00dc6bc871b027e016c00a80110126455470e823905ea387c165872f054e38d471292052a8643bc431833585e60c5617b953285eb00449aa9156847304fc008809322aa387471484770e3604bc01b8d7900b608e471a82a901b200940328e1504a6387c302826306ee0bd4712425388ee00dc6bc871b00b6388c1ce8e25240a0bdcaa190ef1cb508e623b80371af2102438d812f00b60a7c11c82491c36388c1d4839d1c3238940d382651c3e4cc4aa190dd23790916a9b8e24847300dc6bc871b2a1104fe714813f08e6035c01b8d7900b6005400882450d860b2c13582771c3e386c04481f104923874711903f073a38640cf8e2501ca069c03e82990e3e3adc883876f0472094c19a424581ae0c5209fc12f1c5200dc6bc813f1c5a0eac39784911c5645143de8709074a00f470d827704890eae71480371af204fc71680d71c6a38c41f58e1f04d60c5616582458756388a09fc12f08e6035c71980371af204342448e351c6238aca9d91eb027e38741228e1b04ca387c2f8882e848b4cbc1ec83ee827f0ef41f983ed0f6a1ee486f90590f2e0c541798317048a04fc70a4315a20e27646a24245862e091418a82a11c490fce00a801108890fbe1de932f03de21d43ad821f07fe437c2c385eb10ca4c541358e1e874b1024a8d423387e63892097c2331c3a38cc097872f1c6a169471483a51f2e38b21d2c12f235a38cc097872f1c6a08cc70e85a51c5216841d292611c5600dc6bc8e1f1c4e17c424a8481007e103c74c887d0b0e17921d2c3ff04663874719812f0e5e38d414f841d084238b471383a5002201a48ab8e1f1c5e16844d28e2d0022538c29b854703d238621d2c48f1c6238ac04583ee846b399411a412f846638742d082c707ee38b426d812f1c520e9470f8089052e38c41f7ce27006e35e48ac91c8874b01a401b8015002209948ab805707de4a7c82a412f89b608cc70e82c707ee1684718812f08aa5412097ce2d08ee0ffc38d80371af200540088587025e386c1328e271c3e0edc04495371c4a3ffc86e83a507c9136e2d08e330bd21156a9b92ca825f09240f7803d025e546a1fbc5a11c6600440868e350b4a38a4245884d083a00b41fb42338b4238cc15292c3258e3adc1198e2d23d6) (q (ReplayFast.packedGroup 6 0x9c9b443398c464c5219ac11702e10c6e029939a862f045c0db8170862b014c053430f842e39c2184c49b22c90bde028807e85eb188c12f835905110abe24e8644855719e481c42a39f063d0c1248e1284e70ddc96542678d320afc88c42578cb640b2129c2510675091615f874c84730d840cc42358c363f8a119d4710c8d08c61ac834c845f19fc56841f58cfe19f468841ed8062008409a41e78c3a186c67a41c585ba534a0d6c6690ce20c720add4bf0c15050e1f085ae82831b841af8a0a827f37d42078dfc827715ec2ba85e0825f3c5418e41278c2a5112086c6290c8903be312859c817304a46b940b7893611aa057c2bf277d02b6088912880fb188c12f860e806f19bc333831a802b11e40da87c480230ad4955400d86be0ec2005c04f23d9001e07691e6800b002c179800d1c3a079c70a800500fa001c41b8e1b2ab255b2003c037000e0014008807c801700dc003800500fa002c008ce21020a0a54086400b801a387400281e71c2a01f40568e250016387caac8e1b03fa06b2005c0ad1c4a002c0f38e15006e35e4003807d01b600540088e17227600f438940ad80fa040c716800d1c3a002c0f38e15006e35e400280b9016a036c15093811c6a01bc37f94cb271100467fe92b0801b388c0f38e15006e35e4003807d01b6003470d803d000a0a7471282911c420e7414b8e1f00160054133832705e644ec70b819f2561003600282911c420a5caa4400b800a00dc6bc800b1c3a0a4414b82492679002e00280b900fa02f401b8d790022002c71282932ade3884716830f0285002e00280b90015001e002807d01fe38841498e25051e387c14a8e350522407c70e400580fa0014aa08005006e001c03e8105001a38ac6a8813e801b11fc7184007800a3544714807d018a030c008810329ea38b471a84751c560f148d38e32800b00340038e1d000a002ea8981e71c2a01f406d80c3006e35e412190951c3609347108e33020603fc2df8e2d1c3238a4abb8844800b02dc00680071c3a002c0f38e1500fa036c01b8d7900b642ec002803d2186386c17981408017079c70a807d01b6030c01b8d79002a00440448087015e000c0058e1f1c2e01bc1a492b10dfe463c85f862302763ff40fa91aa800f02b403e80db01de3884093838d0ee202b403e80db006e35e403780b70006001a093c0ad001a049c05b800781de388405681e71c2a01f406d80c5006e35e402d87c50f6e42ec9a586ff21de001c03b823107fe0f842d083fb1c51049e0f38e1500fa036c01b8d790112021c0578e1f1c2e0f7c85340ef815a00340f38e1500fa036c01b8d7901fe38640d290a71c460bcc1ce80ef0112021ca8740ef83ce385403e80ff1c32069406d80371af2016ca9d90ba815b079c70a807d01b600dc6bc805b049609247108e1b020603fc7168e19034a03bc3e286ff00fa036c01b80ac801b079c70a807d01b600dc6bc805b1c4a06c40068e21020638b40978e1d05ee47bc0938e1a825f0034710812f1c4a050e01b8d7900fa079c70a81031c5a06c406d805b13b2387caa18703298d003609780371af20034126824b02b6386c0fe8e1c801b01f406d80371af2079c70a8e25036200349c88e1c801b04bc01b8d79001a00f470d814183fa01f4061823c801b079c70a8e25036200dc6bc805b00fa036c85d812f1c4a079c70a807d01860224001800d1c3e050470d81ff02b6050c37f90af038a247c70e41c585ee08ba0adc07d018600dc6bc824b047a38720a1c07d01b600dc0378d78828304bc0f38e151c4a00dc6bc824d0282387417b88ee828355ec097ce25025e387471381430016000c17981e71c2a06c403e80db006e35e40a08e21020638b420792c500e105060a180871c2e022470f800b05e6079c70a81b100fa00dc6bc8015002205049488e19071e04ec88a873302ee1e641b741419c660504963414385e6079c70a81b100fa036c01b8d7900b61f143db874b2192050c0f38e15036201f406d80371af2016c00a80111c5a4a440818e191c4242c41c7921f1c2e551ca7f4143806e0c3c6bc412f85e6079c70a8e25036201f406d80371af2016c9c891ef0496386c71081031c5a049e82d80ef8112552203ec0b7028638b409380ef1c5204bc03e8e1d052200dc6bc824b1dca389c01f840f117e428c045833882af00fc207951a828703bc714848b095e03bcaa88e28827f38a4aa8904e824f38c4097807d1c3a0a4477280371af2092c0f382571c4a03bc7148069002211e4243847f1c5a38d471582b5219d03be07780b7802a00440a280b71c2903be00a8011028a03bc7168127021b043471a4127825e01f470e8e1505223b9424293cd068503be1ee812f00fa387414880371af2092c77280112a1603bc20484771c6a049c70f8091055e03640328e15016e21b409f412780fa387401b8d79025e092ca858e3507ba03bc0938e25056a050c05b8e1523ca023c0ad414380fa38740448477006e35e4204812f0522092c772813f80b61f1437f8076824f01f470e81f7011211dc01b8d79025e0a441258ee500b6005400895070f6e43bc19a822e80fb04bc09f82b31c6a548409f82b11c4a0aac70f82b31c6a0a340978ee5006e35e403e83ff0286386c0ab8e331c4610742138e291c5e389c73b812682af0ffc1558e1f01120ac471282b31c6a) (ReplayFast.packedGroup 6 0x4a8453a4e0d8032008c0bb8e0c9187227c4459341112d22a63119188913f13ec46192b5109619d444f861d1d32498c4544e0d826a272a45dc2491d5d225e02c94491e263b8c45188b71102225c034806700ca018ca5088bb1c1a4d5415f94c5298640241248f1726a239b49514e0da8923b8c28088a31102225c034806526aa0afc7068e191d7d3c4e02c88d928923c4ca3a83309e2723648fe94489e1b0d6c7b64f078a0a1132772c625206d3b8e19888d88ab318942ac4edb8c4640da765c1991e26065a752c67d1d493a9e4068779230211b2752c6150c5217c274cc6b329dd3a3e2788634815302a40384e778db2519a46cd44911b2230c02c84fb114619fc93188a9113e18743598e718a3a22f2737c61f117939a627f904291b323648214e678ace5152086c6150219383603380631c19396e2bd8e4f8c6e4992724c24d1b9d1b26311825f144a0d4433786c50d923c2a723c6772451275625f902685f30be470589d52015391633e868117110be617c93e91c013906a3e8e379062191a232c4650c89283630e92f28df70d9450686fb275138d604791b89c673c7473492251d3916ee956838a840f16ec17b400fa916003c1034e31810a022c7204e2f810e43526f9c53f1be5027623a845d094a444404e4e2d811202140458e569c57408c2684e1989b2135c7d449e7a01e190c7d344cf8cda133a4e0c6d929d1171626384c50069170e33f88bc8b7701443fb80c3257e07f42e285bb0b86279a2e2c9c107d217124e0c9c100a21fdc06192bf03fa386411245c580a21fdc06192bf03fa17144f34e298c3a282a285c51d0ada18a428540118db239642af80110ab5376e33e8dda9c4f01f42488f0a9c4b0adca0d4e238c3a0f542344e218a424f7a6c1c0c10186360c3694e1f8a06498a12ac1f7052e095270ec6230b0609743054e1b86b2097c8af4e198bb6393a0fdc49103f5385e409922b24153856043913c9beb135c3a64df388ea03b40ca91909be306fc1a393fe9ba3040c2fac48d095d119623284570be9362e6c586969b770ddc1ab834c9b67423492281269b53017402f8eb88bcf179c7f24d9f8c46182a037c03b01ca01ba6c6c089051e1eda6bed431158135e636d8377001935466098c7d19ca2ebc10b926d26ed352e10890f69a93187442c4d458ace25da682c6911cb1320e1f385d6984f0d845224c038c364bc25f8c6b30d6a2fc251dc6770c364b42508c6772039282e24e864e93ff147c66949f58cea48ba38ec6752582186c276871c93df18dc91049e59d4e39240bc8e4484a71b0431b931704a63fc24edc4a12215273e248844c9343185453a47738c361874642473d8c3611aa0d6c1ad05621cf2162c0eb058a1dcc0e8499b81ba4b82039c3ff00e5260e75d81e10abd24d61c9879f0f421de442589a0923719f4a80490d9906148c594490986ca288a47fc66f063923be10b936091bf186c5db48bf98622c6c0e38c029123098c140487d8c362b2243ac29d05323d12436d2710a2121a60a6851290cf047cab848658cde19ac2e783110d9d13a633f84b90a4e1a5ca4984e890c710f4a0b475983461d62008c101002121860d1889086df00fc1b7485781c2367a2b5c51d0ad521160448fa48f2700bc3c9484386be47820c3c523030d20de23e937c905b115c8bb45af820616ba415c6e1213d20a607d8078902711dc7f647ff81f64f123fec57b1ba11f8e06e8a3a8f9700e476d47c389aa215a1d1c17907450fae36c83ea8f7710a49fe431783120c5a3cec62123ad1e6e0428a1082eb06f40ba430b80aa0c2a3cac67928451e4e00e94348ee30deca37476f8a4227923b4c2df27e51d9e33a8679185d1d7e07993b28eb701543ce475981be4d1a3a6c1ab1cdd1cfe29881eb0e951cf63348e66827f04fc6fa840b1be504fe09f873d082210346fd473d9fe6104c6f8413f827e3fd239cd3731f991cce09981311b511cc615882428e3f3b4c8dd471d8cea202442486990cb25274828471b901a19d429089770c3e196c40447198cfa230221fc1c7087d1c5e29089ee89331f0c24c4713984e193a378c14d13691bae250945325b91b96334941c8ccb1a145064599847e4b0c2bc85988c6b43f46dc46078bba246a157c61d055d08ee11d820e8613187418446058c2640da2fcc69128160b741c1924e8a1b147c0aa850c8be7189c2f8d29b0d3117be09488128ba3159c7f04011891a004209fc13f200d17262ec88f28b6b4ea44248903108d16be24684b28133091c0f7805f008602143ad80990e1a1d5437391091f5e087416a85250c3a04ac82845a78cda14422d2c6370b47188c910458b8d22460a216c0ff03d10c7e1bb86371dfd0c7618e831f056210b22abc2bf1f29151e21e8f290be9082610494be8a6b148424e89ce8a67071c8b2422d8c4208b2235c21708d5094e1b182528a5f1b6c1ab882a89d71ad416b883e89c3189c36a44db906a20647f0446b8cf2521222ac4f11b7111160cf819706b6535a20ac42709550fde0d281cc87e7146c277938e87df16ec4b943eb8d1e18f4366420d8d061f8c40b820c87cf47ec1fa43df834a43a21eec4830a7a13541f2917109ed0f6634786d08757466c36843a5891211321ccc47f0a7a14ba1b7c411073243b473242c382160b0a1b3c47f251d0d0e3d5865b0b150cee1ac825f236e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a415888f51581243e063850291eb50e497494d0911b258c4468a7487170e2c4b18c7d19ca0b449b148e980d21a74a1c8849101a261c66f851b19b1155e93a89ae8a0f0b9c1f3438b98264ed460842b180d2304c6038c0b0a3a50e20eac66d0ce2320a063c6d9018e0f6436886d30bc24aa4348832b1f7e3f9c7e982b11d9a052487f927503aa08e2158caa309c631dc1b28c44818f0d8436c8abb0d8a184c06385eb066223a44c882b10d220e1c1c580bd132623d4165855687171b6436683310262051476689911bd63f9c29b8177002213b47e5803f071636140ed80b11e223e5450382bf07bd0e2e03483eb092212346a88fd91fbe50e4283904c856337ac7f383ab07161a3c36580d705620a9c1fd8fe91ec652e47ca8fd3090e245448748e98db217ac1988fe70d8a031c3098363157601a46d08dfd0d220e1c36688e900220fac248848d09da35449248fd90ac250e40e18507260232726fecda11bf923a66c281db22d60362063c0c701a623a26fec6d91bfa1b3433484d09bfb1b6436582b511d20eaa00cc0191c5536f600c8e348b8b00642e24011803200423adc0190eb51cce00c87329b0b00648e04d7f8032433a058c019016135b600c92ba92b700644ad4d6780323af24a2c0191289359600c94f09ac70064a6f41df8032077a483c019120d357e00c8dbc9aaf0064a5d4c33803230ca66bc019285d302600c8f90975b006491841db8032076a06cc01901b1129e00c84a6806b006401a49e78032408a4e2c019204926f60e39370935b0afc71443f18d0e0fc2461c8091066230a4d5c5c71e1518d6293863492af144ca5785149283482428a48e98032035451591c09187230c71448e380321a3c1f58ebc855b098c76482ad0d9d23662358b8e919700640ee92f90182035475e48c3857e2eb245bc2bf175d228e3138f34912f0d8c19e488786ba0eca308c57b0c6e184238fd0051ff6142477b46c986b21b2235cc6b90d6e1c7a38ac0190b8a250401a46018cda199c288860124fd0c3634484bf275a4b2c4da92490c0237c4339406980d212fc18684d08bff071c38b430d861a17fc02a805305ea1c522ffc0690bfe0c34440813502da289438a488185ca04d22ffc0190bfe01a43449201097e0c3435881691dba04cc4af8673285e112c55f47ff8d1213f441445ff825201a425f85ff061a1ae435b8881209e1ffc36c878d0a2605ac9c28f15130613b41958d671ada355c2718cd1237630223ffc069061a28542818d7d0bfe07946af8a370ffe2a8a440d24900d1171e00c85c690530064900801124fd1ffe0e38ab88a5318dc294406980d21b5c35986b119b20c3409dc62324a901a63ff86b30d6233641868cdb00d204ec78540698ca61a6442987a70d6617fc64e89ad13561ad435b882919ae2ea415f8391072a359403482f304563adc6b148298ffe1acc3588cd90a520c323ffc6b30bfe32743588cd9061a189c31b8cd70ffe0e0c41447ff8d66189c96587ff19b520a66238ba90d6e196c15f8e371fc11ffe32986b30bfe327435b85f1057e2ea238ac6b1157d17fe18686db06ee1b4c1ab89f70d621acc92885ff19b21c2e8a7924888f718dc5104407a5320aba1b8c6230d890c3635a8a90840f53540cf4069834e17c4a2f82a108f603b489540678d6640ca032c34902e50056022920b08ce1c3c3d8801508024d7200ad00d00ca3b5c90587150fc21c443a8870b01c6119c04280671ee201a400a8fa7040e20a407d8e9523e63c640d4818121a6073a103c479092a04fc252853f110e3c6200ac0671ee2017c0328ed724161c2c0718479010a0a4470a80151df63fbc08e90f31f9d01a602f828d002a3fbc15382b513cd019e18682a5061a11e40328ed72416081c29f8f1901fe1c543f0870b01c6119c04a808506e201a43e282cb00ce36147f782a1201d081e6bf920b0e2a1f840718467092a12941ff813f137a1ffc103908501de17aa034c49500d23c642ae853f138901a602d8dfd00d2424a1b8c1af036a3becaaf8fee861b019476b8fa7061a190c807430d87de01a61868fce80cb482c38a87e10e16038c2338479010a01740d980650f8a01a47b8900d080e3e9c14a828f201e0dc47c6440788ce038c905870f0e061c543f080650e1606cc042847900ba1f14146888101f6221c78c853f080e1292443d03f1f9d22061468479092a04fc6fe84a502ae14fc15d8f191f9e40fc7d34069851a0a741488fef1f4e019e23c849523d23c6429f84a507fe4f8409f406589c6385a02cc0ff2359008e34b92991419006602c80230032225c033806511b20c9444388a328922204a50900900d2230c26c8ea9042e22dc2ef8eb89187225c00c88d9064a0164a2494a12012230c0338f730bbe3e02034c023003201a40338f21042e22dc2ef8f749187016427e8018913f10147b4488b8ada477200cc01911010dd630f8e98819b1b841af90c0817f1854a1c401980325122031c2af0c4e4ab200cc01900b100965ef85f08047009436d88968033225c50b88971116230c1ae8e0d019a184c3128019075209ac13d8e4b0046066ca6b8e9e804723a44718fe31195006644b86e11116009400c81dd06f2003200cc62500ce018c6e285e30d26188c44b80cd017e008c00c80a705020dd48ff4025912e0d7400c802512ad222e44f888a9c33) (ReplayFast.packedGroup 6 0x5600a827311de148c28f8ab90ffe2ada063c377268623d200ac71d002a031c55d865f118619dc0348b4316221a04167869910921de48308623168215a49eb883e8cbf031c4c08a7c8a1b04a4a09439390162074a4442738a1a2aea063c39304e6410c063833d8dae4e141934273802a09cc51b8abb0cbe35f44744273802a031c1c98273067a230c38ecabb135e2b0219ec01500d22d0c59f8b391676186c4e042738db205ac4c140c79546031c1c98015157628dc93182730a19031e1c98015018e253419e8abb124214360348a4f0e7a299a19ec8d511e909ce29189fe818f00541c980c7157619dc1398c7d19c222dc5a1427395760e4c00a80c704e60cf438e85230a3e3324669867f210e04a49768c0c867b186c33b8069258222f432b867b0cfe31dc664937924c60d8c66384e10a1a14ec96e4273967a2ce42788272818f253400a80c70c36270c19e851f19b6302c94e8ba8867b186c33b86d900d21eac42c884b21ce0cf463e89bb19b605544848c4b0d22004600886cc867b186c33b806910b2439c9d488bd0cb219fc1178c77199a055419e836307b1270e4a6806916862ce459d89c18cfe1b9445e40c7929a00540348b3f19c6332c66a867f018e147c45e49af8c3601a44c9c8bd12c319fc55a494d8db212fc84393030a25248628f8525197923be00a8a3691d319dc03492c11581232e0f693868dcb147459b42738cee01a45a1827325810e4e00a86e509fa2aec51b80690726327c5fc88cb173d0e4e51b86770c36197ca2d83929197148c39e48b78c3622dc0a846e589da005455d861b0dca28dc461c52515651c76593852318f51b960349439158109ce139865f8a4a148c65f439380d220243cf839320720afca02438b893a4b72139cb3d0a422cda11cc68f0c6e1b520f0c0c501aa0782063c61d0c36330200ac0c7002a09cc063801507160d7c36d86c50472197c0c4938c8cbf1b94266438b818e00541bb92cb0715081e6bc83772686081c70881611ac90e2e00a80c706be1b6c362838b047350ac6bc826b04710e2e06381dd0a0508e6a03832c840f0ddc13d82711af2062c9914105a10e13342618136802b031c00a8105210a1b6c1af86c50c46293c55d8a6714fa4b8c55f4105818e00541c5835f04724bac36d84c90cbe384408283b30592081a082c0c7002a08e432f8e1109fa12ac1c584c906be4bac4c892cb040e0e74082465f8716132400a84fd047204a4063868906be1b6c362861300d24cac13d800d07660dec1bc86a72626398c6e28b73171e2e9c5d582d1285908e600a80c7047217d68218585873e4b2a11cc0c703ba1b6c0e1835f0d8a184c276823887170054063835f09a212fc261838b03323dfc965438b818e00541af84d309fa13b436d86c50c26070c11cc06915762ae45598677275d081e34486db275a359c9e586390c7a081c2c29076840f17d4368419d8c821b4a09bc2070339005611c80150cd2510a00ac015097e197a00ac38b026204a411c84ab018e0d7c36d86c50c26197c26084c91afa04dc38e80151c223dfc36840158db6076436886db1ac61b34a06863d00291c764dd8921138646ea00ac5e1200640547358015203104de063835f0db61b14190827b001a04dc1d9465f8472510a2fad2491efd0e2ea208239818e20ac55d80c70db60d7c3628981047219a4347865f124e28ac31188a50c2617d42899249260a122422784af1aca00cc0618263050208441c545f583ba17d497c465f8bea536a11cc35f0db61b1431188a503ba08e426485f511964f1c93f9249091a49c4a1b844e8beb09ec2abc32d019908e60ee835f0db61b14a6d823904f60ec41be94d709a1031e0638aa287bf0e0c96540c78aae031c1ef86d72622184c2fa8a67156619dc36b93110c461a2432f8ab702d212fc4af8673059a23ba32fc6230c260d6c0348e990a3a41cc6a487eb103a197c0a6940b118604a46d38a7c8cbf197c38e8cce91870d6c0ce9427033209c49b5471d8cbe447466f45f580d233746608521181e19e446145578bea0f7a1f8c52721010f7e55180c706b6299c1f88abb07be501c12f80c706b6501c12883831e1a35f430d867900d22b0496089630d3a23a43a488490b12207c2fd845f197e146c65e43df87e235f470f83f10956299c19580c71576186c33c835b02ee01a456092c11fc6258c34e8211043621243bc871d0d02369c0948557129a0bd42948d812656178415b8deb1d9a3f7c892854507bd253634e88490ef201a43a488d98ad24f5c4b0471da84231221f8ca67018e0d6c8c4862307e21a4416e838328163c549d043f1818e285455b83f10c0b147455943f18db2181450a8abb07e213b436c860500d219e43d59073101220cc36c871d0cd24e0c24a94530c891c7603484cd0e3a04a46d38c4a87e301a41f894ab0ad2236428e8cc5188632ec25c896091b315a40348cdb188e1a744b088490ef24f5a1f8c67900d24b046688ce719b6312c25c83f0818f031c55d894d11b21b5c53382d1206e188c477c9af13262e9c4778cc29327186c0348992935f337c4778baa932714842358a4e91b3186c0348beb18f623642908c74929b17d4063491589fa25322fac4fd0dae4eb4a708ebb0be9243e1c389c091eb1a2400893ac8563146c7a940c7818e35f44878abb018e186c269812924c6)) (q (ReplayFast.packedGroup 6 0x43dc61c4019803221ca05fc6b1017d0d0e34c8849109620341a14e358122023496c44cf899e16722a4c49d0c3a0abc38b8ed90c9e152414a81a92151006611180189c63024404682889c434cac6e34e1f842210ea3b5d259294648e414d876a9b4f0d9487c4b138a422d62498c619126121a6589851d162d0616434818482730dac09c82fc8ca30d9448481790ca12bbe3478c0d0ce52ba6358856928221bca545c6b10ad241c243bc6151011033e43b8a8b10ee033c56c84f115d6335455f86810d3221243bc8a751b4e04a44e5487790ee033c54084ed0c2a498c541867f0d6239c453f4a35958613cc55948d98c2e18645644877819e1a5419586810d3221243bc84ed10ee1a6442487ed09da134c265926321fe29ac2608a6d08a629a42b5843d09ae3b1243bc3c31b4d033e0678a8b019e2974340869710921de453a93a71b4e060c108812910e62bc20c1c217274d033e0678a7b0d3a214c3d38a490d62185415f946d092a060c5188e11072a4f245424183857e18547528a8928da0d840c18a870c4a46244ac8a85094229f20c1ca610ad2185c10b93c2819f033c3408697109228d430a86810d2e214c3d388470f02213c37c881b10921de442586b10cea21dc3d58e1111b22ba415f947d0c8e0e441ca862706c6060c6d38e7714e52ba670f8a4691b329bc52b8da703064dc243bc6150d021ac4517887b145a21dc9b88e2126ea0afca36854501da0dac1b488d90c8d28d633a8a3525de2a920afc49b1691033e0af8aef0c2a1a0434b884f10360d843128e3128fa51b48c48e3515d2033c71bc49d09422aca574cae909422af271ac86b15d212745654e318c4a0d84340918914ae49342908a509c431a049d386f7048e512a577c15f15de301e1b08c018c4a4622577c6810d2e21243bc924d180e369c094925727dd057e0af8c010d021a5c42987a7109e1be440d8aad1caa296415f947d0db20e443238aef06c6189ca3348d98c5642aa0afc61711b23f8c34086971092203460087790d2a0cbc0af8a6929520052600ce21180138ae040932b132251fa710c6810d2e214c3d386b11caa23646bd8e2115ce51b42a293709c433f8c5378cbf8a4229a246cc6810d2e21243bc86b114b223645234c01949a1a0434b8849101a30043588cbf194e1854a6c8ca5244e2fea600ccb5244e300270fca2d1ada29424adc1330262256a70bc22b180938462919438997f1a0434b884b197d383658c8d7a9bfb12840864ddb8c520aba22cc93d08b204326dad3fd19c310146f54cbf8c2e1ac433a8ce1180e1eaa0afc4fb1d3e272c93184c10252114c6d38fd714d210f45364147a76228ba08fc1470292047c0af4b47997e2d1a6c2c35923112906520933b155935f61fc8d79878e132a605d201181535b633c92ee92ab19e44aa46fb8cfa1bea274c4f109d1355e06e8db484af194c12b42b189e20ac26a8c6151bb5073e07681ce981b19ac6064065837e0192688c6b114e91e4e0188792967f1b6459f4867810e38c2189c31310cd240e33c8902829f021c0a74ce78cf243323b0c6b125a90d0e33b834287e71acc1f9405f80be1d82672c08d1ad91fe60d787f88d6f186c81645478c32151a2ccc2a50b31095e35b8256873306a41cc40078352001a671c62324b5254e30f8952839f06a40e748f7811623da3bdc6b50ef5222e341888a98d318546344ce18d3a21243bc86b111b1337e28f8c1699bb3f2c7e984011fbd075633481d499ab13cc56c4cd18e92261c664d3f727d92d3e6648b4e999f492422780d524ce26d2606c671181a144a666c63d1acd332e6648b5f0a3a2d3a664c51f0a4a33e25b3d40316ce14946804cc78a421e52662d49f15cd330e35f86c10505302e1f586d9256618fc6c24b838d022e0a5a5cb4b0a4a302a660c6db06ee0f6265fc51b169132ee28f8bb2976f31942918b24960f2c1c2928bb6993f314c2928b24990753941d84c7d8952238a63dc48d0b7531de33f868118a931d602a84d298971ad43588b9c988b19f46224b1f963e4d2458c4b1f963e148c2928c50989338845da852315fd2ee60eb8560963f2c7c2908b2296cf500c5b34b09977214945844c47829a4f525b2c52516c9311633f868118ad310e28e85211a4d304e2928aca90db199c4364c11887a1dba607c32d028130366f88e5896972d6c28e8b4a9817147c67a4c07980214845fd486d8cda21b493f4bf98cfe19f46124beba94e1b325cfc67d19dd2e3e67785210a3a346476a8d10968704a400c431d8dc240d201bc6670cde19b418e8115028a034c0e080369683147c2928cf682b74b1c0ad40378af208fc01b459f85ee167a59fc69107121b4259cc67d0cea4f4c818905109da52b259bc4f115ad153e30f854e9243187c290892091df1ad44774b27897e19ca1c0c15527a90dfe1bf838101b104be16e812f26692c461b193789577060c3c34a0789160f9a4ffc4a72705270e1f5890f03b6539a2dac51b0b69270633889851aad004636c80109377187474c44478a22249c2238449270d26be16e835b28160e0c191cf150645260e1c18f0c929b18749d749219ad64dd2477c6b1193123a66ab867291ab0d647a546e592421b9459d48c38896182245bc6e103ba003238ed2410645197e96581bf136918d6813833509a116d6278863484e7159c33e86750b69) (q (ReplayFast.packedGroup 6 0x178c5a64b9f81722d9c63b94b11caa23bc45e8ccf16952d9e1ae86db0d2a0ddc29782b716ae189c5b28e5518ee17c25b2c25f13ed2d5e1bb946a969f31245b68b6f16ea1a0435a8e6e969b0cb479c452f865a14ba59dc6371ced2cc62b4861727852c4e4248903108d230e45284471ba518ee12f8ce311860074010925712be19bc31d8a2492bf01f4713844c91ff395445e48738d3a21c642888070e2d17fea008aea8b17189c46a425784ae3ca445e456186be0cb41d640b9817215cc07740b98ac202e47fd8361286621ca2b0cc07017111a636c86cd24261582191c2dd06460d3a04ec0e3013911662249248835b2834234862710e102e605c84ed24c608b405c81ad0b163fec5a7845916622d9c6218b2d1891162e35986b12672513222cc6750d7a22f43d3867f0cfa32a45ab8d19137a2f020d6c0b9169e08b47fd8fc10d2a1b6459f8941270a3c9422c89cb1d3e046c09a90f1066219c42c5801f0359116622c8cd9117a19fc5cf44598cea116434c86570cfe19f41178b57191a0e0469044598cea212c5b28e99167502e65a7822d1ff61a7405c85ff199e11622ffc0b90d3a2d3c1168ffb1f821a542ff845988b2257a2ffc2dd0d2223fc5934459909e1be4424881f0cea17fc22c8a7516ce505492b45ff90a2201c4258b131d3234a465885ff16bd02e65a7822d1f821b644a0938529f650e47368b4d10d239c405c89ca969f08b4802495fa8ba19d434e9439169e212222cc6b108b250e247fc95f1e2a23fa5a7cb4f168d23fe19888fe92ab12e44aa500789ba372c6df456389f6158a4adc66d12b6134247fc66d11fd401630a861d1599400e36d8ee49fff007409981369ff726047e04ccf999e495a11dc2df047528ae515816e9fef148492e4ff18d622f326afc6151fe109861308d5e9feb1a54196487381de256c4394ff38a4222f27f8c61d19113fbe312831c9fdb1b6c81a4feb97be22f205fc0bf14e93f865ba8a751bb62df27ecc5db0b353f0631290611f813f5e37c8a0a9f9f495c5e64f139842055458a4ccf83da333a727c61d186d2c4e4258e9910921ac49778b13101133665a284f30dc92cee59d84f316a52d9642588490cea3a649778cd909e6344a5a7d45d1e26202222cc45916c92d3634b884b24861b947278b4f169a4ee45a24e4f8cea14944dd802316ba18a45af42c585260e3c1624d438aea350c7274fc78ca624ca7e0c22d019d350e2dc903b143d1c7638e9334965b0afc752490d8a4a2bf22e0d47b20d63b022d8cb2d121910c62d885c105f30be421880148ad7347c6988d430ad63422504c67f1411032605e80c905964e7a107c20f0ce53efe048808d017a032497d4f1b9e362642107c20f13cd3ea69458638835b06b411f4fa595ca10f45674fa1891a1b4a7b9cf7314bd372e26e8dcb048e37527cbc49d14a1116e158845b20350e4e1c9939c8c7751e40b846398c7618e406c4cb99d6e00324f7ccb929210ab62bd86230d1e18dc7c689ef2076175a105c20b05593e5636d837b29d13e4634082d725a53e3631b89d91fe12d4630e861b1949237e30e88de95df12fc4368aee8ed71dac5b0851d16a11dae292851f19f5054e0a9876a9f070f4c3b54f759eea2a62770cee1055d2e0e33f8b829f03055425c854697374ad49de947c972f2e5c5ce8b9b1bb62e42299c2bf0a65158e25385629eeb13c454a4f7394ae13c45294cb98a3614845d94b6b9a7a2dac0e38cb89e3744e478d87f69ee30df40b74f6d8a4e019a7b5c6370c4618327a9c6d908f53d3e30a86290ec136d6a4687aa99bb3f4c7e58db519b93d2e8a686409b9f373c00a4f3389221b32762c3cf0069057e250815e9d7f13f4821417382e606fc36848c399c6014c17a45c59d7e3b121e7c5c5079d183630680910b8e230c01a4f2f8cfe19f468d4f21a4023c82794c6551ded3c9635986b5152d3c862e38b269ba7374c06c4f1d8ad2254a78dc4a90ac53c5e0b484c50896145a1e7c44b079d21f630e887c9e27147c786c52319e53bde33b934c9dc71acc35a8c949daf1acc35a8c909bdf0a0414586232421373e2f08dee8827104c6e74e058a12381201bc573006d3b2624992ac9907358c6414ec59566127455c4ebf8942126c5634ebda09e4aa450f41c993b20fbc0e44e499c92371a67fd1cb19fd37266e584031b91104e2098dcd08223da2209c413081a3722724cf5908123d72306c60b0c1a024c2e34dc39c924d946e1824b1e5d39267a78e491e49373e6e78f6b081e3de275ccebd1b9d227e44f8eb89d7b3dac2028f709d7337346e484011b95227e44f840f08123d9a44fc89f1edd3abe07281d09bbf3f7c6f5840f1f951ce639c8ddf27163792754c4ab027d37be6f58fdf08123f4a6f3d2a9275933fe67f8fc69bbf37bc2008dde98fb0aa432041df8d1e0fac63e92df03be158a67fcde7080a3f3a67bcf371bca09247ae44db89b60aba5a2cce90a3e2d12621cc4319ee146c67f4b4d96822d325acc5210a3a14945ac4e9594d214745364cdf89e62b52434c8690a4a337a738ce710a4a14745954e719902147c5944e6d8cfe08bc28f851d1689250659f86911a0a49fc4a08491089e255c018816e9a0b0e0c6824e6b8d2249fa5a4c51f0a3a2d22725cb050a3e2f1a240d23929120ee42409324995319f433f8ca896472c8c28f8c5c9873) (ReplayFast.packedGroup 6 0x57458c894110d1057630f8675117a50e432b867f09da498c5f78c211e264f52021c61f002e010c7f1815d0a4a1474624869105d22c0a1a0ce7105d216c20aec61f008624ec09483410d6a05721a0c93b0252495c7f181870d662e520aed4132871010e311801700860574311861f017219d41a183d5002a0dac35a88bd0d7a50e432c867f0f2213b49318bf909ce0944789834086d72c3422c865306d5116645e867f17dd010e58c8869167e010c8c4436b8d322fc442484bf24ae1d0c74f8129030a2fca174c86d055b303459342358c3e061e49d850d28710576012815d0c3e3f8c5878be90a4a1ad445e867f17f905760128b8d0d6a243430f943909da2dc404bc3c31275017e12385f0802f005c02f929d163221a4577845880bf025c02f8017004a033c0c386810d32212442987790f4e060c11a82f51b0203d415b872f02ba0e4211ac0b90cea24b45ab4187846a2f72095c5052075025e02f8017004a30f43408bfb2592060a02fc0170c3e3f8c02f8b1910d22bbc25f8e9f1185017e30f80171fc6009406780b90d2a0ca402f8d7b1ade178c7a9812a80bf0094067863b17b21ad47f54017802e2e04340802517421a64424878915fe033c5ba8d710c7619445c84017802e1494516401780be187c0c38963042a086c1a1893b07aa0f4c2c4812905d20dac00b86811af61a6435986b500d2211c3c0897b012e495c4e58bc6802f04a410d8025019e02e400a925713960ab400b8b8886d72bec92b8d7b0d662c0a0c3c025019e2dfc0128afd0a4a187c6bd86b50c762e3202fc0250172017c2928af880bf187c5b8834307aa1a545b680151af61acc5bb84bf1d3e017a0aec36311a9025e340869910a61e9c4288807109e1be442487790e8648fc0e387d920fe1bb4374836b06d242d40ae8187012e119c3db82af090e1532095c0250d2a299402fc1e50656051c6ad40178252085401280cf0cfa4ea46738849109e214c35986b50e86206c3d385e11192071c09587d920fe017c48d85ab00c2121437780170f321ef49868e8f07c9232692b8b208bc31ad4359863b13e90d0e33a83430caa194c96d445981721a5401280cf10d212fc22c8e9f09a20fec00a85e106563372461c61f017200541ea88c9118527d692b8c8e925b186c49649af983a149458e493b93ea194c32e908a925b187460d48c39826290a2bfcb59168d08ee2bf823a912f146c5a448918dc22ee2421c61d28311c5634889ae894f480438a42c9835638ba14fc6d91b05086607a8ce4808726d497e9256804b260436d80b9004a0d7c44b837704324a9434a8043053e0e7416486cb06fa05dc1c68505296a480442180b1199a11cc2f18fe71e223f7c0d4853f0e7e073a10cc897008600941af86db0d2a3a8410c863d1122358a10cc0b9004a0d7c34a8ea1112e010c365837706fa178c4b988c3094e359c31c848d1caa53ec4938ff50431230e1bd94b50c821e4e2489248808700941af889706ee010c3c992a50db60a7a421c37706fa0d7c6b1808f011a3e8c966429fa06e09ec14f819a8f271b6c5108043112e0ddc05c80250be653ec72a86950bc61cc42ab832d04333b0410c44a786be076442180a31f460a7e0cf81171efd010e44b837706fa02e401286db0d2a52d43c9814b094e2884952839d02ee178c39886491b523c4479c8f631fd23b346b29035053e0694239826b04f63e2472f80890086037c8a144a78db6288405c80250d2a225c1be837b06ee129ca5a83630bc61cc462289b5029a230c34c8849109e1e2437c8b971bba3f845bc48c3865a3b02448c35f03b20cb41d944a7a96a0774452927f278e19a425385111186111c2278d9d059200cc44848978d2a02e401286db0ac2225ca3586271caa0adc368867b0be1244e32086d1092224ea44bc0250be7188c7f6421993de391445e4213a7ee22f20a7d3a3255900964c0835d0db602e4012814f1892237c1098219112e0dc4625421991be0864624835d0db60ddc5b285f317161ac444bcb83117917ce46f8c490d0235c46bd81290d661ac47e7421986ba1b6c5bc8b6d16ea2d3c34083770d322d9442786f91fc22c241574213989202e45c38d7b0d6a1ac45cc863b17ad053e01285f3046a24b401285f30db619d458c861b296a2fdc53a8b0717c62f645ee8b0b1226127496e925d04ae284445e86bd0c4e18b431582c10432084c1e9867b0cb21e440a788970d9d2c1e01285f3296a24b45fb861b1c1924b605c86db06ba0ddc5b28e55004a17cc7f180b90db60d741bb8b651caa00942f98a75160e2f8c5ee8bdf0d324a84424884f103e1be449682af17ce2c2634784e0960f1a045cd92a1160e330460e4b07a56a213c37c8849103e15a41bb86db08ca189c36945f381722d8c2f994b51caa23bc63b88bc8be70d7436d837716ca39541bb8b630db619d457886b1117a35ec404867b18ca314c4198ee0804b02e45a688df160e00942f994b11896333c5c18699117a21244238e71161215a448145f38d2a0ddc297946b056e2e0c2f940258d2a2db45ba8af90d02149434c884914762dbc1bb852f28d60adc3138024960f237c5838b8716ce1a048828b98969b2e7c11a8b4c96af4b445f64b4d969a2f7c05c94b11caa2fdc45e8ccf10d12d365cf835d0db61a5405c83770a5e2d9415b8b571caa189c01282171982)))) (q (q (ReplayFast.packedGroup 6 0x2c4e6f18de90a123692587cd3518c608ac5e74b0d8c3636d2585c3590db60ddc5b24b09944a19bc03e4b0784221dea283c50707e92c16233903d04092c062dc92a895ff2bec21d4afda1ee2bee10880b895f311d422b90d6935f0d1c9414483a17e1ecc2718483290e0c6245dc03f00e240bc0728f0489bb22ec26e89af048e372c26c8d90935f36fc26c8d8e89bb1374126824b26dd06ee0dd92ca917726bc26c8eab1176364a4c4c98915a51846308904f1cb5286606b914a885b0f349c340d3885a034c88949f7879a11322a5c08101fa152a4fac2a71dfd26be6e58f2c92e71cc44b98efe92f70fec1fc80c51d591b3633486cc92cf132421749639eb2120c7b049418cfe4d12355c5d90d5524ae2bc88c91d3d08ee12d823a80b30a2402c828a9237256c2cb490d9e964eb21a6d2c729920d320afc15f167916767198ede8af318942bc82210b39232633691c713cd230e0f6932887e31acc1f848bf8d66149c42148978cfe308a0fecd7725b9056e0fe815a90e7111426848718cf22dea436c3592815153e33b854e8f9f085c9ab46518ca2298a3ccc67109951cbe52b8a5314b6293c24c8a508ddf07b4ac646c38d7e1b0c1d946ed8266495a374c6b50d622a7a366c66d0ce222d232bd257026604c42e38ec489330f5424c8d448cab126c79346518d6a1baa2f7c2dd143117866fe88311115129e34884a68aff2d642bf88971e1904be3488383025d059e12e81668b6302947ff45a78c4e254a253c3830f9d059e0b384a68b13175c21085ce888f19a422345578a06179a2a6c69506be1b6c9fa454989ce1d6a09bc15d06be1a542c3802504223acc36d85490a9a3fb413e8623026e13b4082812912ce50fa09bc69d1662212453a85d50252495c09b454d8db60d7c1bb856104ca27da2a4c02502ba1a547f682770aad139e0199216890b1e1c2f78ddc88b32144403884f0df221243e88f850a910f4e815908c870313b4931434389ce27643fe42ef9646148c17742fd9c96148c9f542ef8a362c820aec58702ba095e00b8187842245020aec15d1632005c108892d04ad057600b8211030e24b40ae8256830f186c00b8211276a26bc12b415d95de21a200bc0b9002e2b2430e8017017205745b184590cfe22f43588af10172005c012815d0c3a2d8c177838108b219fc45e86b50d6612141a1818707a634920c3c0b9004a005c0ae8b6305de18741c082fd090a116433f88bd0d6a0d0c49d8129210e13b40c380b9002e0574573434386862cba22cc0b9002e1874012815d16c60bbc1c08b55090a345c0e39371177d0bf617e8c228703329c65a91230d6a1ac46378cb706d70b741c18a1885df005c05c815d0a9a0e041b582ef0d6634945ad83d3838e0f4a177c0b9002e31dc5b182ee86d70dac1c080b9004a005c63b815d16c6187434a8459065607945208d5a88b319d43d594d9248641cc9f18c6486d70e0405c8025002e057417ecc31117e1164278887082bb005c05c815d05fa0dac4a08b4a86d70bf40ae85890c3a170c1b54589802e02e4155948086d7187400b80b90cea34743588859117a207432a836a85fb057400b80b905fa0aac5a542fd8172005c2a6815d0c3a121456a867f117a0aac1a18ed685571a44174415d855602e400b861d0a4a16246bd86b315be187417e815c8b13005c05c8a86870302e400b8ad482bb0aac29280b9004a005c067861d17ca02e400b8d7b0d661ad4615815d17e90aae05c80170a9a187458d82ab16960bf639483808557005c05c8b2518ee009406785370c3a0aac5978017017235ec3598b5b02bb30340ae42ab859e19d435a877b06ca0aac4049451008e451c07587831e820bf22a6c0b9004a005c5564459984611546184381802e02e4a0f8c9f12750d0e16e815284331b640214187838e21ca021cb3f0d2218e436640178086005c22c81871fc60e046248fe3127604a492b945d0685061e22c81870086005c58c8c190c7629d43588218890b19d43cf87a11f8e202222cc0b91caa0e0631d81878086005c30d8186868722f433f8bb0830f0e047f183430d6a31240c343438b620d0c394893a87032fb458c8c190d6a08668918c14802f005c68280430c36005c10c8fe315fe1a4417483430d6a32ec0c343439ce2061c3598c8084332fb435a869105d2305443485c282bb0bd46718a251432360410c801d037e05c471384490b4d054e50c90891b01010e02180170706187c0a985210a4a18ec0ae8b191fc62c120aec51d0d22187c36c82e9045e4c5c665815d0d32189c2b4845f2781054e021801707060b7430f80b906860f5400a81531fc624ec094925713960e0422c9335029a1214a6c923b1fe1121630f893b0252495c24286b30d62344a242c61f127604a492b8fe30cea22f442c86570fd62f0c8148bba88b3187c7f1838305ba19d4a2688bd266a195c33f822f188e2f0a1e9c4f110e5054e30f834307a60f5c12b8043066619d41c08a750d6222f442c94390cae19fc40e84ed24c62c54610892b087a054c9ea43818c76010a0aecccb045e4a82021c0170086057434883810a3a0d0422c8b5924c613b439492e888b325041178ccb0d3215a4589438182ba010c30f86751fc624ec094925729f622f432b867f17862e4c580838117750dae34886d9128208bc21e93aa82bb010c00b8a7517ee) (ReplayFast.packedGroup 6 0x60407d8e7a839f03f47ae8f6108f2036c02d8039090e1bd204ec09d1c9a073c78080f91b8e065442f41d588ce52647ce41cf9ec206a407e8f5d0a7e036c0e68f61035203f47ae853f08f21cfa0a5c1eb0a61027607e8f5d1ec211e400080db01e203d40798dc71e923c0402d814b06263d541c78293039e02743a5414b81fa3d747b080f31e0214fc0788dc7032a036c75883f70e9e1c0c45d8f5681f7013c44040b582223ac2004c8611dcd001e19a8ee6800303f47ae80c51ec2000429d8f5f000e3d647b1842116020fec0ea85bc800f03f47ae8f61093a030406180c501fa3d7429f8f01175a393407c8dc70072016c07f8f4908f2065406d88390e1e437438187cb05761bd429588131ead00067b080011eb2002472680071e0203e40a58dc680cb03f42438f5c800f021403080fd1eba11e40ca80db00ca001c3d4406580ca03f47ae8479032a052c6e380fb1e920a4c1478f551e8a02d43ef87dd21ba1f1c38681fb1eb60ef422e84df06ce11042718ee70a0a3ac41a4817483f703f47ae80db090e3ebc78f81ff072e0d243ed809e816b065407e8f5d01b6129422e8f63016a3d6a0a5c0fd1eba11e40ca80db02ae1f7c38340659eca01947a480fb01fe01840a580fd1eba11e40ca80db0c622c147ab4157832a1c0c3f1414b9e02021407e8f5d032a001c37f8b8a80cb03f43218f5c801300047ac8f6101fa3d7407a8f49001201943218f6480cb3d6c1de80f31e0203d47a480f11b8e018407e8f5d1ec206543138f5708f200fc57c845721c21f7c3ee8df3049a1ec43e3828f07b60e4c416400981e63c040d480f51e92018407e8f5d08f2036c00486ff0e061ecc6c680650c863d141da81fb1ec900260798f01035203d47a4806101fa3d7423c80db0c863d8c7b280b51e8a363400490dd00c902d60fd8e610b6e0f32004c0f31e0203c46e3819500123992032c19501fa3d7407a8f490c863d9423c927101e63c040d480f11b8e031406083e51082138c2d08eb11cc23d1442287fb0a6214141e5844d0ce600c4348814a80033d8400080651eb602d472680f50f8a3d2205acf61000201947ad83c5016a371c07d8f49052a0a3c7b281fb1e8902d60328f5b016a03f47ae847902ae1bfc0f58dff20751f6e0bd8ee682af06543f1406581fa3d7423c81950fb61f7c3ee87030f621f1c38680651e9203d407d8b8b1c99019607e8f5d05260a541478f551e8a055c7268f571b323e74282850902ee0194773415781e2371c0ca80fd1eba3d5c01f845702ae0ee441683db049a0e4a3edc19501fa3d7406d84a50007115c7ab400181fa3d747b080011c9a03c407a80f31b8e3d2400187c51eb62be47ab40039b8e3c0407e8f5d032a036c02d87df0fb61c0c003800300e11f1607e8f5d0c863d948ca8f62800303f47ae8f6108f2065406d808500023ac402e81b30f8a1ea2000c0fd1eba3d8423c80db00023c0407c8dc700b6215c04ece151e2a3b9a000c08501fa3d747b08479032a215c0038001133602747ad499b80b6371c82784251ec5215e0ca80fd1eba036c3d4c7db0e0f1294243c4671ead072e2068f56832b3d8c0ca83ff16023d947ab80fd1eba103c6e380fb0c863d220cac0fd1eba3d642008f5681fb036c07b80fd1c9a371c01c819500e224142438f6502063d2407e8dc701ee39340ca899b296e00e406d807107fe2c020cac4871eca03f407b8e4d018a030c37f87a9032a0ffc7b089051eae3d8c2dc8d9724c219041da8f5b0bda118423f8442832b072c7af86ff0f6606543838f591eae1dd63e18f608e0f413c1e287070eea1c0438684871eca03f46e381011e0203dc72681031e92107425494b903f63d146ab885702ee0e34a024b8989aa3d820e5c1cb032b3d6c0ca8f60839703dc72681011e022e3473d9581171106560808f01034a036c0818f4901ee393407e8dc7171a39ec38287510dfe016c060819505260a3c7aa8f451722072c0bb817b1dce045c9574b9182060af47a44b8d8e021c347c54b899eb2030437f8f61090643c475844879ec2040478081a901ee393407e8dc7090e040c7a4829517123d7c7ab805b20261c0c7b1842717162414827921d1eb52e2e3f18dc697133d5c0818f49052a03f46e3805b01ee393401c808502023c0406d84111cca1bfc7b0848703521f120d2c1a3034a150e77385419e2a3ac220bc5430a8a150420b45438d7639d42a19164850b1a9c7d341678c460d841458285014a059a5a6c68b0d510a8e1518b4d1b891d8630a8760970f15b47a74b839f521902364c1690d91121633c86b50c3a35248a386bd21ce070c242464b856e192a242c77f0909158613285608f5719e43d54b818cf24b425bfc0e52155137626e8dc296f3140447a4b6d877211841b3949701352d9e33e8e6727512d6600f91e28ff314243fc4b5783b203625aac13313cd2d3e33a8b4e8d5f1a2c3574b4f8d7a4f4445e46ab859a08c22e6c68b0d550ace2b985d90d16503c48f80d705660fd42e64b4d943231f25a4c6d71dc92d1e06794091aa12cf636b90369663161c00a4b2f89ce257a057c0af10752c8e33987c184b62322015c6250f81006e00d802b044a3efa58ec3eb167e243c06c49378db224da03bc0e500ed2c6e030808b08fa1eda148c291048e4eda04cc1ef0132091c8294b198e66134258ac137019d)) (q (ReplayFast.packedGroup 6 0x6d618c84e30e6a1ef48df411d823a47c20d2c6391355064e00384d28013001c73d81b9037a0024780417b878a05ea0abd10300e104f67ae80071cf601047ab8f9d0e1e1c9c09680071cf6042408585428247001c73d8ee702fe371c06e80011eae3cec1618f5d1ebe04562448555096103ee0038e7b02120604020872b2431026e24480010136371c21484ae813703ec7ac8489000e39ec000806b01ca045437f87050ea2026c0bb81811c9a029c0108905089e3d842418eb1037a483c93a8d7f04be0d649f3409b8912000425885370135045607280071cf600ec24480012ad601c207dcf590386001c73d80fb1b8e00ec07281150e9e1c0c4828070822b070c7ac80fb1b8e03940038e7b00763b9c0d1817909da122424a84370002073429b84ad07fe01c44308f570dfe505c3d98963237d03ee7738489000e000421484ad1ec203ec726804d1d96029a07dc0071cf6010429b81af02fe03ec7af8555027903ee0038e7b02163d5c05ac7c321424a2203cc4e30a8101862118080801740bc89b8af8800f03ec00380611d62002c89384e48017002c7ac848b00f20fd40058f59000e35e203cc00b1eb201de20e8f6280c33d5c0038f5f000201841ff841102ad01867b080611dce001c7af80fb0a6e135c3f48df480c3001c0309263062d01867b080071ebe135c0058f591eae03ec29b80011e0215740308dc7008a1c143f384f680c3013c8e84045807e3992005cf57000e3d7c07d85370806002c7588d590fca120c7b0400b800e3d5c1db8f5f0806449c78083dd1ec1001e0038e4d000244d46e380611eba002c1ff8487223d002e0058f5b209e0112005c0611eba000489a8dc708ea002a030c001008a122c20d84ae800f00040038314808b000489a8dc71eb201147ae84770017002c7ab40459eae03ec2aa8f011ec2000489a8dc701ca3d64202803f00e21bfc2418eb1022a43fc59f81448017001c07d8537039640bc89b90d6800f03ec29b8177000e39340298193031a3c0477381a31eae002c7ae80ed039a1d3c381902f00ee371a005cf57000e39340c98f01031a3b9c0d180fb02ee14dc000800b1b8e00fc07281cd0e9e1c0c05680708017001c7268053000247447ac8f57076e1eec7af8061000e39340c98f01031a3b9c0d1808702ee03ec000800b04ea09a478f8f451ec2012c0f887c30f6a1b9c03c80b4801714dc7a480eb039a1d3c86e8774800f3d5c00380dd01be048c6e3400782ee03ec29b8001008a3d7c0038eb1034a1eec00594ed1eba3d641ff847703a906960bb85370002371c79d8f5d0aaa3c041fb874f0e061f8c056c9051ec6122c87d4007808a3d7c07d81770a6e00047b080791b8e3cec7ae85551e0206a40e6874f0e06001c3f140458002011475881a5015a3b9c07d853708221f8c38287510eb2449c78041a5808a3ac40bb800103123c0403c8dc706de3d82056c0791b8d026e0d281cc808b011426b8f60808b01140bb81cf0f721c443ba8f9d01363d647ae84611eb640ec28281b51dce06ac05641b5891605dc00081891ec23c041b781b5095d073e0bb80fb0a6e41643a8874d07ee3b9c0c48f00827b41e478040759b8e01d43f194b928f609d472640138f6642fc1f280130279072e0008467062a39320abd4ed1b8d03ee07d8f5d02ae3d7c0fd81cb157203ec7ae8157039e3d7a0fdc1571ebe03ec7ae8f631eae498c1378f59171207ea137c4251b8e40bc38487e1039e2be481d8f5a83f7055c7ab8f6307fe3d7c07d8f5d03f63d642128dc704de40ba0fdcf5707fe055c7af80fb1eba204c0fd87b884df1c140fdc7e709ee073e29d8f6082af3d5c07d8f5d02ae0ffc06d8f59076e073c0fd8dc7007e4d7c81741fb800244d20e7cf570002119c726832100a60c547808177031a3b9c0e787f71b8d073e0d180ed205e1c143a881cd0a7e3d820cad02f08ae0ee49af415781f617147ae40fb80023d5c07d827f095a12340ab93ad0a05055e7b08f591ebe100c26a8ab481f7065407d8156836b107c6e341579ebe0ffc7ad8f63085610746e381571eb1065600084890961055e7b083bd09aa0f740ab8f01064239320bdd5151ec5055e20591030fc5048e89c8f00823704d408d84ca81fb3d7c07dc4271ec503ce24880f18c623d9206dc4211ec5027e96b8548813b47c4758407780021fda01ccf571dce39ec0bc8f6100720ffc21484231eba258c076853f03aa01968bd8e4c8073000404040079eae00e403583ff120a103c8278f5d23523c547ad81ed1dce05dc5b64001800e39340788dc700b603d47a48f6101e63c040d480fd1eba14fc04e84790002065406d80c100ca3d1413789b300ee0b1437f87051eaa1d444d781d11dce0af470a406580b606a429f8479108a36343a8870303a20afc03b40079ec203cc78080fd1eba14fc23c819501b6019425287dd0e1a027c07d8e7b01e63c0404e80c102ee05ec00340fb81fa3d747b080f31e0214fc23c819501b606040ea8f5681e703cc38780c1018603145d68e4d01fa3d749058f5681e7030406180c5175a393407c81571b8d027628289b5013a05dc07e8f5d1ec211e400080c1024637c40b78f55069606d47a280fb1c9a03c407a80f31b8e3d2478088450a7e0e3c3a88eae81f7000404e8177024603040b7834b1be23d5443a8f61036a073c6e380f91e02) (q (ReplayFast.packedGroup 6 0x78c7738f610a32155482385091c9213ec55b400b80123c0400181b900ba3d6c0038e7b02ee002c6e3803b0026019408e81491dce00b42aa8f611eba39240d7850901d221e2016c0091e0200044c081e88027002478080030372001c0a486cd0999002e0048f0123e6000e7ac8eb10016004c00180071cf63ac402e8f5b1eb20024780802d09be00e439687c70e1a20dc2828f610a123b9c02281770316393402080a0808b002478081b707fe01ec0b840399eb23ac40038e7b02120272016c0071cf604243dc90590139004e7588f5900ba3d6c0038e7b1b8e00ec01680390026137a01cc02d000e39ec6e380031d62042402e8f5b1eb20ef423e80091e02022c724840b1ebe3d8c19b8f651ec206cc18c872d0e6a1f1c3de844307da244431990c701ce037404d8f48805b3ac47ac800b89c63d82001c0071cf63ac4084805d1eb63d6423e80031eba3d5c2308e4d001624140da8f6080271ee43de90590e1202a4a67400b800e39ec084805d1eb611f40048f01009a36c43af904b02ee3b9c7af81ab0806136494480130e45000e02e80031eb500267ab802d001201b47268f611eba14fc02e8f5b00163882016cf6100123d7429f80ed00ba3d6c23f80071cf60ffc7ab80490772115c19f40099ec206a402e8f5b000e39ec7ab8049001200e401683ff0852106c6e38f5901ca01c43818b1a805b001c73d8f5700923d8402e8f5b008a3b9c08581790a1200b4096404580723d5c7b081a900ba3d6c0038e7b095614dc03a8e4d008a03ac7a4827b04f215c2022c0071cf601747ad8f6103523d5c255853700ea393401c80451d623784037407588c221ba037c5370012001c73d8f57009201747ad8f6108fe06a40458dc700b62dfc3db81770e0649040388511120a13148d44045895614dc00480071cf63d5c024805d1eb63d8423f81a9011600040848f410126431c0bb8e4d09c63d648d48021014d00e67af8f5700ba3d6c0038e7b1ec200e47738075011611fc0d48009008a371c06d806f0a0a49040ba8f6306b6070c6f6819e80eb01747ad808b1eae3d8423f81a9001201146e383b907fe107c1ee8f5880df01747ad808b1eae3d8423f81a900123d7c0228dc70a7a01d43f2807907fe01bc27b40799ebe01d43f280071cf601747ad8f611eae00e4773808b08fe06a400480451b8e14f400080db00f213dc20192a71eb101e60de805d09aa49d47ac848b23520fec1e3927d0a22071203ac05d1eb6022c7ab8f6108fe06a400480451b8e00043d981eb0f860e647ac806f254d00e608581790a124a24016c3bb074500267b08001005a00246e3806f00723ad47ac40399ec2001c26a807900723d7a037c41f08523d6426a8f5e801300b47b0800900ee3d6426a80fc801301ac00080ad000e3d5c7b080091eb256348d44009800e39ec02480ab00e21bfc146805d1eb611fc000921b09061684758800901e212345c18014801301747ad81bd12320022016c0ab000e39ec7ab804900ba3d6c0378eb100ea371c047802d1eb224140ab402d851a000424591a907f600b48f28f631eaa16e41508f64811f001c73d8f57009201747ad8f6108fe0ffc03886ff0e0a1ecc3f391bf1eb2106c7af853d09ed01d602e8f5b1eae0ee47b0807507fe107c2148f5907ba3d7a03ac06f1d62001c73d8075020e042c9998ee680eb01bc75880e11e92410478f80b301563d5c7b081a900ba3d6c0038e7b000201d47a28875053607c47aa8f6511ee461c2d78751011e023429b8e39039901d60378eb101c23d241468f571ec2001c73d809101c63d941508f55038221347ac80f3016a01d47af40f3800e39ec0c0809a81c701747ad8f6108fe001c73d80b10b5e06f429b8ee702f21fe2070c00105260a3c14a8f551e8a3d94048918680df3d5c0038e7b1ec248640378dc701f6393499580071cf6042402e8f5b08fe0ffc20f81b51eb101be82c870521921d3c055828d000e39ec7ab80491ec206a4000806b00e201bc48283ff091612cc29b81d1071a0ae48f58f4881b7001c73d805d1eb63ac4084932b0126393204dc2691c99024e23088b0808b016c20880e521720112036c0071cf6060409e405d800e39ec0c9805d1e0201b47268181027a56040368e4d00ba3c040038e7b030204f404d819280db01747808f57000e39ec00080931eba03b406d80d508e63d8403681a90a7e07340bb81791b62029c7738dc7003a40bc0b886ff0a0a052a06dc05d1e02024c7ae80ed00023d840d4853f00da07340bb80a700421134003925680db3d5c0c9874f0e0640bc6e380db00da3d6206dcf570e9e1c0c8178dc721ba3d8402e8f010326001c40980790071024e02e8f010326560404d405d8326000408a81931eba01747ac80db209d01767ab805d1b8e40bc37f87b30e0603a402d820501c23ac408e81b91dce021c04981af1ec1024e23b809300021edc14680f301b103860328f5700ba371c81786ff217e027618c8f6080cb001c73d81070212027202ec065000e064c73d805d1dce05fc09e89eb024501760428193000e39ec08e8eb102123d840d9805d120e0a340bd8f5912c6138c86380dd01c2371c7a480759a9e3d8a02ec193023a3ac47b081b3000e39ec084805d010a3d5c02480011eba038c0e584791eb2123c8278dbd07fe108c210828d217201d20e5c40108ee) (ReplayFast.packedGroup 6 0x91452c408f80c615ec276863700462b0c290861d0d3a21245c08f0b1529018e276806315862b6430a86b10135018e276867f0d2e212442788470ef21e2440f881b0df2018c04780c7004602d435d851b0a4619143238497094614e456688e5113a2b2c51c9429024e24f42b6820d097e0a3c21b88370b563b7428b87c90f9a2a4c0a690ef0e420b446ee836d05220baa05ac4ed00c6023c80280b4818f13b4031808f159a18a456540b5a2461ac4566408f8cfe1a5c42786f90c3a148424e82af0562189c011808f071a448c067928d0dd1023e29088490c3a2e040478ae3155e1c2c54f408f909e1be415788490c5235b445c80b480c713b433f808f0d2e213c37c82af0c4e148430e868f00c61b5406783830dd2490a047c67f10d6023a057c0e9019d023e2768697109220345648acd0046489c52840238046017c5384023804629dc344808f138e1eb40158a67095617145358de724de29ca047c02314ee023c2ef85d9259629cc523837707062984000c32712e608ac000408f811e29a40118a770bbe299c24d85d901ca03c41b180af06f225cc1be837b14e6299c523868914d6379c1f085bb1ede0d546e89006815f291c30e8a65015e031a078ca69004629dc04780e50bbe299c2ec8a730c3a3bfc3138a6b0d06050c40c8835018e0abc53290ad14dd03962ec8a73148e08ac53080e506f24b2a072c5d90bbe299c30e8a65018e20d440c822d14e629d44458a6a811f29a40118a770bbe299c523861d011e2994063883b0f4e516c87c408f804629dc2ca93a5004629dc2ec85df05ee26047468a4714e62984115859514d21b5c34480e514ea023c314856d09fa136c53740e5804629dc52385d914e6177c53382f71302298411585950b261b5c344815b011e13f42558ebd113d023e5318a67082612ac18e8829145e29b40b981551b463ba42088eec80f71b6c9a94079897e144c92b93dd261d01de2ed879c80df17645a6405f808629dc03c806f00bd01d635e925d0f4e12541ca81c313c5017e0218a770dae1a245378077252629bc0218a770dae1a2430d867709da017c0bb84ff14d217145338a6b0a42194403a8ed90a4e2854536407587aa148430d88011006201440687d10f7e1be42c884710e26106202fc04314ee186c33b80e514de28bc0f28a65028e13b425089db1ac210546ae4043808601e403d40438d2a010c09b861b1f763b3c5398627148e19f49da805f16cd010e0218a6880db13c4158911d0a4e12e424b84a305922822021ca770c3629940368a73008619f4537849d00ea517a036c08f14de14840788a6d00da1ad4688852914c501b630d838100d903c60478a6f093a29dc1588a6a811f3d4c047406f808629cc53494a114ce1ffc5368e950d6619dc5328d41148d010e2b386d914d2010c53b808f0cfa0f443118211206e005a021c0f114ce1b6444486890a021ab4193806f008612a449b40f194ca29a430f8d45101a20cc063c49b00ea193a03cc587018e29a2037ca7500de15a44448a69275a189c4a98b7914cd01de65f853700de29d41b5862314c61ad429b8a650dae19dc30d88090f3e40dc03b406f94de1a4433b86b10c2e03c43138ecf00f22994404883300dd03c65378cbf14de185c3588677101220cc1578a6881d30cc4097408f94ee01ee03d8627011e29d42b486171c321a64424884f103e1be42328a6880f729d430b86b100f6170c53540e1a12e04da063c0e1018e29c2070ca71148e03a44c08a6101c2299c1ea8a6305ae1a2430f867714d61a1c0788a6f296213f42658a75096e2a2a078ca6714c61ad436d861f0cee148437540e1911203845bc8a6e81c31b6c8488a730ace1a2429084db0c4e1b3c1b180e081d329c430f8a77026e009410893b514e63eec53a8569011e40b2063c0c701c71a44a0e40c786ee1b6c530813714ee3bfc523862701c60f5453384ff212229cc2b384db018e29ba072c4ff14cd038e1bb8eff0c4e187c36d80e314e6424418f8a671e3a29d2071c5d124d64e4a070ca6314761e0c3328a4681bb20c4a3e4023804605dc6038a6b0cfe29a430e888514de50fc34b80b5109e01d47eb402394d619fc534861d017219d451785250046036c537943f093a0ac434b8a6d10924f7492b92d1026a4e5c53140db939613ec02a811a804729a4517852514d619fc30e86950cea299c24d894109e62124427802325a21be43138a630c9e0adc03a8a651d9e14ba05ac52108b102ce34487ac815b3e9457b40a985ba1c72053d1750da1028687f9469023d0276310925080fb15d403e8221044646dc225803481371484a1c405380a6045c0c68134812708ac003408f8cfe29aa03dc0cf0d2201e6534852124fe29ba03bc14726e2291a03ac2bf148d01be53489ad148d01b6a1c8a7680cb0f8c2b785a880c30294143405d85ee08b2026c61b057e1cf4a31865b08d901261c18322808b08449b140418c36085c235865d26c500ee31482bf1c8100e615f8416805b076c009d27f056a3962005d4a705ce51da004cdc504123edc709824d1e85001e7ab800107fe001c73d80091b8e00ec001805d1eb6065403b8f5c8003002c7ae800300024a9a005c05d1eb63d5c1dc80091b8e03a4207845716621eba004c1930006000403040038026002c0048f01000606e402e8f5b000247c408e801d0242))))) (q (q (q (ReplayFast.packedGroup 6 0xd84030415586c216c20a5c1ab1c7505260df89ae828f02441304143809e3c6a09ec033079d04e66a187fc825b148496740198af20062091c5d90b3504865a4801481671764059411f975e047c10880b90029047e5b98baf174e01a408f861d169d047e5d385210a3a2ea40098baa823b17642cd85d9056618942bb4115893a3fda085ceb302e104265ea8c66820f187437c87d5102225dc1ea8565035903f63118b3c81f71b5c92f407d80fa08b207bd26327f6495a079ca19239d03461088016806f0cc401b40cd9d161a9c74d409f87aa187c10b93bb030501e670f822c805b1764a474013805a2bbc009402d805a01e433884d080f349240098c0b0db211ec347842c805b00b436c8ee5002600b42b9868f055900b679e8013256600b4924809f181a04d402784bf00f210c204fd249005a004c60584bf00f3004c36c847b07b21a3c0668513037e0eac3c688ca805b1b64009847b256618fc59f9201270a01e41f5895725fa2c7407b802d1e7a1a3c25f809f1bdd01e69e3920d136900b607f8103278d004e92b802d29ce4f1c79e8079002613ec51589b480271b64068801300f200b49e3831b240205ac0588e1a81a3033400986010db239ac93f86d30cd2144c9398d9e802701e401693c701a249fc246801281a34f1c33488cb0a21004e009864124fd01e601693c7019a1b6403c866901a214442898489031e22a4a7580f3053e12ba079c02d278e19a428884890db21b2c751891280f300b4009927f097e1444289818f08d217f48c4402da4021b6492b80790312144c28a86691e6600b203cd26305d219a428889a524ae0aac3ff9139019a155419584fb00f21ce46e780f181722b02066c70b0db20d7492f80f3019a03ec28880f101aa1224224849102de4f1c369802f003a1d7c1d094cd1d660a02078c6d9019a48041ae837101f90336900892701e6058c078837b0e1626040838d65019a1ffc1964107888e31ea07ec6d90e1603cc07d851106ba113c018816f11f6030444888e3190503ee33484c71ee21b42079c6d90a2614540a784c50922037c22740f18db222dc7d08d6481cb1cf45e740e19a62085c5e740df86ba0dc2063c5ed0cf22b9405684b91ed901b610b8a5e800713b427d84ff000601b456791af00c6008c576861d1db220042908b81154219e456d80c715ee1b2445f8ae4818f187429086790d6244ba05ac437029a2c22047c679004501b600184ff09f62bb40368521159d01b600184ff09da13ec576806302ee2b6c2938ae500462854550806d15ee185435a8679249210dc4da814d1da21af44118791127a377457a836310d61a3c57988a30da901b635a8679249210dc4da814d097e17b4567861d0a42253442c883d22921af487387d50efe13446ee876f02520a6406f915305e1018e00184ff09f62bb42768a4527ca018c579806d097e26d4924814d086e023c57b862320c246bc5588ed32339023e30d86770d623cd4313862915ea1a3c95686d516222ac2036c00309fe2b9400184ff09f62bb456d852700c62bcc30d867709da1acc9f291af225d018e00184ff09f62bb456d84ed00c62b943598527004619e44218ace80c701e425f800309fe13ec9f28fd9045a2bd457b861500c62a842888437127a208c768802280c708b457b86150d62495c09493e500c62a34a28802280c712fc9f28a4515da008c16e856d0c2a18a433c87610e8a09440c28dbb1561000e27d84ed00062b4c33f8db91092211c0318aeb226615b47428023086e13ec4818ac7153210f46b68add1dba28fa031c4ed09f6000c0318ae72266186c5698db9108e1e0442786f90cfe22cc45783d30422008c1398a991b020dac070863b056e2a145638aab02ee480c37b91250c9e0b3c24f813906d218bc855406389da13ec27f800315a636e44248779017218842ba80770422056c2ba80fb00460cc421d80fd01e22a12001c4ff09da018c0478023016a031c07286210aea165c0ad84210d3a21243bc80f301f60cc407e80f1000610ec54040038046000c21d867f0d3a214c3d388490fda008c53d8a49057e4dc49969235038e08a420b81c302521974518806d0e323cac56240fd804643dc21d82eb14f20b3434888b481f7008c87b809d0876260453c409d8db60272079c02321ee2a74078843b151103c684b8331094d039634e88490ef2008c87b9141153610ec1b58a86818f02d4011808f00c613b434e8849109e1be407284ed0d3a21244288807018d03963bc90f7101a186c95180e5153902d6276869d042221244288807016a031e05c8ad5004613b433a8ac910fa005c2908717117e2e048dd81c315be0f0454d40b58422008c10b861b00c6023c27680b5018e2b5c54e86b529b22b2a063c4ed00c6023c05a802304e6292a05ac61b109e1be407080c701ca159c05a40e59b020adc5058aca818f360415b8a0b154902d601188530f4e186c6c08153056e19c416684170d722ce204dc61d198d023e0318077011e15ec27686370d1e02d404d8588816b018c05a8363047102d6011861b0d1e018c2bd86370b12089c276808f0cfe1a5c423878110921fb4a2580c7016a08e2063c023026e057453f8a7b0a520d84290848514f102d634780230af60c442d28b271fc610dc80d8a548137089c011867f0d2e211c3c0823906c6512c5438fbb155a) (ReplayFast.packedGroup 6 0x10c0688cc50172084430a8b4f287d034609786b100be010c068800119be18540b7802281a3017c09780db11b21ac4021818901a2060a0c4c0db0db204bc358805f008613b44159037019e184c59f88bd0b863cbc4f0819283072d3c44b88bc825f017c2ff8cd515e2000406dc0b90db23b9406d405f80be0e0457186b3008604bc33f8e6f159904be02f8a7507022b8c3598043046a33c202fc04309da185c26981291276017a08ec691025e507419840438306004c0c4811d0a3a13b435d80428327243c4ff4043959a15a4269812900860c3c033418f99be00520c4c11d0a3a28d408e851d09da060c0c4818f0172134c1088129004610ec178877f10a61a6433f867d189a26fc4e18b8e831f047428e8ac8823b04741178ae325421a64424867509da211c574880d273a012c2b4881f00be229c562890305aa117c7c1411d95be08bc34c88490ef213b405c821109a604a408e41898312063c0c98b530a3a2d120c9c5250a3e33a20c7c18909da19fc00b821109a604a443492230d310626009818389da498c0c18add0a3a2b1a0c2c7871531060e29084f1158505e615f8aac82eb16e49d64171855227d20adc9b30e72293a083c1bb135103f6345908e813714846a4408f8cee464a02ec05d153203c444a815a80bb023c02e8a9f0c2a1ba404d8a330a4603c436b86890dd600044e38a9b00ce017454f809b1466148c07e405d81e201746ec800300ba1e740838a9a80bb2a4c07881711536177c00084a10a6e12ac02e86a71ad205e202ec0f102e22a6c2ef805d02e905e604d8a330c3a03c40b88a9b0bbe000429b84ab0942176454e85230dae1a243758a951d7a0f846ba41758a6e03c40b88a9b0bbe12ac30e80010942019c2ec8a9d013628cc36b86890d5a14cc547832514f20724115841282e3026c519852301e219dc08385dd153a019c0b88f2502f22c32083ca930002186c33b809b1466148c0788623020e20f41868f2481fb1f3c011409b81362a7c07e80f08137026c0ba8a9c813703c404d8a9b275a189c30a80f10bb21ac429b81830002128454984ab0a4207f20c1c9c701e1026e549856901e21b5c848809b000105d60ba8a97152a149c25c850b152505d60ba8a9482ff000c4a2417ba796113a0bac17501e2271c2f0800082eb2a6c5498499000205c6001926282b319d424e81150ca6517a088c681126503c6550811100262a5c33a8a950cfe1a6442580f0823719d44dd80b920e64e62088ca9502222a6c0118157154202e41088a9908aa21243f6877905e20bac094865d210e2a4c54b845b29b104465508a950cfe008c08d8a991eea055c088813715260cac4904111952a11544248893111e044454b9087025205d42ea41578006140a088c2f308aa21243f687792036149c91d85b5097213a450483bd21620444396873702b20bc4169821b0dcd046e33f867502361a620a8c51d1af5046e4258013152e03c64dd8a928077185401d40398236134a004c61b07aa1952000c02302a200540008ac100d200240ab800101e100260008ac115f6019c0048abf0c42000456081710d8a1b6c36c8aa300722ae20b8c001158205c43bf885312c21a620b8d0f706b22a4207dd07310962574175400180122afc19c80fb00122afc7988abd05e6000403340fb94fa2a8c011867900122afc034862300ce0afc07d8ab30c3a04548c48ab881f703ec0a8c61d156503ee1b08a3700ce002455f8aa3057e008c1b58a910cf201a40a88ab9002613f4372807480130024015d2e70029002600a800900ce2a8c15f861502e201a42ec8abd0c52191c419883b0ef21e9c011867926e22024015835906c22a4455d8a36805703ec0b8400980ce2a8c15f861502e217b40158abd0ada18a43238833106a1de440f88190bee51f41288a7d0d1a008c119801506c618942cf8009042243dc17586ab152100263128fb9054619b42cc800880570054015817082f3085c0114175842e019a0b8cac100d205c430a899282e305c43028ab682e3004c55c8521156505be57d8b4e82d7187c290846a82c7203410b858e825b168c2eb918f047a247ca7e4113822623e40ad411380261474480815a81d70e1c9bd409b8b4e4eb2033c067012e2944290851d14ae1ffc52a40978136000c04b80130a05026e931809780ce295428e8a5080cf03ac276809b14b2294430f802300ce025c52f40eb81d6019e36b809b14b2294430f802300ce296c8488a4f07aa284452e86230a52041c7688a4a81d7026c52c8a510c3e008c52f87950422009419894951ad635bc00185ea8137044c52980eb14be19fc04d89cb02521a6442480b90ef2084408ec2f10045044e04d80eb14be19d45298a4f1282212c0098a5513762942075c1630137026c5a4809b14ae28b45298113138e293c25080230cf20fcc52a80eb061a2972075c09b138e293c52b84a1004619e452980eb0d6217848858a5b149a172408e41138c3a2942075c09b138e293c52b84ef14a5026e7b98a5f0046295c05c821101362942033ca530b42019c27e84ff0e5d019e0b185670d06187c33b887f14ae14847cb926314aa1acc25c85271c8e0fc408a812d25ba3bdc601806707ae03ac14a87f303e6447408981a30871058e441815b8d1213f400840598d7e01646ca415784222d3a03ed28b00f90196341806480c3)) (q (ReplayFast.packedGroup 6 0x1fcc0908013140104860178087011627b425c817e813700bc50989430136280409287f50f2204843eb898e824300bc09089651286284c04d8a010a361acc33c81250fe6216c1b58d0c824b021c88e89ec813700bc09089650136260c4c7409b805e250c33c8a130d6a026c3eb4121805e250c0178a13024214844eb4121805e19e40908a290d62275c30c9120824300bc090898f059e009c3648a1d14021acc29481910d0a186c6019051096e3b4a090c02f0282269c33c80870d6a0d94511809b93ae439c04d402f8282052c04580850112062c090816902f6395c43392cb275a45347bf8149005e0494301826282f74f2c090818b02f61e6c34492cb029227da0bdc1690242494c9d641698242062c0b48689279611444fb825f02f60d1c3cd417b85ea009c46a9271165d05a60c580850116022472b886706924b2a090c18b06c2021c042817b02d21b24433819b26da38fca328e431c7a498c20084ff024105ee0c5836102f506c6099860c82f712fc04280890d121b5c32f8371041638b40bd86d107560f341808e528317062c4da86d703160d84043808b011240dc1b8827108a23bba0d7ca2504be0b941a88385034906364b487d71239062e36b818b031a0d8476d86c504e206b40d784d124ae130422941af8956022c0448f091f1e118c2a289c9093626c20d6c4ff09a5052e27e808311e905060a58141035713f400541418282285c0a54141828223ac231852513ad05060a58141296228a20a0c943028206b450e9259104e1e443eb81aa835b3fbc0a541ab86ee263a0a0c9430296021c0458013140227b425c8141131e1f5c3c787f302ff143c28e89d68283050407189648283052c1a2814082ab1f5c4a141518a46148446b414b9166418423185211141051e4cc8013133903d60ae8061162a04dc34a83612866510c05ac66d098612fc26080fd12be055401a406181ea018409b80b509e22aaa05ac13700c202d40a385211555051e09b8061154902d609b8061187e21240a38ca3016a31ac5fd861b1701051e09b8061187e2aac0a580b582ba04dc58a814710921fb407a8061155248ec05a901a8297187c07a869529b21ad407840f580c204dc553406181ea2a0407a813702ba2c540a5814706b650cc5428a7f02ba2c5407e825f0c4619fc03040f58296057407a8137162a051c0118ac70c3e3f8c5e3861f0d66054207ac15d026e052c1ad9433162a03d412f817e81eb06ac561814b02ba05340d58681026e2c540a384552476214c3d380f5182d06ae340813702ba2c540a5814706b650cc07e862304be01820bfc35b06a605fc338898482ff0d6c1a982e302fd051e1ad9433028d018630f849d28be0adc030817e82971a5407881ab15021ad40a5861f0d023fcc0d5814b0c3e008c7f18bbc8357052c30f81ab0d6a53640118273226506ae34a80f0829706ac5618a932752211c3c088490ace19f458a85ed02ba05dc0a5827317b9052e3c4867506ca4084484876309d63e4412a84b90e76052a0d5cac315262c5433f869910a61e9c423878110921e242f68a7f030f40843b18da7105d03d658a815d030e097c311835b1b020bd40a98e31056e03d405282e50dee06941b194b2828f1bb478b8169028e335c1a941a9960e005a0cac0230f0e01720c2c185004505be11280fd8066188c2c1816e8123024407e41938c460894101816f84ba03f209acd650d8504b69ed822481fb182c4e7860e814f0bac01140a1806a50cc09a400f9f7a008a005d0430b0a065436f84cb0cd21aa4096800b01fa12ac0d481aa8017029c00584cb09a604cc1af92eb128a421436f8193266e096c053800b0996134c099835f25d6251484286df03264cdc81a84c10cd2003c050806702de09ac5f584dc832b065400540a78996029c00586df0cd21aa42ca9034814f002c36f8eb3206a09f413b80a6835700540ba813e834338247bd824b1f61029e36f800b099619a41af903524c617d41d88fa3283a3dfa005c00b014e014401c40a78016029c4e381a0814f230c005812d0dbe000405381a190ba134a053c06f07f23aa2005d04325960e7400786df210a1a2405380671bb24eb41f7941d001613740a1c4d3009e00e2005cec90b72002a096c82b025a1ffc36f855f03ae18d2096c82b2086050c84286df248e26d475d855f073e0ea41d38559099619a4336867109821aa4503834f074a179425780d7091a04b20a1c6df0abe271c26981dd20860ea484286df001e0684a508067028607b45ac885d048213746e29515248d06868bf855e8307276475b828282df45ec89c910129ae066a007c067210a003c36f868b0d52008c0b780df0bba2ad40c192e31501060e62c809f19e105be00786df0d161aa42ec8ad4801f42140b7800f138e05ba007c3ff00462a0456b800f15a905be8428ab503562a04115897302de25ec0c1416fa10a2a040d5822b078625cc55a816f132206847408e83081a39f20d5cab5184a421462b8cef013e245c68d41a99322134a0d1c57b0b7240ec30441958dbe189481a41938e6232e2007c22b059e1a142b3821708da202c40a8781102e1d9417d82ff0b5616b412781b1054218bc160800e8313188c81a41839d86104a0b7ceb91b9210442058f66825f1cc475b83ac81b71bbc1fa40d198121b4202fc67710e1010e09786b100be) (q (ReplayFast.packedGroup 6 0x1a3c348812f000e0eb415b86890cf6021c3698627015a04dc0588023016e01e42f8861d18a101e603c85f10c2a10ec69f8093842208b203cc0931d4a01e45e940b79a722f441158c6481631a4434786db025e021c1d786910d1e1a2400380ad026e070c8bf92e70bc63d4462f85b518a902b657a8b0f0212149c62d80931789021e9738086812f199c07740878d121a3c2f18fe6810b0ddc36980b100f5020e036808501062bdc0368aed159e148430c8023018e2b6a036c083002602b45728acf010e2914292806d15621b8457b88c7215a2bcc2b4809700062b6c25c81df15ea18a47c08547289e03c204bc00107aa388c4a48e88810f021c0368fef1561021e0368ab1159e2bcc04383d51582000c41540878026025c094808315ee01b455881dd06be2b3c30c94a5015a021c0cd809508de1f4c839938d0329021e0418af315ee053404387ef101e261a043c08315ca2b3c0438af6812f2bcc0368ab106be07740cc814d29b60254567809715b6004c0418af7159e186457294a5015a12e4237924b2051025e1ea89cb1581021e9728ada810702dc1088023012e017416892ff010e2bcc3108acf01061874011809700ba1ad43d540b7810e08b45794097810e2bcc036809d1561021e0368ab10db611ec0118097151a0b3c043409780da2ac40118fbb212e2bd402e82d126ce297a043caf526ce025a041c06d156214942908a45063a2bb2036c0b715e601b457b80870046529404180ad1e6a189c31486d914422bd205bc62500da2bdc30a808715ca1acc0118679159e52940568d4910122074419893d15ea025c15f8fad12b22b02036ca5f010e5294011867915ca1acc567861d101220cc35e87a700da03c415f90f90c8e0d8c2c5406d810e52945678023016e2bcc30f806d0ef502de04394a5159e008c045c22d0422022630e877a810f004c042c15724c5020e5798af70c2e2b3c576852115ee2b6c0ab9263018d00be43480be805300a401780831092022c34c867f010a021c044836b12ea23f44ef8127125d00a60428621005e020c42486990cfa06442bd92f7005e020c424869912c202140178083109200a434c867d032218dc33f879f016e39dc1b190f911f902de017808310921a7427a86990cfe2772045c083109202da041c08501160dac04180b7805e044434c408b81061e2401786990cfe24bc3eb89748107008c04587890fae00bc3bc8085010625bc05b82eb274e0b344a3918d023615d405c91c70442279c3488672816f1e243eb808b005e084405c811b042e23c2045c0850ef200bc1ac86230106022c36486c5002e08449ee82eb059a28940b68f210d8e26aa045c02910a61e9c3bc8085011608440a98671059a4af2045c0850ef200bc03e87ed05d6198433186590d6e021c04589cd029627c203ec22d04220bac166807d067502160a388490fda05443e88121024a05044e8861f0116021474f89b707aa02da0a8c14113a2021c04584b7097e27e40a5c51d0a1d04860a0802f00520e340678a0f02961a7442487430f121fb43ec89e911ce260c0904141824a00bc0a092588297010c01741419042212c0a04125824a06440a388490f1200bc044814b1aa204820a5c1250322051c42487d1005e02246a8893f06b246245078f8513a104960a38849103e1e240178029071a033c34881251436046c1c184e111c904963c4802f00520e3406780830296049416e927b0f82501c36083d882971e240178029071a033c1c1812482931ac443b4111829200ba014c02f022200a40a4c6810cfe2542014c02f00521a62088c02f005204440a08fbb0d3219f40c84127842e41f208dc9390fae25fa014c849022200bc08d813700521b6c49f905e8053207c044812711ca0644313802882370444424811b0c361e2440f92590292008c01787d71fc623c20a4c02f212e29d47f1890a824329d43eb898a82372124973881f0f1224e43eb897f212e286c2be88e482230484088811a82430524469802f13461ac430a89970086170c708812082230dac088411b823621243c4818c8293046c424881f0f120d84088802f0106063416e836b297a268c5a3825b24b206444cf88c924f5046e01786990cfe265a088c91d129600bc0678149133e04443c5818d132a01f408d8998829300bc4a58681019e021c045815d0d32265442487890fda063436489990a3a143c25c8996828f00bc0a0c0430d39048628f8146805f2314017808b02421b5c0a4814111ba238446688db0a36406c23187f50f221f5c92a88ce8283048445581410292231436b808b0a3e118c0a5899d132e406c3fa879124aa06320a5c51f08c6052446280230dae021c045816913ba12e428787f50f221f5c92a8a988293052c4624125824a0172090c121118a00bc0a086d7029205544b4835902a105560aa8149118a05a63ec81c70e8e1e9449241558242231401788cf00261b5c1ac88e102a31b140a88462824300bc43d81210293004c459412182421f643a090e7024b1f5c01141218282226204dc677236500be04d8013005e275c092809b0106022c0428a01024214743f887d510460554514802704be03f450e81490c3e029423783d5137213ec4a24155805e05dc613809b24b2300450e414982421fac01789d70a3a1acc04280891a9a3522092c02f131e00bc04d81550f1e) (ReplayFast.packedGroup 6 0xb344be84d0817f2fb45b789ad17d1026e34c869d0cf619fc33e8043013603446128c2301c602fa068c6990d3a026c021867f0cb219ec06886d901ba3eec59d83630706038c6538c8b177e0dc487c86fd04a5038e59d83eb002618dc50f8139062227da06ec09b0d323cbc0688013045e19f433f86750172084407d89bb19dd034634c869d0cfa19fc0688b371a31034604d869d198a02fe34e804300ee50c204dc09b0d3219fc34e80430cfa309431b92b3287d026e34e8043017e14a430d8fe30d3a010c05f8637263a15ec34c867f0cb2194c5c98e1d1b3e094404d850d05d9026e27687770efe439c04d91b106c639dc269926309962d5417e40bf8c361a6433e867f1fc62f0205dc223017102ce27a9472813f2d3c329865d21c500a601486e2813b00a405d40898aa609f203dcfcb19c23f4a03ac61d0cf214841c540699d1a060a030c0dd1bf901260df92ca808f002456f80b30356245436b868900220ffc6f38ebf155222b45688a5515c20afc1f080471432034477283df02e63c9402484fd147a004401186791e323bec0be8d231589012634486d7035600441ff8de71d7e2aa45708ad107c2011c50c88ad01a213b407989e2808f004452a82bf0dae0ffc02384ed0a963e7c6ea4047850a3eaa004c02300220024554898115062b1404f8a548013008c00482bf14a900260088ac50012085c52a4041857e2dda015c94f00f500460268023008200ac008804700c202e4108804900d2334c65e861d0a422d3a024c62506b202e41108075004e033c348940704b2256411f804880eb02e4108843b0112313c62e8c41170a187403a408986b20cc42fc4061804600ac023804d0ece01840348c9d19a6047c65e82bf0a69018605c821100c2022204bd3a71871022634c8849109e1de437c90f7153231b45ca89ad1901018643581f4808f008c11786d9008e018477280b9042208bc044928b1255022634c88490ef243dc5958c931ada3202030cc7905a21a64424877915f60baa023c6251b09004602680410056008c00a804700220d6436c8371015d0046030825706c21b641b880cf167e004497580eb0ac5004636c836106e2033c021822f03860044094808906c64dea008c3611b420042044cd73126a31b2031c0c3018a30ca030c9f300c2324467a861d00222d2c0d4401189f61b6476d80cf0d220042030c3591a0a22a40674047809a00ac011876700c232b4692806319ea4fdc30e80892902031ca1c82bf008d022630e836b18be0564712843a80c7349476b8d0f19ea1874a6c4061802a013401580230c3601840318089012e0dac49d812912f2095c05a84d0812f025ca7d80432929025e074806081130054030806329a20dac02180890d3a21244068cd08113008c8a0821b00c20224021869d1092207ca68852106b2501c12884810e91022630d8023045e2a6434c835906d6501c42491411a525134128881f011e086c2b492a10bf6117c24040638c36008c7f18bc70046186c7f186b5008e27bca4a404789e22eea015c023009a00ac078822f05a21a64424877905d60844012402b804601341bb876d1616011c4c081370056303c031892b1a5d018e11780430d2e212409b892b16b635b467a4047809a2c2c023941d0cd636ec031808920ba01ea044c691026e1a3c15b8265012e04246968c5f173634ba031c66b1b761dc434783770db60672023d41d06ee038c09b8b0b0db619ac333868f1b76010c12880471a5e36cc69640478ac203ba020c04d19b601040238c95283a19a400184ca808f01340118cdb00c6011c001882b0ed5018e026802319b6340c023c2d1008e509469b861520a204a400184d2808f011c6988b0b1dc652c468180e4808f08b404e8c951406044410880888083013466d8a03004632cc0238bcf00c6084405f80411a6224ac6958cfb011226b464a883301c31de403e40bf80c6280c08884e7000631d40c94063979e188c1168d310082018c089404180821cf457a85291dc5011e0268cdb004634dc0238d3101c232cc5e782bf1bee4b8c9138629102a1e9c3b2877f26e243e40d380be81c301340118cdb008e0382031c3610ed5011e0148d370c2a509465989fd14061d9c2c3886b15ea044435e8859170e1dfc1288063103a325449e8359280e318c16793a70076514497a804703e2087c08783bf0ead018e3b3886b15ea34dc5018111170e094430a94250c521894168877b17024144108883300c6045467d40638252018c267411586c24624141864b1a550446312811106c2044e8c48d02822324ac5b44109979a3a945e54075857e0562026cab7004601344e381e6809b13fc00586d72122271c0268a55057e32bc656936705a20b3c084404d89fe410c005833d09fe01340058ba30cf22e5435a8bb3022a2f1c0898074809b13fc00586d72122271c0888d2d195e085c0269463273a34cc76d8b4116b9044627f800b0222271c56f4111a6ce4e5416882cf28c6042663683df1881031e692811519e902fe12790f703f20a741b9875d046d02de832917b06ba4f8417b86c3051502260448cfa81631b6c163819c815b469436940878d221a2419640798d121a4419680790db60eb41d780ff0db61b4c4da8793055236f203cc6db0d1e1a4409783af0d1201e48bf80870bc63d440368137150d021e85680798db6)))) (q (q (ReplayFast.packedGroup 6 0x2d4a21802d00020d84041809b1092037c1988e2b1bd6132c2b88fdf0936103c60b8163176501061ff801080773eb4008402d807600b4023806c8077008c51e801704222b142928112805b00b403a8aa8805b2b740168b171842004425084ef008210fa016c02d15ba28f433c8523038e002400884a1022200ec022843f0aa20afc4008149172a2f245e6808b1765011625084ef177626f415f87a30df25164326403b8942071c29186791dc600ec08a87248077187467d402d808a03840168bc700760024692403b80ea32ac011804d274e084411681231a5200ec693404d80ea32ac3be87790df21e7c87c83631dfe01343138a0d19e500b603a8045001200b46568ba300221b5c070810f291e17646578061027632c2016c04500220ffc004809f021e01d401685a101261794a474093813e0044022811f0a46071c08d867902922b8c04f80e10022011408f81c702361de404993a6823f071c5bb82bf0612305a016c4a1005a2ddc61685331e622682016c1c70a4619e408d814915c200b42948d2e805b01d4016411b8f3e2492070c09f021e01d45f08c4105de31745c28679137a1e7c3bc81490216318403e8c5e808b027c08780750236011408f8be11882317463189bd02ba1e7c0708c5e823f041408d804500ea027c6598c2f1a5626f43cf8779021601f4698411b80ea1d9c04f810f019e509469b8cb31a56185400889db022b13bc68a4045813e043c03a8045196604146204045802201141778c5d18c6071c088c4a109ea12d2022c01100460b3c08881051a6234ac30d81c70942459415b85291b02011457a411195fe2f3a04fc10f1642027c0828b60813f043c5908b0302222c5c03a8b330dae3cc45ae809f06c60d645b2411180ea2ccc5818b2116be00ec5ae8009005a2d6a087c383021e04449658d2a8223043c088857f070604541ef8767029217bc69b411590020044250838306d6045458181c70aa213bc9658d14822b20cc3cf84a1057e4dc432781c70c2a2d7a088c07507be32ca087c0750cea026c424836b021e045459a81491961043e33a8075013621241b58359004604446948b47021e042c17e41158086004404d8851100e212433a84a1022a1aeca3682fc822b05242a881c716bd04460a48d2880eb01d406f410f9a4e0374692410b842e3a9a03ac00b09fa2b740118689275a50743138f2500ea2b12082c017042210ec0114037806e495a077c35905ba1a445919406814b124c8d340a3814602942f782dd06fe289471381650b8d02ee05d86910172037411085e913ce15dc47440df801a020a04fc68521f2420c83d4079887601e404f408d86b600ac2f68177001a1a5431180270d92097c294808d1c360a2496185e30652139c7c48e5f000e0a5c0fb910f1bd601440c9408d86b6023405180a5035e05940b081a4817f008c54c8fd11701025e424884f108e1de437c8781001e025c05f80ef0c3a2f7460e8ec716e9025e4248779109619d408889bb012d02c64778808812b0dac59f801300c60862044c6751012027c5f84085934243dc6af402b801a033a012c84f0df221243bc8e29274e009415b821102cd009600b939916490056344941d001613fc9d680151302192434492cb073e41bc0058d89004a359c249914d04860cdc952839b0db61794362859502b500969d6914d002a52d40628640802b06ec36d8f95275a2604965863d07364a941cf802520de181c2e680f9020216e439c8014804b3a8406c400da5ce26040128085011200ac02181c3026e003436d86d10d1e1a744248851103e201c04a8d2519fa34eca2b8d38812b1c5c564402b810a26042a6802a811317cc015408580561b6c0c483770056260401280430d3a212409b835f001a1a5436d8eeb010a055c63b87791dae04140948213030902160128981026e003404a80851092331434e40859caa1f44011808519922e02042ca99192232646088c84804b00ac49389810056229441586950162003436d81dd010a4be4044802481630df460740ad802e08443bc8675101224b487b8772805752d44c0802b001a04dc5a58c77015900ae006941d0cd63c0c6dd801704ca00ac08540ad9dae23fa006c6db01be003203cc61d18a50036378802300f24b9c4c0813711de004c08d86690cf61a3c02186971092003400b8b630422047c921400d903e1e2436d81150a2210dc0878ddd06c602b40588ef9241a003208dc02300f2260409b92e700261b6c36892ad06c6189c08d879324020d8c09b807925ce004c6b181d91ffa04a491e8a991876321434084070d31046e00b8b630236084408fc43b18d1046e47786750d7a1e446bd8ddd18750456289814f0a2a1314248844e80f30ddc1ab807925bd044e30e809e82234e9c87b8c36821f325c49e8c9881df03bc5b84109983a187424e8b7d28da4b9c60240f38d66474a077ce1717b503ae1c492ca81cb13048c240dd81ba15cc34982dd0ce64d3c46482210475038e39c857119fd0376011809b10921de405c821121ee0374071928b20ea26344b888d1008624c2071c0b904420844011809b10921de407240dd81720844011809b10921de406e928b016a038a06ec86b06c202e41108023013621243bc821121ee213c37c8d5f01ba039646480e38ae61a4c068867281bb25ac4b88ea109360adc32740d18ce2) (ReplayFast.packedGroup 6 0x12fc260866d0c46024405a4011802200ee01d8b148023010400b80110136212c0148675130601161ba8008802313440948011008a026c4248779101a212c014805917ee29d4a54804b00010166014861f0cea085c3c38c4b173a2e4ca6c8987013e0612008c4d10082005c1b086231c62004404d88490ef204a40ca404b9d3e153c0c240458052187c021888c808300a430f809b10922034108858d0cc21de40534029801a05741b08029162a22a407a402980ca026c424880d0ef200a433882cd00b2023c35a86950086186c446881f0cea01042828013012a29d44918c150ad2261c33f883f009612ec25e944307fe01142404095813621243bc92bc811f4af45f6404180b2019401482cd0136212c424861b0cea0024a7d80f3011e025405080e300823222050c09b109219d407080a31829010630d869500ca016433a809b10960024079884929f6023c04a80e304e6342c4e98040812b002404d88470e92008c54c80b319d5016604d884b10920d8430d86750c46462402c800901e6008c0858bb480b30d843118edb00520b8416f866f0ce2026c42786f90b0e04b40b382b71f6a45cc90180590c4e06c2014c09b10921de4425836100ca19d40148095286603a405a86910ce616042c184d1026604c405040e98c36322468080f314ea00243948786812b00a41b080650d2a03848a0821101d20254644827300260104685409580520d84070914104220254074c9d30c4638c2070ca7512520252014c09b109e206c424880d108e0d84032861b0cea1ac42b4939d130e012c07080e317da24a44918c15002619fc004806309722c743798c1d05b20b6c01440e381362124406939d130e012c2b486b1109e206c3bc884700ca19d410a93d701c625b463f8971002619fc03186f3163a0b546438029911618a401440e3813621243bc88470d2a240c3c382730cfe04a467789bf24ae0102070d4330136212433a81490d2a1a440708023108e212433a80e30cfe240a070c84f0df2212440f94d10a0a12fc0709443190e0ffc086904d1279038e4248779109631fc675878701e604a406fd2570011019634a80df015d00a6032802881c32c6433940df8c460d648c4836b01e9018e0608062809b0cc402640cf8a220022063c9b5001102ce2b480a98cfe2552051c67f0972476204fc3d51d32000476a8008811718542f693070116347c68b8ced0136148405888488117185435885ed0d22022c60d8d0919fa321404d800d008619fc8918849194a362c9fb84170f12084415b89b5029a20946ee825106c6330c368408b8c2a1ac42f6808b1532008c69e82d1008619fc921908b0e523322045c6150d6217b4983849d0a42022c04f88630012536464d87292501027e276804319364a0442d81290fe6421c2b585270011024e1ef849d10da0534a2380091306260498394d916d62532045c6190d62536461a407b801a03a203ad34f0d2203bc1c1895b015100de9a7803701dd01be7e48fc30a123bca030d3ad09fa018436e855e80c313f4a70848d00c21b740dd8101229a23d496b806f170501b609f842f0001018627e806100da040c07f89e280db01840b884fd00160b2a030c4fd113623d2023c51b0ef20612022c1f1005100b602282f7001a1a541978061005a00ac31085752516011c02280010446088446484d120ce04643ce85e90b6e367c13685bd01c50186016800100c200b4022802b008e084458f869d10921de401193490f2a43dc03e8e4e80c313d40118aff150901360008ddf235201ea023c02d00561884945869506c202d48c49442808b02e4016403b82ba530407a402d801a009407a802d02b900960068aad150e003434a80cf0d0200ec01293270d2e1a6c42382510f021d8c1138611065e155a012c03b001a000499386810d2e04140bb80cf011a322c54c8bf509420ac46428025001100ee0068105005b530406740278e720002008c0a305e90026008802d00121b5c7728ade802300ec041802d01be0d843128e35004e033c00883ff12b602ea01dc03b0106037c01380cf01362124406801114ea30aca548c168077020c06f8027019e026c424880d002200ec6568cb12952328201dc083002200b406f8027019e026c424880d007634bc4fd8cf90e36351469480411a6500ee0418027005a004406f80cf0136213c40d8615007627cc687888b1a5a010469280b3057e2f22020cb3f163a03a4031403b8c2a020c00880df004e033c04d8849101a3f8ca548bb2804f020c01d8041004e2e1457f8b76804f020c020803b01be011c62092b510921de4041802d004e02e41088044808f020c020803b0172084402386810876099c113822b027230b2023c02d010602e4108862117c203ec41a83612312313c4d68c5c8083020c01d804101ea5304016404180762f2462f8083256a214c3d388470f0221243c4868101be32b42f6804119221bec0c34041805a0234041403b805a037c1b080c90082020c04d88530f4e19d401d8cad17920afc1c883630bde3b5c04a81e7018d00ee0168083013621243bc80270172084401d804581be2ffc87b8c6c8077020c04d88490ef202e41088045057e00ea022cb7721ee2e5201dc0830136213c37c8045182e187401d4045810602e4108809b10921de487b80f08083161c02085eb01be00b41b086230192)) (q (ReplayFast.packedGroup 6 0x3f34012c0291f890066005800f00863a2c27e8071008a3f34013932b003239747878181004a13440cb8049088900960058989004a290a038c00f0016008c36b906f0b9a019c031802720d2353c038406382ea003a021c00f20de003c033804313221a7c26480450bb216fc7318cf6808b379c00740439322009a01bc4fd001d007e4c880de802b2794739400b801e0054021800b09fe4b9c2f24015801e23cc00584ff002a264403f80811a8e007c06284d1138a0ce44864015801e005400584ff006e000482780db00820354022802d009a1342022c00f0016005406a84ff001a275400793cb005900de007800b09fe06ac2554001800200d601b9000800300d46fc80011c0100de80580371c1500560078015001613fc0d584ab001e400c7f6800b09fe0d7c03b8e2b0d4601d447982f91d92081c2834015802a003a016c0450e3e00b40314035805a00d47fc4077801e41bc03ac00f001613fc36f80431dca179202fc6770cf2017c26e8c2280df51dc036406187fa01b202bc061001d0156006875b01bd012e26084ca8087002c0d58415002a01542ee807500161a9c36f868b004e413c1ae8887075e0a9c02b84c9009616f40378df1008501be1ae935b033606fc76480d880af002c36f86a706ba015c025819e80af1b7c00586a70d16177403a80270b7e16cc1ae888709a2036c934804b0ce2032c13b826b00ae083a021c043001101562ee807500161a9c36f80bd01860304062802701b640d402a81348087010c037802d162501d600586a7016d01c67c98f37042e05e2034c3df02390196337866b0b9e124c73f40639dfa405c284901080b3380c2848e0880ab074c5ab404380863f52026c1171b5d012e8e283b2808b383c7028dac80873f742848ef480830034067403b87fe01c2003c3ff000d00062008000806f1014000403588120002017c40b000100b6207800080571044000402988060002012c3e10001006e28287848013144c004401980c2041a00bc61b1e4d004e34689eb0d5100468bd8081132203e40608872800f001c27c400f800e020a006c4bf0011001e007800d002600a400d80670d2a188c1b0903701924624008802d065201a400380b5130a005c05c891b0422088401280190996212409484210ef2061432b8009012e146c04440178bc617040968e1d0d8e0802008c00f06c2006c31191890d2a005c281800f002e004400d800d06c20324015818f00521a5419885e68057188c34a85750175005e04d88490fda1de4348800f06c2006c3119189001a03240098029016a261400b85750172246c33982110076132c4e080d1287a108409e80e517e230a45fc8009086e406c4608c14802f003c00d800d06c21a541988623231200a400885e3198a000c7f24013801e006c1b5808c801f004c00d800f0aea4a2c3118695017600b2009c01b001e4a2c495800f0046006c014802510921de403e80170422003c011802900ce19d400680f701f600243d089bb00262bf43bf8853004b026c622869880272a6463589bd1651003e012809b109e1be4424877900360dac009800d0046019c00880170422003c87b8036804b004c082802300222edc01580168027006c0088013005e009427d801718ea05ba017c01b0c4646241ac80130012008c04d884910961de400b8d4b006900ae10880788053006c3118029002200ac012857b0d1e18dc1a18f8d1cb6162493181a28057006c2bd8693005619c40178b3b0c6e1b6400985d310ca188c0d14035802219d464287731d3100be01582dd005e026c4248029002202fc00d88ed05be19c442786f900ce003401b86b5006a02b201bcc85135a31ba01ac7790cea1ad4404892d130a2d0c3c3402f80560b8416f86710052006c0088b63199226147b5402b8056006c47686230af61a4c33980290d2a285c2618b270982010407e8035002e014402a89cb0bd60132015c01b005215ec3498673013621240088b2709820104004895f19921acc056402981ba00b403b801b806e00bc014802b001a019c34a801b06c2010c36c8eeb00f6004c004802b0136212c42380110cea018c74c8b1d190a341c60d8ced144e02a2021c043001a0044015809b10a61e9c42786f905e61a5469d8cb5140a185415f937128da43e432381a701da18ac316809d0f2e0dcc199808a806f00bc014802b013621240088675006e34ec5b18148806f00bc34a800d0056026c4248013015e004433a8e55169602c2017c045002e084401b8013005d00de01580dd008a005c1088029013621243bc800d0d2a00dc007402f80121acc021802b013621243bc86910d2a19d403d8085005e43dc1a08808808b00a40158045007602e2022d34f12b603ba01dc211013621243bc8c07001d00a6015809b10921de400680670d2a00a406e803b0172084401b80850172084401580dd0086026c425867501e6002407b8a75165a042201dc00d005600a406e8695017200ec01bc22105ba0d6401b834d00e900ee015809b109e1be44248779001a00ec53a8afd18e500ee01d8afd17f6376c602403b98e2376c6354029808614dc015800d00ce004434a8029196e022c65b86150d62329c29b8093194900a601580430052026c42480110cea052457840298136214c3d393710d761514a3640118cea00a401d809b1096004425f80448083) (q (ReplayFast.packedGroup 5 0x264401280348043264403680631af9002e6be806c800f019c0108005005e00e402b802b1b36002c0038db68057005c87f830521e23c5404380d51b56031c02c83cd1e0d001e0018dcd000e00ac01d849300a900ae0158e0a8077012c1fe40079c0e37ec21984d90056001c56b87e5045642fca7b400b9b9a000c01d801700b6021c00587991c16375c015824728ee37044b38e62807300bc00b80050052000c8bd9139009e440401c803f00921c5485994d71f4640da01cc003007100be00b802f00270c1c028400f8026003a030c0eb001d002e00580d280b7002c98c4055a75a003a029d3d9001d0146965800e8093376400740438d52003a01fc6d7001d00f60058aaa8067002c557402b8bba003a014c00b064d0096353800e80430084035800f09fe10d2010c00f0042001400b86a70bbe1774012802f00523e6c9638e97060e00ac7c38f9904620a0402e80531de100ae005806b14320a9411f803300c100a6007800b002e177435086a71e9a2864014806b0ce201ba014c00f002e1a9c2654025804600941248021183e003c00585df00522d443274029801e193431382f10ef21e7ca3090f8804b002c00785dd0bbe008401280290baa1e7c419864f0c9a186c3138ba528c20e42014cb7d16f6186ca4192a2804b002c00b803d03de00943a98755215e1c0403980ab233100960f7803d043e07bc01e821d001e008400b86a70d4a0094265855b001a147428d8bb4804b186c32788330ef219dc9fc925c804300841258066804300140108067001e271c00b8f9b245a07fc7a3828f09fe3de475984e725ae039c15b805b00d63df435086a50bba398c02a827d12ce3da40958e5107fa00fc7bb8461034211cc012852d0de900860028067049a3cfc0148033004100a600785dd002e1a9435084ff099601ac5f589668043003c0358017049a3cfc79186a70d42177411f8e9700da035ca3b4005801e06b40078e9d019a3a440158d8700fe003c0218e871d3a0334748802b1b0e4cac00280291d260fa47408d531aaa00840288e7923ee0262021c00f00163a4474e80cd0056361c0148e9310aa008450c83f48077271c007402f80160c9c00b40279efa09241238e0b23b63eca00bc00f1cd2005a012c03b252a001a00cd043001d005e00c8fdb004e005c012897b1bc9009600c80251fb5005e007801700323f6c34586ad0d8238ac6f2802580563f1200bc00f001600647ed802300863c3c012868b20921abc35680670dba290410b8f3705ee3794015802f002e3f342df93f0804b00640128d7d1f99009600c80251fb5010e005800f00323f6c0f281e10dba1ab434583fb004f) (ReplayFast.packedGroup 4 0xb80030002134a001c069000604a4011805d032a1de43cf8007000a01441b1923d029a0022002c0510046019c02b8004800f01a40ca87790f3e008c02e806700ae0034028800586c643e401e80330a36185494040038002000c00684ca8007002c03090f1000204a4024803f00a20e0c00284c100aa189c052800723f2000c76d830a800700040248355092a1acc0018057045a017c00784dd00462b0c56a816b15a5003e359805711be191496e80471065001e000804900aa029401f806d1db6050a002c0010995000e009800a8003000c02b84ab000e015c00081290b8a0012000c001008a0064ac740078016015c012803f05e645ec832800f003e02044c8807f0022030400e8daf028a0054003859c803318f402a40178052002a000c00b00da0094000400b8016006400184ab0b8a005a005c0370031001e71b815e800b0014003803f0016005c04380210085002e00b80070052002c01f8087000a264401284c9006a1da400d802b00ca036c0168f3f004e019a016cee5025900ae82783e70ce6032c06a80410e660134016401b8606172a005c007000a006c4c8800a8037005c0028007004a00ac1fc9261132200c41e483c700520fec029804101aa006c016402b802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35399 : (runProg 6 (evenMask 217) (s35399,get4 s35399 0) p35399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h98 h102 h106 h107 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R (R Z7810 u52 52) u98 98),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z4643,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5345 u90 90),Z1819,Z1819⟩,⟨Z2757,(R Z6867 u52 52),Z2757,Z2757⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1123 86),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u7 Z1993 7),(R Z5534 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7102,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4160 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1368,(R (R Z4912 u84 84) u107 107),Z1368,Z1368⟩,⟨Z2285,(R Z5734 u102 102),Z2285,Z2285⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z663,Z4400,Z663,Z663⟩,⟨Z1591,(R (R Z5091 u84 84) u102 102),Z1591,Z1591⟩,⟨(R u121 Z2550 121),Z6733,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,(R Z7628 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z897 86),Z4696,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1852,(R (R Z5382 u90 90) u107 107),Z1852,Z1852⟩,⟨(R u126 Z2803 126),Z6890,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z272 u22 22),(R (R (R Z4007 u12 12) u76 76) u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u7 Z1149 7),(R (R Z4824 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),(R Z5600 u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3106,Z7175,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z428 65),(R Z4268 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,Z4958,Z1392,Z1392⟩,⟨(R u62 Z2362 62),(R Z5807 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨Z705,Z4451,Z705,Z705⟩,⟨Z1640,(R (R Z5116 u84 84) u102 102),Z1640,Z1640⟩,⟨Z2613,Z6764,Z2613,Z2613⟩,⟨Z3616,(R (R Z7709 u98 98) u111 111),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3837,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z4745 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5435,Z1893,Z1893⟩,⟨(R Z2874 u120 120),Z6926,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4035 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1201 56),(R (R Z4847 u12 12) u76 76),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5657 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3203 126),(R Z7248 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z519,(R Z4306 u90 90),Z519,Z519⟩,⟨(R Z1472 u30 30),Z4998,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2465,Z5845,Z2465,Z2465⟩,⟨Z3451,(R Z7561 u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),(R Z4522 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1678 1),(R (R Z5160 u84 84) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2651,Z6801,Z2651,Z2651⟩,⟨Z3656,(R (R Z7741 u28 28) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R (R (R Z4784 u12 12) u76 76) u90 90),Z1067,Z1067⟩,⟨Z1931,Z5484,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z7002,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4095,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R Z4878 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,Z5691,Z2206,Z2206⟩,⟨(R u126 Z3306 126),Z7294,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z628,Z4356,Z628,Z628⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5034,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6343 u52 52),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3505,(R (R Z7594 u28 28) u111 111),Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),(R Z4600 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1773,(R Z5319 u90 90),Z1773,Z1773⟩,⟨(R Z2713 u120 120),(R Z6841 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3696,(R Z7762 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7824 u111 111),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R (R Z5354 u90 90) u107 107),Z1825,Z1825⟩,⟨(R Z2766 u125 125),(R Z6875 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1127 86),(R (R Z4808 u12 12) u76 76),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u71 Z2007 71),(R Z5538 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7130 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4172 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R Z4917 u84 84),Z1373,Z1373⟩,⟨Z2310,(R Z5741 u102 102),Z2310,Z2310⟩,⟨Z3359,Z7428,Z3359,Z3359⟩⟩,⟨⟨Z679,Z4406,Z679,Z679⟩,⟨(R u127 Z1598 127),(R Z5097 u84 84),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2570,(R Z6746 u52 52),Z2570,Z2570⟩,⟨Z3591,(R (R Z7650 u28 28) u52 52),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z924,Z4715,Z924,Z924⟩,⟨Z1862,(R Z5390 u90 90),Z1862,Z1862⟩,⟨(R u56 Z2826 56),Z6894,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4018 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R (R Z4830 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2074,(R Z5620 u107 107),Z2074,Z2074⟩,⟨(R Z3118 u122 122),Z7202,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z440,(R (R Z4272 u90 90) u102 102),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4968 u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2406,Z5819,Z2406,Z2406⟩,⟨Z3417,(R Z7502 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R Z4478 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5130 u84 84),Z1649,Z1649⟩,⟨(R Z2634 u52 52),Z6772,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3620,(R Z7715 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R (R (R Z4753 u12 12) u76 76) u84 84),Z973,Z973⟩,⟨Z1911,Z5447,Z1911,Z1911⟩,⟨(R u56 (R Z2901 u52 52) 56),(R Z6944 u52 52),(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4050 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u86 Z1222 86),(R (R (R Z4853 u12 12) u76 76) u102 102),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u106 Z2166 106),(R Z5673 u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3246 127),(R Z7253 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4316,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1487,(R Z5005 u102 102),Z1487,Z1487⟩,⟨(R Z2475 u64 64),Z6029,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z778,(R Z4527 u102 102),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z5166 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6810 u98 98),Z2658,Z2658⟩,⟨Z3665,(R (R (R Z7745 u28 28) u98 98) u111 111),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3895 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1105 86),(R (R (R (R Z4788 u12 12) u76 76) u90 90) u102 102),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1945,Z5495,Z1945,Z1945⟩,⟨(R u121 Z2956 121),(R Z7029 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1296,(R (R Z4884 u12 12) u76 76),Z1296,Z1296⟩,⟨Z2210,(R (R Z5717 u102 102) u107 107),Z2210,Z2210⟩,⟨Z3321,(R Z7324 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z635,Z4371,Z635,Z635⟩,⟨Z1558,Z5040,Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z6551 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z7607 u98 98),Z3519,Z3519⟩⟩,⟨⟨(R Z809 u76 76),(R Z4607 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1789,(R Z5327 u90 90),Z1789,Z1789⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6845 u28 28) u111 111),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3732,(R (R Z7768 u28 28) u52 52),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7835 u52 52),(R u1 Z15 1)⟩,⟨Z864,Z4666,Z864,Z864⟩,⟨Z1833,(R Z5358 u90 90),Z1833,Z1833⟩,⟨(R Z2771 u125 125),(R Z6882 u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3994 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4814 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5560,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7147 u98 98),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4184 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R Z4940 u90 90),Z1378,Z1378⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z5791 u107 107),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3376,(R (R Z7451 u28 28) u52 52),Z3376,Z3376⟩⟩,⟨⟨Z686,Z4416,Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5104 u84 84) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u52 52),Z6751,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3596,(R Z7690 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z4736 u12 12) u76 76),Z940,Z940⟩,⟨(R Z1867 u98 98),(R Z5397 u90 90),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2832 56),(R Z6898 u111 111),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4022 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R (R Z4836 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5628,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4282 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4980 u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2425 u63 63),Z5826,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3427,(R Z7520 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),Z4487,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1656,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1656,Z1656⟩,⟨Z2640,(R Z6783 u28 28),Z2640,Z2640⟩,⟨Z3635,(R Z7724 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),Z1023,Z1023⟩,⟨(R Z1921 u102 102),(R Z5457 u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z2935 57),Z6966,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4068,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5678 u107 107),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7267 u98 98),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z605,(R Z4335 u107 107),Z605,Z605⟩,⟨(R Z1497 u125 125),(R Z5010 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2480 u64 64),Z6075,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,(R Z7586 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z783 u12 12),(R Z4539 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1713,(R Z5172 u84 84),Z1713,Z1713⟩,⟨Z2662,(R Z6816 u52 52),Z2662,Z2662⟩,⟨Z3672,(R (R Z7751 u28 28) u111 111),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3919,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1112 86),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1950,Z5516,Z1950,Z1950⟩,⟨(R u121 Z2963 121),Z7055,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4135 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4890 u12 12) u76 76),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2248,(R (R Z5721 u102 102) u107 107),Z2248,Z2248⟩,⟨Z3326,Z7348,Z3326,Z3326⟩⟩,⟨⟨Z647,(R Z4380 u102 102),Z647,Z647⟩,⟨(R Z1578 u63 63),(R (R Z5075 u84 84) u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2524 57),(R (R Z6617 u98 98) u111 111),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,Z7614,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),Z4627,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,(R Z5332 u90 90),Z1794,Z1794⟩,⟨Z2735,(R Z6856 u98 98),Z2735,Z2735⟩,⟨Z3738,Z7787,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R (R Z7849 u52 52) u111 111),(R u65 Z19 65)⟩,⟨Z880,Z4678,Z880,Z880⟩,⟨(R Z1844 u52 52),(R (R Z5366 u90 90) u102 102),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2780 62),Z6886,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3999 u12 12) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1143 7),(R (R Z4819 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5573,Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7158,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4258 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z4945 u90 90),Z1388,Z1388⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z5797 u107 107),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3384,Z7470,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u110 110),Z4439,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1634,(R Z5109 u84 84),Z1634,Z1634⟩,⟨(R Z2608 u122 122),Z6757,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3611,Z7700,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z956,(R (R (R Z4740 u12 12) u76 76) u102 102),Z956,Z956⟩,⟨Z1873,Z5423,Z1873,Z1873⟩,⟨(R u127 Z2865 127),Z6919,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4029 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1187,(R (R Z4842 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u57 Z2095 57),Z5641,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3182 62),(R Z7225 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z512,(R Z4291 u90 90),Z512,Z512⟩,⟨Z1464,(R Z4993 u107 107),Z1464,Z1464⟩,⟨Z2456,Z5838,Z2456,Z2456⟩,⟨Z3445,(R (R Z7529 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),Z4507,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R (R Z5144 u84 84) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2645,Z6789,Z2645,Z2645⟩,⟨Z3647,(R Z7734 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u86 Z1051 86),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1926,(R Z5477 u107 107),Z1926,Z1926⟩,⟨(R u57 Z2941 57),Z6985,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4086 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z5683,Z2198,Z2198⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7276 u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z620,Z4348,Z620,Z620⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5029,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2500,Z6219,Z2500,Z2500⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z798,(R Z4590 u107 107),Z798,Z798⟩,⟨(R Z1734 u42 42),(R Z5313 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2694,Z6835,Z2694,Z2694⟩,⟨Z3679,(R (R Z7757 u28 28) u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3974 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1116 86),(R (R Z4799 u12 12) u76 76),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u7 Z1986 7),Z5524,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7090,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4148 u84 84) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,(R (R Z4905 u84 84) u90 90),Z1361,Z1361⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5728 u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3335,Z7378,Z3335,Z3335⟩⟩,⟨⟨Z653,Z4392,Z653,Z653⟩,⟨(R u127 Z1586 127),(R (R Z5081 u84 84) u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7623,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z825 1),Z4635,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),(R Z5340 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2743,(R (R Z6861 u52 52) u98 98),Z2743,Z2743⟩,⟨Z3752,(R (R Z7801 u52 52) u98 98),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R (R Z7813 u52 52) u98 98),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5346 u90 90),Z1820,Z1820⟩,⟨Z2758,Z6869,Z2758,Z2758⟩⟩,⟨⟨Z194,(R (R (R Z3980 u12 12) u76 76) u84 84),Z194,Z194⟩,⟨(R u86 Z1124 86),(R (R Z4805 u12 12) u76 76),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u7 Z1995 7),(R Z5535 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z7103,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4162 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z4913 u84 84),Z1369,Z1369⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5736 u102 102),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3353,Z7416,Z3353,Z3353⟩⟩,⟨⟨Z665,Z4402,Z665,Z665⟩,⟨(R u127 Z1592 127),(R (R Z5093 u84 84) u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2551 121),(R Z6740 u98 98),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,(R Z7632 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z909 86),Z4702,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1853,(R (R Z5384 u90 90) u107 107),Z1853,Z1853⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z6891 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1158 71),(R (R Z4826 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2050 56),(R Z5601 u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3107,(R Z7186 u52 52),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4269 u90 90) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,Z4959,Z1393,Z1393⟩,⟨(R u62 Z2364 62),(R Z5809 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3412,Z7496,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z707 7),Z4455,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1642,(R Z5119 u84 84),Z1642,Z1642⟩,⟨Z2629,Z6766,Z2629,Z2629⟩,⟨Z3617,(R Z7711 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3839,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R (R Z4746 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,(R Z5443 u102 102),Z1894,Z1894⟩,⟨(R u56 Z2888 56),Z6927,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4042 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5659 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3208 126),(R Z7250 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4307 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1475,Z5000,Z1475,Z1475⟩,⟨Z2467,Z5858,Z2467,Z2467⟩,⟨Z3452,(R Z7566 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z758,(R Z4524 u102 102),Z758,Z758⟩,⟨Z1680,(R (R Z5161 u84 84) u107 107),Z1680,Z1680⟩,⟨Z2652,Z6802,Z2652,Z2652⟩,⟨Z3658,(R (R Z7742 u28 28) u98 98),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,(R (R (R Z4785 u12 12) u76 76) u90 90),Z1075,Z1075⟩,⟨Z1935,Z5486,Z1935,Z1935⟩,⟨(R u57 Z2947 57),Z7017,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4098,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z4879 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5696,Z2207,Z2207⟩,⟨Z3317,Z7300,Z3317,Z3317⟩⟩,⟨⟨Z629,Z4362,Z629,Z629⟩,⟨Z1553,Z5036,Z1553,Z1553⟩,⟨(R Z2506 u110 110),(R Z6443 u52 52),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3512,(R (R Z7595 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z806 u76 76),(R Z4602 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1779,(R Z5320 u90 90),Z1779,Z1779⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6842 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3716,(R (R Z7763 u28 28) u111 111),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7825 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4655,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5355 u90 90),Z1827,Z1827⟩,⟨(R Z2767 u125 125),(R Z6876 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3990 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1128 86),(R (R Z4809 u12 12) u76 76),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u71 Z2010 71),(R Z5553 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z7132 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4175 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R Z4937 u90 90),Z1374,Z1374⟩,⟨Z2316,(R Z5743 u102 102),Z2316,Z2316⟩,⟨Z3372,Z7437,Z3372,Z3372⟩⟩,⟨⟨Z680,Z4407,Z680,Z680⟩,⟨Z1600,(R Z5098 u84 84),Z1600,Z1600⟩,⟨(R Z2581 u52 52),Z6748,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3593,Z7668,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z4716,Z926,Z926⟩,⟨Z1863,(R Z5391 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2828 56),Z6895,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4019 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R (R Z4831 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u102 102) u120 120),Z5625,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z3119 u122 122),Z7204,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z446,(R (R Z4277 u90 90) u107 107),Z446,Z446⟩,⟨(R (R Z1443 u76 76) u90 90),Z4971,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2408,Z5821,Z2408,Z2408⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),Z4481,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1650,(R Z5131 u84 84),Z1650,Z1650⟩,⟨(R Z2635 u52 52),Z6774,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3627,(R Z7716 u52 52),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R (R (R Z4754 u12 12) u76 76) u84 84),Z976,Z976⟩,⟨Z1914,Z5452,Z1914,Z1914⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6949 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4058 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z4854 u12 12) u76 76) u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z5674 u107 107),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 Z3255 127),(R (R Z7254 u28 28) u111 111),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4319,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1490,(R Z5006 u102 102),Z1490,Z1490⟩,⟨(R Z2477 u64 64),Z6031,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3469,Z7581,Z3469,Z3469⟩⟩,⟨⟨(R Z779 u12 12),(R Z4528 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5167 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩,⟨Z3666,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,⟨(R u86 Z1106 86),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1947,(R Z5510 u102 102),Z1947,Z1947⟩,⟨(R u121 Z2957 121),(R Z7032 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4115,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4885 u12 12) u76 76),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2212,(R (R Z5718 u102 102) u107 107),Z2212,Z2212⟩,⟨Z3322,Z7325,Z3322,Z3322⟩⟩,⟨⟨Z641,Z4376,Z641,Z641⟩,⟨Z1559,Z5045,Z1559,Z1559⟩,⟨(R u57 Z2515 57),(R Z6555 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3521,(R Z7608 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R Z810 u76 76),(R Z4614 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1790,(R Z5328 u90 90),Z1790,Z1790⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6846 u28 28) u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3733,(R (R Z7773 u98 98) u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R Z7843 u111 111),(R u1 Z16 1)⟩,⟨Z868,Z4667,Z868,Z868⟩,⟨Z1836,(R Z5361 u90 90),Z1836,Z1836⟩,⟨Z2772,(R Z6883 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3995 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4815 u12 12) u76 76) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5562,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7153,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4253 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1379,(R (R Z4941 u90 90) u102 102),Z1379,Z1379⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5792 u107 107),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3378,Z7454,Z3378,Z3378⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5106 u84 84) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2590,Z6753,Z2590,Z2590⟩,⟨Z3606,(R Z7692 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z941,(R (R Z4737 u12 12) u76 76),Z941,Z941⟩,⟨Z1869,(R Z5401 u90 90),Z1869,Z1869⟩,⟨Z2838,(R Z6899 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4023 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4838 u12 12) u76 76) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2081 u120 120),Z5630,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7220,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4283 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1447,Z4983,Z1447,Z1447⟩,⟨(R Z2426 u63 63),Z5828,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3428,(R Z7524 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),Z4494,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R (R Z5140 u84 84) u102 102),Z1658,Z1658⟩,⟨Z2642,(R Z6785 u98 98),Z2642,Z2642⟩,⟨Z3642,(R Z7725 u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1922 u102 102),(R Z5458 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u57 Z2938 57),(R Z6972 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4071,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z5680,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7269 u98 98) u111 111),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z606,Z4338,Z606,Z606⟩,⟨(R Z1498 u125 125),(R Z5021 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2497,Z6149,Z2497,Z2497⟩,⟨Z3488,Z7587,Z3488,Z3488⟩⟩,⟨⟨Z787,(R Z4540 u102 102),Z787,Z787⟩,⟨Z1718,(R Z5174 u84 84),Z1718,Z1718⟩,⟨Z2663,(R Z6829 u28 28),Z2663,Z2663⟩,⟨Z3674,(R (R Z7752 u28 28) u52 52),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z164,(R Z3939 u107 107),Z164,Z164⟩,⟨(R u86 Z1113 86),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1977,Z5517,Z1977,Z1977⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7066 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4136 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R (R Z4892 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2250,(R Z5725 u102 102),Z2250,Z2250⟩,⟨Z3327,(R (R Z7354 u28 28) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z649,(R Z4386 u107 107),Z649,Z649⟩,⟨(R Z1579 u63 63),(R (R Z5076 u84 84) u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2535 121),(R (R Z6619 u98 98) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7615 u111 111),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z819 1),Z4628,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1797,(R Z5333 u90 90),Z1797,Z1797⟩,⟨Z2738,(R Z6858 u98 98),Z2738,Z2738⟩,⟨Z3739,(R Z7798 u98 98),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,Z4679,Z884,Z884⟩,⟨Z1849,(R (R Z5367 u90 90) u102 102),Z1849,Z1849⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6887,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z269,(R (R Z4002 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z4820 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2042 56),Z5575,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7163,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4260 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R Z4946 u90 90),Z1389,Z1389⟩,⟨(R u62 Z2351 62),(R Z5802 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,Z7479,Z3385,Z3385⟩⟩,⟨⟨(R Z702 u110 110),Z4442,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1635,(R Z5110 u84 84),Z1635,Z1635⟩,⟨(R (R Z2610 u98 98) u122 122),Z6759,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3613,(R Z7705 u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R (R (R Z4742 u12 12) u76 76) u107 107),Z958,Z958⟩,⟨Z1876,Z5425,Z1876,Z1876⟩,⟨(R u127 Z2866 127),Z6920,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4030 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1189 56),(R (R Z4843 u12 12) u76 76),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u57 Z2097 57),(R (R Z5654 u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u62 Z3191 62),Z7241,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4295 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1469 u30 30),Z4994,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2459,Z5839,Z2459,Z2459⟩,⟨Z3446,Z7547,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),Z4508,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1669 1),(R (R Z5157 u84 84) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2646,(R Z6790 u111 111),Z2646,Z2646⟩,⟨Z3649,(R Z7736 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1054 86),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1927,(R Z5479 u107 107),Z1927,Z1927⟩,⟨(R u57 Z2942 57),(R Z6994 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,(R Z4087 u107 107),Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2200,Z5685,Z2200,Z2200⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7283,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z621,Z4351,Z621,Z621⟩,⟨(R u126 Z1536 126),Z5030,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6311 u28 28),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3500,(R Z7591 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z799,(R Z4594 u107 107),Z799,Z799⟩,⟨Z1735,(R Z5314 u90 90),Z1735,Z1735⟩,⟨Z2695,(R Z6837 u52 52),Z2695,Z2695⟩,⟨Z3689,(R Z7759 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3975 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u86 Z1118 86),(R (R Z4800 u12 12) u76 76),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u7 Z1987 7),Z5525,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4154 u84 84) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z4906 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 Z2279 106),(R Z5730 u102 102),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3339,Z7379,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4394,Z654,Z654⟩,⟨(R u127 Z1588 127),(R (R Z5082 u84 84) u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2544 121),Z6715,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z7624 u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z827 1),Z4636,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),(R (R Z5341 u90 90) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,Z6864,Z2744,Z2744⟩,⟨Z3754,(R (R Z7806 u52 52) u98 98),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,(R (R (R Z7815 u52 52) u98 98) u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4649,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5347 u90 90),Z1822,Z1822⟩,⟨Z2761,(R Z6872 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1125 86),(R (R Z4806 u12 12) u76 76),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u7 Z1996 7),(R Z5536 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z7121,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z386,(R Z4168 u84 84),Z386,Z386⟩,⟨Z1370,(R Z4914 u84 84),Z1370,Z1370⟩,⟨Z2295,(R Z5738 u102 102),Z2295,Z2295⟩,⟨Z3355,Z7418,Z3355,Z3355⟩⟩,⟨⟨(R Z675 u30 30),Z4403,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u127 Z1595 127),(R Z5094 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2556,Z6741,Z2556,Z2556⟩,⟨Z3579,Z7636,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4703,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,(R (R Z5385 u90 90) u107 107),Z1854,Z1854⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6892,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4016 u12 12) u76 76) u107 107),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z1161 71),(R (R (R Z4827 u12 12) u76 76) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,(R Z5602 u102 102),Z2052,Z2052⟩,⟨Z3115,Z7195,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4270 u90 90) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z4960,Z1427,Z1427⟩,⟨(R u62 Z2368 62),Z5817,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,Z7497,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),Z4462,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5121 u84 84),Z1643,Z1643⟩,⟨Z2632,(R Z6769 u28 28),Z2632,Z2632⟩,⟨Z3618,Z7713,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R (R Z4749 u12 12) u76 76),Z969,Z969⟩,⟨Z1897,(R Z5445 u107 107),Z1897,Z1897⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6930 u52 52),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4043 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u22 22),(R (R (R Z4851 u12 12) u76 76) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u121 Z2126 121),(R Z5661 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7251 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4314,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1476,(R (R Z5003 u102 102) u107 107),Z1476,Z1476⟩,⟨Z2469,Z6001,Z2469,Z2469⟩,⟨Z3454,(R Z7568 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z773,(R Z4525 u102 102),Z773,Z773⟩,⟨(R u65 Z1698 65),(R (R Z5163 u84 84) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z6804 u52 52),Z2655,Z2655⟩,⟨Z3661,(R (R Z7743 u28 28) u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1103 86),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1936,Z5488,Z1936,Z1936⟩,⟨(R u57 Z2948 57),Z7018,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z4881 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,Z5700,Z2208,Z2208⟩,⟨Z3318,(R Z7305 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z631,Z4363,Z631,Z631⟩,⟨Z1554,Z5037,Z1554,Z1554⟩,⟨Z2507,(R Z6527 u52 52),Z2507,Z2507⟩,⟨Z3515,(R Z7596 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z807 u76 76),(R Z4603 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1787,(R Z5321 u90 90),Z1787,Z1787⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6843 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3725,(R (R Z7764 u28 28) u52 52),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,(R Z7828 u52 52),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4658,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5356 u90 90),Z1829,Z1829⟩,⟨(R Z2769 u125 125),(R Z6878 u111 111),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3992 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z4811 u12 12) u76 76),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z5554 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),Z7138,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4176 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1375,(R Z4938 u90 90),Z1375,Z1375⟩,⟨Z2318,(R Z5748 u102 102),Z2318,Z2318⟩,⟨Z3373,(R Z7446 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z683,Z4408,Z683,Z683⟩,⟨Z1606,(R Z5102 u84 84),Z1606,Z1606⟩,⟨(R Z2582 u52 52),Z6749,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3594,Z7669,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R (R Z4733 u12 12) u76 76) u84 84),Z935,Z935⟩,⟨Z1864,(R Z5392 u90 90),Z1864,Z1864⟩,⟨(R u56 Z2829 56),Z6896,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4020 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R (R Z4832 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u102 102),Z5626,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3120 u122 122),(R Z7213 u52 52),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4278 u90 90) u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z4972,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2414,Z5823,Z2414,Z2414⟩,⟨Z3424,Z7515,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),Z4483,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1654,(R Z5132 u84 84),Z1654,Z1654⟩,⟨(R Z2637 u52 52),(R Z6777 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3632,Z7717,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R (R Z4755 u12 12) u76 76) u84 84),Z982,Z982⟩,⟨(R Z1919 u102 102),(R (R Z5455 u102 102) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6961 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4059 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R (R Z4855 u12 12) u76 76) u102 102),Z1235,Z1235⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5675 u107 107),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7255 u28 28) u52 52),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z599,Z4322,Z599,Z599⟩,⟨(R Z1495 u125 125),(R Z5007 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2478 u64 64),Z6053,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,Z7583,Z3470,Z3470⟩⟩,⟨⟨(R Z780 u12 12),(R Z4531 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5168 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6813,Z2660,Z2660⟩,⟨Z3670,(R Z7749 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z160,(R Z3903 u84 84),Z160,Z160⟩,⟨(R u86 Z1107 86),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1948,Z5513,Z1948,Z1948⟩,⟨(R u121 Z2961 121),Z7037,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4128 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4887 u12 12) u76 76),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2242,(R (R Z5719 u102 102) u107 107),Z2242,Z2242⟩,⟨Z3323,Z7328,Z3323,Z3323⟩⟩,⟨⟨Z644,(R Z4377 u102 102),Z644,Z644⟩,⟨Z1565,(R (R Z5073 u84 84) u90 90),Z1565,Z1565⟩,⟨(R u57 Z2518 57),(R (R Z6559 u28 28) u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,(R (R Z7609 u98 98) u111 111),Z3522,Z3522⟩⟩,⟨⟨Z811,(R Z4615 u107 107),Z811,Z811⟩,⟨Z1791,(R (R Z5329 u90 90) u102 102),Z1791,Z1791⟩,⟨Z2719,Z6849,Z2719,Z2719⟩,⟨Z3735,Z7777,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z7844 u52 52),(R u1 Z17 1)⟩,⟨Z873,Z4675,Z873,Z873⟩,⟨(R Z1839 u52 52),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6884,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z247,(R (R Z3996 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5564,Z2030,Z2030⟩,⟨Z3071,Z7154,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),(R Z4254 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R Z4943 u90 90) u107 107),Z1384,Z1384⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5794 u107 107),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3380,(R Z7461 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z690,(R Z4427 u102 102),Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5107 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2599,(R Z6754 u28 28),Z2599,Z2599⟩,⟨Z3609,(R (R Z7695 u28 28) u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z942,(R (R Z4738 u12 12) u76 76),Z942,Z942⟩,⟨(R Z1870 u98 98),(R Z5406 u90 90),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2851 u63 63),Z6900,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4024 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5632,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7223,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4286 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1458,Z4984,Z1458,Z1458⟩,⟨(R Z2427 u63 63),Z5830,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3430,(R Z7525 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),Z4495,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R (R Z5141 u84 84) u102 102),Z1659,Z1659⟩,⟨Z2643,Z6786,Z2643,Z2643⟩,⟨Z3644,(R Z7727 u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1923,(R Z5475 u107 107),Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z6975,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4076,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,Z5681,Z2194,Z2194⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7273,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z609,Z4342,Z609,Z609⟩,⟨(R Z1499 u125 125),(R Z5023 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2498,Z6151,Z2498,Z2498⟩,⟨Z3489,(R Z7588 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z788,(R Z4546 u102 102),Z788,Z788⟩,⟨Z1724,(R Z5176 u84 84),Z1724,Z1724⟩,⟨Z2664,Z6832,Z2664,Z2664⟩,⟨Z3675,(R Z7754 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3947,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1114 86),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u7 Z1981 7),(R Z5521 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7075,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4144 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R (R Z4896 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2259,(R Z5726 u102 102),Z2259,Z2259⟩,⟨Z3328,(R Z7357 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z651,(R Z4387 u107 107),Z651,Z651⟩,⟨Z1580,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1580,Z1580⟩,⟨(R u121 Z2538 121),Z6633,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,(R Z7616 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z821 1),Z4630,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1813 u107 107),(R Z5334 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2740,(R Z6859 u98 98),Z2740,Z2740⟩,⟨Z3741,(R Z7799 u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u22 22),Z4687,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1850,(R (R Z5368 u90 90) u102 102),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6888,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4005 u12 12) u76 76) u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1146 7),(R (R Z4821 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2044 56),Z5590,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7165 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R Z4947 u90 90),Z1390,Z1390⟩,⟨(R u62 Z2356 62),(R Z5803 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,(R Z7481 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z703 u110 110),Z4443,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1637,(R Z5111 u84 84),Z1637,Z1637⟩,⟨(R (R Z2611 u98 98) u122 122),Z6760,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3614,(R Z7707 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R Z4743 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R Z5432 u102 102),Z1879,Z1879⟩,⟨(R u127 Z2868 127),(R Z6924 u98 98),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4032 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1191 56),(R (R Z4844 u12 12) u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2099 57),(R Z5655 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7244,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4296 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1470 u30 30),Z4995,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2461,Z5841,Z2461,Z2461⟩,⟨Z3447,(R Z7550 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4518 u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R (R Z5158 u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,(R Z6796 u28 28),Z2647,Z2647⟩,⟨Z3651,(R Z7737 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1056 86),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1928,Z5481,Z1928,Z1928⟩,⟨(R u57 Z2944 57),(R Z6996 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4091,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R Z4876 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2202,Z5687,Z2202,Z2202⟩,⟨(R u126 Z3302 126),(R Z7284 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z625,Z4352,Z625,Z625⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5031,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6331,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z800,(R Z4595 u107 107),Z800,Z800⟩,⟨Z1765,(R (R Z5316 u90 90) u102 102),Z1765,Z1765⟩,⟨Z2700,Z6838,Z2700,Z2700⟩,⟨Z3690,(R (R Z7760 u28 28) u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3976 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1119 86),(R (R Z4801 u12 12) u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1990 7),Z5530,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7099 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4155 u84 84) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R Z4908 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 Z2280 106),(R Z5732 u102 102),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3341,(R Z7390 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z656,Z4396,Z656,Z656⟩,⟨(R u127 Z1589 127),(R (R Z5083 u84 84) u90 90),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2547 121),Z6724,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7625 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),Z4641,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R (R Z5343 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2748,Z6865,Z2748,Z2748⟩,⟨Z3756,(R Z7808 u98 98),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7823,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R (R Z5352 u90 90) u102 102),Z1823,Z1823⟩,⟨Z2764,Z6874,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1126 86),(R (R Z4807 u12 12) u76 76),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u7 Z1997 7),(R Z5537 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z7123,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4170 u84 84),Z387,Z387⟩,⟨Z1372,(R Z4915 u84 84),Z1372,Z1372⟩,⟨Z2297,(R Z5739 u102 102),Z2297,Z2297⟩,⟨Z3357,Z7427,Z3357,Z3357⟩⟩,⟨⟨(R Z676 u30 30),Z4404,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1597 127),(R Z5096 u84 84),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2560,Z6743,Z2560,Z2560⟩,⟨Z3589,Z7638,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨Z1861,(R (R Z5388 u90 90) u107 107),Z1861,Z1861⟩,⟨Z2825,(R Z6893 u98 98),Z2825,Z2825⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4017 u12 12) u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1163 71),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R Z5619 u107 107),Z2061,Z2061⟩,⟨Z3117,Z7198,Z3117,Z3117⟩⟩,⟨⟨Z436,(R (R Z4271 u90 90) u102 102),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z4967,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z5818,Z2402,Z2402⟩,⟨Z3415,(R Z7499 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z4463,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1644,(R (R Z5127 u84 84) u102 102),Z1644,Z1644⟩,⟨Z2633,Z6770,Z2633,Z2633⟩,⟨Z3619,Z7714,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z971,Z971⟩,⟨Z1908,Z5446,Z1908,Z1908⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6939,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4044 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u86 Z1210 86),(R (R (R Z4852 u12 12) u76 76) u102 102),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u121 Z2128 121),(R Z5672 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3242 127),(R Z7252 u28 28),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4315,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1485,(R Z5004 u102 102),Z1485,Z1485⟩,⟨Z2472,Z6003,Z2472,Z2472⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩,⟨⟨Z774,(R Z4526 u102 102),Z774,Z774⟩,⟨(R u65 Z1700 65),(R Z5165 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,(R Z6808 u28 28),Z2656,Z2656⟩,⟨Z3663,(R (R Z7744 u28 28) u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1104 86),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1937,Z5492,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z7020 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R (R Z4883 u12 12) u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2209,Z5703,Z2209,Z2209⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z632,Z4364,Z632,Z632⟩,⟨Z1556,Z5038,Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z6543 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R Z7605 u98 98),Z3517,Z3517⟩⟩,⟨⟨Z808,(R Z4606 u107 107),Z808,Z808⟩,⟨Z1788,(R Z5322 u90 90),Z1788,Z1788⟩,⟨(R Z2716 u84 84),(R Z6844 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3729,(R (R (R Z7766 u28 28) u52 52) u111 111),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7829,(R u1 Z14 1)⟩,⟨Z859,Z4659,Z859,Z859⟩,⟨Z1831,(R Z5357 u90 90),Z1831,Z1831⟩,⟨(R Z2770 u125 125),(R (R Z6881 u52 52) u111 111),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3993 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4813 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5559,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7145 u98 98),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4182 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1376,(R Z4939 u90 90),Z1376,Z1376⟩,⟨Z2320,(R Z5790 u107 107),Z2320,Z2320⟩,⟨Z3375,(R Z7448 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z684,Z4415,Z684,Z684⟩,⟨Z1614,(R Z5103 u84 84),Z1614,Z1614⟩,⟨(R Z2584 u52 52),Z6750,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3595,Z7673,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z938,(R (R (R Z4735 u12 12) u76 76) u90 90),Z938,Z938⟩,⟨(R Z1866 u98 98),(R Z5395 u90 90),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u56 Z2831 56),Z6897,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4021 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1171 71),(R (R Z4834 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2079 u102 102) u120 120),Z5627,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z3121 u122 122),Z7216,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4279 u90 90) u107 107),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨(R (R Z1445 u76 76) u84 84),Z4973,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2423,Z5824,Z2423,Z2423⟩,⟨Z3425,Z7518,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),Z4486,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1655,(R Z5136 u84 84),Z1655,Z1655⟩,⟨(R Z2638 u52 52),Z6780,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3633,Z7723,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1920 u102 102),(R Z5456 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6964,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4067,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z4857 u12 12) u76 76) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R Z5676 u107 107),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7265 u98 98),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z602,(R Z4334 u107 107),Z602,Z602⟩,⟨(R Z1496 u125 125),(R Z5008 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2479 u64 64),Z6073,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,Z7584,Z3471,Z3471⟩⟩,⟨⟨Z782,(R Z4535 u102 102),Z782,Z782⟩,⟨(R Z1706 u98 98),(R Z5170 u84 84),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2661,Z6814,Z2661,Z2661⟩,⟨Z3671,(R Z7750 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3915,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1108 86),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1949,Z5515,Z1949,Z1949⟩,⟨(R u121 Z2962 121),Z7046,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4131 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R (R Z4889 u12 12) u76 76),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2247,(R (R Z5720 u102 102) u107 107),Z2247,Z2247⟩,⟨Z3325,Z7337,Z3325,Z3325⟩⟩,⟨⟨Z646,(R Z4379 u102 102),Z646,Z646⟩,⟨Z1574,(R (R Z5074 u84 84) u90 90),Z1574,Z1574⟩,⟨(R u57 Z2521 57),(R (R Z6563 u28 28) u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,Z7613,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z814 1),Z4624,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,(R (R Z5331 u90 90) u107 107),Z1792,Z1792⟩,⟨Z2729,Z6852,Z2729,Z2729⟩,⟨Z3737,Z7778,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R (R Z7846 u52 52) u111 111),(R u1 Z18 1)⟩,⟨Z879,Z4676,Z879,Z879⟩,⟨(R Z1842 u52 52),(R (R Z5365 u90 90) u102 102),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2777 62),Z6885,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z262,(R (R Z3998 u12 12) u76 76),Z262,Z262⟩,⟨(R u7 Z1141 7),(R (R Z4818 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),Z5572,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7156 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R Z4944 u90 90),Z1385,Z1385⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5796 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,(R (R Z7465 u98 98) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R Z4435 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1633,(R Z5108 u84 84),Z1633,Z1633⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6756 u98 98),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3610,Z7698,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z943,(R (R Z4739 u12 12) u76 76),Z943,Z943⟩,⟨Z1871,(R Z5420 u102 102),Z1871,Z1871⟩,⟨(R u127 Z2862 127),Z6910,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4026 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z4841 u12 12) u76 76),Z1182,Z1182⟩,⟨Z2083,Z5639,Z2083,Z2083⟩,⟨(R u62 Z3181 62),(R Z7224 u111 111),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z509,(R Z4287 u90 90),Z509,Z509⟩,⟨Z1461,(R Z4991 u102 102),Z1461,Z1461⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),Z4499,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R (R Z5142 u84 84) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2644,Z6788,Z2644,Z2644⟩,⟨Z3645,(R Z7732 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3868,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1049,(R (R (R Z4761 u12 12) u76 76) u84 84),Z1049,Z1049⟩,⟨Z1925,(R Z5476 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6976,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4079 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,Z5682,Z2196,Z2196⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7274,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z615,Z4346,Z615,Z615⟩,⟨(R u126 Z1530 126),(R Z5024 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2499,(R Z6195 u28 28),Z2499,Z2499⟩,⟨Z3495,(R (R Z7589 u28 28) u98 98),Z3495,Z3495⟩⟩,⟨⟨Z794,(R Z4547 u102 102),Z794,Z794⟩,⟨Z1731,(R Z5179 u84 84),Z1731,Z1731⟩,⟨Z2665,Z6834,Z2665,Z2665⟩,⟨Z3677,(R Z7755 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z3973 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u86 Z1115 86),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u7 Z1984 7),(R Z5523 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7080 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4146 u84 84) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R (R Z4899 u12 12) u76 76),Z1358,Z1358⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5727 u102 102),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3333,(R (R Z7375 u52 52) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z652,(R Z4388 u107 107),Z652,Z652⟩,⟨(R u127 Z1583 127),(R (R Z5080 u84 84) u90 90),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2541 121),(R Z6681 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z7618,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),Z4631,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R Z5336 u90 90),Z1814,Z1814⟩,⟨Z2741,(R (R Z6860 u98 98) u111 111),Z2741,Z2741⟩,⟨Z3750,(R (R Z7800 u98 98) u111 111),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),Z4695,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1851,(R (R Z5371 u90 90) u102 102),Z1851,Z1851⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4006 u12 12) u76 76) u102 102),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u7 Z1148 7),(R (R Z4822 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2046 56),Z5591,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3105,Z7174,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z427 65),(R Z4267 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z4955 u102 102),Z1391,Z1391⟩,⟨(R u62 Z2358 62),(R Z5805 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z704 u110 110),Z4447,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1638,(R Z5115 u84 84),Z1638,Z1638⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z6761 u111 111),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3615,(R Z7708 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R (R Z4744 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1883,(R Z5434 u107 107),Z1883,Z1883⟩,⟨(R u127 Z2869 127),Z6925,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4034 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1200 56),(R (R Z4845 u12 12) u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5656 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 Z3201 126),(R Z7245 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4299 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1471 u30 30),Z4996,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2463,Z5843,Z2463,Z2463⟩,⟨Z3449,(R Z7559 u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4520 u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1677 1),(R (R Z5159 u84 84) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2649,Z6799,Z2649,Z2649⟩,⟨Z3654,(R (R Z7739 u28 28) u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1058 86),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1929,Z5482,Z1929,Z1929⟩,⟨(R u57 Z2945 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4094,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z4877 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z5689,Z2204,Z2204⟩,⟨(R u126 Z3303 126),(R Z7285 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z626,Z4354,Z626,Z626⟩,⟨(R u126 Z1542 126),Z5032,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6335,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3503,(R Z7593 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z804,(R Z4599 u107 107),Z804,Z804⟩,⟨Z1770,(R (R Z5318 u90 90) u107 107),Z1770,Z1770⟩,⟨Z2706,(R (R Z6840 u28 28) u98 98),Z2706,Z2706⟩,⟨Z3691,(R (R Z7761 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1121 86),(R (R (R Z4802 u12 12) u76 76) u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u7 Z1992 7),(R (R Z5533 u102 102) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7100,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4158 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R (R Z4910 u84 84) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u106 Z2282 106),(R Z5733 u102 102),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3351,Z7404,Z3351,Z3351⟩⟩,⟨⟨Z657,Z4399,Z657,Z657⟩,⟨Z1590,(R Z5089 u84 84),Z1590,Z1590⟩,⟨(R u121 Z2548 121),Z6726,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R Z7627 u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),Z4642,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5344 u90 90),Z1818,Z1818⟩,⟨Z2749,(R Z6866 u111 111),Z2749,Z2749⟩,⟨Z3757,(R (R Z7809 u98 98) u111 111),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35399 ok35399)
