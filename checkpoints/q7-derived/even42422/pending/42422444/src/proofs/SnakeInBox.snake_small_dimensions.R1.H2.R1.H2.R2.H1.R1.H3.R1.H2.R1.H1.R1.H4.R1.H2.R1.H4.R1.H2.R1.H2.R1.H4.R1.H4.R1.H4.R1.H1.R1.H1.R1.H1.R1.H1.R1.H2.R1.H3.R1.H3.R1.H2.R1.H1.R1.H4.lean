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
private def s28762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 123158724870216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007083520195) (lf 8634085152666482901082) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960495) (lf 1044943976341749798) (lf 7449960495) (lf 7449960495))) (node (node (lf 900799099506311300) (lf 9328558120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 1026906483658948636) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 6125012661583527231496) (lf 5302214727) (lf 5302214727)) (lf 1007707)) (node (node (lf 1543675923) (lf 1008911878707740736) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 837769590141796404) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 7674539165976971395084) (lf 6241869853) (lf 6241869853)) (lf 3162395)) (node (node (lf 103914386186381) (lf 10469605404) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 1035930175722324026) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 7305631313796454940698) (lf 65427854647335) (lf 65427854647335)) (lf 3195211))) (node (node (node (lf 1335431) (lf 10470121500) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 15704342614) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490512069) (lf 909801899774525448) (lf 13490512069) (lf 13490512069)) (node (lf 202317522141232) (lf 8781541988576371720240) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10537279629) (lf 109955995041803) (lf 10537279629) (lf 10537279629)) (node (lf 12819226791) (lf 102258474123304) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 7305658325498614562824) (lf 53331750395977) (lf 53331750395977)) (lf 1958079)) (node (node (lf 7748434236364146507923) (lf 123151745384459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1035933474257109044) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843409) (lf 936849886958714892) (lf 1843409) (lf 1843409)) (lf 3309863)) (node (node (lf 12819112095) (lf 15033172008) (lf 12819112095) (lf 12819112095)) (node (lf 141300197695665) (lf 8486484164185122619456) (lf 141300197695665) (lf 141300197695665)) (node (lf 127008828350631) (lf 7453250305681208459296) (lf 127008828350631) (lf 127008828350631)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1106006) (lf 4630618117) (lf 4630618117)) (node (lf 58827831861283) (lf 85765396955164) (lf 58827831861283) (lf 58827831861283)) (node (lf 8560226109437932765320) (lf 936856482887630916) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2023603) (lf 1044943977952362558) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 100064618528822) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 900822184887795752) (lf 3557187603) (lf 3557187603)) (node (lf 5839151123) (lf 7305766411889671651336) (lf 5839151123) (lf 5839151123)) (lf 3449251)) (node (node (lf 86871553228934) (lf 1035947767908483083) (lf 86871553228934) (lf 86871553228934)) (node (lf 1548475) (lf 837769591349788726) (lf 1548475) (lf 1548475)) (node (lf 15504023779) (lf 1044925283435839508) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 123708011454623) (lf 16643981364) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 8634058121173113978952) (lf 13356277955) (lf 13356277955)) (node (lf 136355080093924) (lf 7674593222366639472676) (lf 136355080093924) (lf 136355080093924)) (lf 3359079))) (node (node (node (lf 188423) (lf 16643981323) (lf 188423) (lf 188423)) (node (lf 15906201741) (lf 819740899189112860) (lf 15906201741) (lf 15906201741)) (node (lf 44535388921869) (lf 7231790284410349322248) (lf 44535388921869) (lf 44535388921869)) (lf 16712130791)) (node (node (lf 5435957257) (lf 981886979388424203) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 125351037075496) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040033) (lf 6272559594774731063308) (lf 2040033) (lf 2040033)) (lf 3162383)) (node (node (lf 120407060603027) (lf 1053967664244621323) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 8634058111277509328950) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108474425541) (lf 6125012669280108625942) (lf 128108474425541) (lf 128108474425541)) (lf 3506497)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1117015860944044108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071986469458493610) (lf 828759099599880230) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 9150612001129799385178) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943847) (lf 127555698245674) (lf 16040943847) (lf 16040943847))) (node (node (lf 106507) (lf 109960491499560) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1026906483659030556) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 7674539163777948139528) (lf 14027448519) (lf 14027448519)) (lf 893021)) (node (node (lf 1812127763) (lf 1053947873035026443) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1008906378532012084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843419) (lf 1044923083875680268) (lf 1843419) (lf 1843419)) (lf 3293467)) (node (node (lf 846764701413228684) (lf 125354795368476) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691421881) (lf 8412697184591615311930) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012120989734) (lf 7453250302382673575962) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391821))) (node (node (node (lf 1597579) (lf 1105972) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 126458467762266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638012103) (lf 936830094608564244) (lf 15638012103) (lf 15638012103)) (node (lf 1007735) (lf 936853188446388286) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 9328754740) (lf 647185) (lf 647185)) (node (lf 35737416622121) (lf 119852807651368) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223433) (lf 7305676339897124077576) (lf 6510223433) (lf 6510223433)) (lf 2105537)) (node (node (lf 1243008891726479364) (lf 126450682920971) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 94905178124557991190806554) (lf 123151745384500) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101206689) (lf 7674737324360576057356) (lf 15101206689) (lf 15101206689)) (lf 3195179)) (node (node (lf 1302683) (lf 16643981352) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545776) (lf 8634103152771341254720) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805189808295) (lf 936849888300892192) (lf 135805189808295) (lf 135805189808295)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 85767678656540) (lf 12550791339) (lf 12550791339)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255098540210) (lf 1044949475913236548) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695879) (lf 1035927979182309430) (lf 1695879) (lf 1695879)) (node (lf 12550856883) (lf 1026922976333217832) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 7453376393276635529224) (lf 14698569923) (lf 14698569923)) (lf 3178761)) (node (node (lf 1269787) (lf 1026943867054456839) (lf 1269787) (lf 1269787)) (node (lf 1548445) (lf 8043645207327418089526) (lf 1548445) (lf 1548445)) (node (lf 15772475619) (lf 1044926382947483668) (lf 15772475619) (lf 15772475619)) (lf 3440955)) (node (node (lf 123708011454609) (lf 12214517814) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 9150639012831959007304) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 7305703376888051138596) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 1237127) (lf 837755301926486044) (lf 1237127) (lf 1237127)) (node (lf 12685025421) (lf 837755297698627612) (lf 12685025421) (lf 12685025421)) (node (lf 59928820162629) (lf 1044916486537379848) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943)) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 125351037157416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 1053968763756265483) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 864793388137316410) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 7305658333195195957270) (lf 130307766132901) (lf 130307766132901)) (lf 3178821)) (node (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (node (lf 15369576645) (lf 1053968763756265548) (lf 15369576645) (lf 15369576645)) (node (lf 893035) (lf 8781442903887011250214) (lf 893035) (lf 893035)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 15301640268) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453701) (lf 8486529217773582450784) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911055) (lf 936849889374634032) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155211) (lf 126453166161960) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 8634058096983858167836) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 7674566185375712411656) (lf 1695947) (lf 1695947)) (lf 1941693)) (node (node (lf 10403094675) (lf 981894675969933323) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 102259682132020) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794207) (lf 7305658327697637818380) (lf 1794207) (lf 1794207)) (lf 3178785)) (node (node (lf 2214846491) (lf 426024) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 8634103149472806371386) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726957799) (lf 7674737332057157451802) (lf 135805726957799) (lf 135805726957799)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 12483354682) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035269) (lf 101166210785318) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007715) (lf 127556503666756) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 125351036878859) (lf 647215) (lf 647215)) (node (lf 4362477585) (lf 100060658843688) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229322158224) (lf 1044931879700398088) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3187075)) (node (node (lf 85771907383428) (lf 123151745466379) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 136347495612468) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345375905) (lf 5682272796012252938260) (lf 141302345375905) (lf 141302345375905)) (lf 3178801)) (node (node (lf 1318945) (lf 13422362676) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1008916274136842312) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076843046387410583718) (lf 7674728328156437577760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 15301927012) (lf 10000375941) (lf 10000375941)) (node (lf 15772115115) (lf 1053928081825529884) (lf 15772115115) (lf 15772115115)) (node (lf 99740291233317385788735498) (lf 5534689829625983565832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543)) (node (node (lf 7600842271574581133446) (lf 864793387331960843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 109956263641128) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 7674755336560062316552) (lf 14161584277) (lf 14161584277)) (lf 3293449)) (node (node (lf 50031738740763) (lf 1035951066443415563) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244511) (lf 981884780365316150) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442787) (lf 7305793440084505690132) (lf 15772442787) (lf 15772442787)) (lf 3244351)) (node (node (lf 1008911880453079184) (lf 126456051843126) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 126450683002956) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261412394) (lf 936849888569327652) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539307))) (node (node (node (lf 40134925950981) (lf 85767678558219) (lf 40134925950981) (lf 40134925950981)) (node (lf 846773498378748044) (lf 8043645193033766928412) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 100344827885064449117683724) (lf 6124994647185017716744) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 206716307161204)) (node (node (lf 10805715081) (lf 1053944574500093963) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 1026940568519524392) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 1044916486805815308) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227925)) (node (node (lf 18143888236557) (lf 1117021358502264843) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325111) (lf 8633941019886220738618) (lf 12819325111) (lf 12819325111)) (node (lf 1062977070778040484) (lf 891813891356016662) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211591)) (node (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 1053962166686400598) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893005) (lf 909828290939273254) (lf 893005) (lf 893005)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 14630469718) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 666607519896076296) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7315529777) (lf 7674728336952530599984) (lf 7315529777) (lf 7315529777))) (node (node (lf 1155085) (lf 100059182432263) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 8634085118581622439964) (lf 16040468655) (lf 16040468655)) (node (lf 1958095) (lf 7674584199774221926408) (lf 1958095) (lf 1958095)) (lf 17248936127)) (node (node (lf 12013723795) (lf 1117002666804314123) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1053944574500094004) (lf 16644513974) (lf 16644513974)) (node (lf 193520556802128) (lf 7453250294686092181516) (lf 193520556802128) (lf 193520556802128)) (lf 3178789)) (node (node (lf 4228112411) (lf 13422362664) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744801) (lf 1026926274868248640) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805324288167) (lf 7305658338692754096160) (lf 135805324288167) (lf 135805324288167)) (lf 3490135))) (node (node (node (lf 2483101701) (lf 13422911560) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508196) (lf 128658162139236) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15638077641) (lf 114361558278224) (lf 15638077641) (lf 15638077641)) (node (lf 679987) (lf 127556906319946) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 136347495333899) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 1035927976698888232) (lf 105564995960976) (lf 105564995960976)) (node (lf 123159329702032) (lf 891813890416492552) (lf 123159329702032) (lf 123159329702032)) (lf 3293443)) (node (node (lf 10256777031044682629126) (lf 136347495612427) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844155546) (lf 1117012562409111604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7181492323) (lf 7674566191972782178324) (lf 7181492323) (lf 7181492323)) (lf 3391797)) (node (node (lf 87046201075363972919820304) (lf 15033172020) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 1053952271081717832) (lf 5033746499) (lf 5033746499)) (node (lf 128108608659657) (lf 7674755349754201849888) (lf 128108608659657) (lf 128108608659657)) (lf 3424613))) (node (node (node (lf 13221798021) (lf 15704580202) (lf 13221798021) (lf 13221798021)) (node (lf 11879669901) (lf 85767007666204) (lf 11879669901) (lf 11879669901)) (node (lf 1053962173398212746) (lf 6124985639985762959368) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 7986798679)) (node (node (lf 3288473613) (lf 102263910137914) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461703188) (lf 1117002666804314152) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 65426780905495) (lf 5682263784414951669772) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 85232590957989897477251082) (lf 1117015860944044043) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148511) (lf 1053942375477067830) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134604257418382426180) (lf 7674755343157132083220) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375425)) (node (node (lf 2885984291) (lf 12482871354) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 1053962166686400588) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407411765419) (lf 1044943976207532068) (lf 131407411765419) (lf 131407411765419)) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 1026906486276390940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877562298508) (lf 8265042150715703230492) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1695823) (lf 7305586267904576503816) (lf 1695823) (lf 1695823)) (lf 17249018089)) (node (node (lf 14027071633) (lf 900825483422728203) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 1026943867054456872) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698504347) (lf 6272586616372495335436) (lf 14698504347) (lf 14698504347)) (lf 3227927)) (node (node (lf 10478164982626875817996) (lf 100066027552796) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292319) (lf 102260353368122) (lf 12819292319) (lf 12819292319)) (node (lf 1892455) (lf 7674737329858134196246) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 55528894275619) (lf 136352327729216) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 1117018059967332438) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941733) (lf 7305766428382346068006) (lf 1941733) (lf 1941733)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 15369281699) (lf 125357748158536) (lf 15369281699) (lf 15369281699)) (node (lf 127007486173379) (lf 9150593986731289870426) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927759) (lf 1044949473899970598) (lf 7449927759) (lf 7449927759))) (node (node (lf 109960357789828) (lf 100059182333963) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228259887) (lf 1035913683047907356) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 828747002958528520) (lf 7449731147) (lf 7449731147)) (lf 1007675)) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 100060658843700) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1044919785340747788) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 88521223348365) (lf 10469687324) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028256) (lf 1053944574500241466) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219142) (lf 1044923084815204378) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244363))) (node (node (node (lf 1597575) (lf 1105960) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 16643981398) (lf 127005338427555) (lf 127005338427555)) (node (lf 128106595147973) (lf 891789699885613068) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317387923504) (lf 1044949474571059248) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10537246853) (lf 109960491499572) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 105557411659816) (lf 16040452263) (lf 16040452263)) (node (lf 5436448841) (lf 7674593206973476683784) (lf 5436448841) (lf 5436448841)) (lf 140753999085758)) (node (node (lf 1220629) (lf 125351037075463) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1026930672914726964) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2105569) (lf 127555697999884) (lf 2105569) (lf 2105569)) (lf 3424553)) (node (node (lf 1319071) (lf 15301640232) (lf 1319071) (lf 1319071)) (node (lf 141300197695649) (lf 8634058116775067467840) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726941383) (lf 828759099197227040) (lf 135805726941383) (lf 135805726941383)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 14630838362) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 819740897712603164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 936857581996605510) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 1044949475510583358) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 100061329932299) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 102259682132008) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 1044939576281907208) (lf 1794259) (lf 1794259)) (lf 3482023)) (node (node (lf 100065692762246) (lf 1053962166686400523) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685107357) (lf 8412553067204515938358) (lf 12685107357) (lf 12685107357)) (node (lf 15772459235) (lf 828753600833699860) (lf 15772459235) (lf 15772459235)) (lf 3522871)) (node (node (lf 106113677893777) (lf 102266795671606) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624713411) (lf 9150566955237920948296) (lf 13624713411) (lf 13624713411)) (node (lf 128108541542600) (lf 1044926384021225508) (lf 128108541542600) (lf 128108541542600)) (lf 3424615))) (node (node (node (lf 319495) (lf 85770966990876) (lf 319495) (lf 319495)) (node (lf 12685025445) (lf 8043600157037493141532) (lf 12685025445) (lf 12685025445)) (node (lf 51132458688581) (lf 7305577260705321746440) (lf 51132458688581) (lf 51132458688581)) (lf 16712130743)) (node (node (lf 3288604689) (lf 981886982677020730) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 126450682921000) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040009) (lf 6493920523659648335884) (lf 2040009) (lf 2040009)) (lf 3211535)) (node (node (lf 120409073885339) (lf 1053967666459263076) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 9150566945342316298294) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474425509) (lf 1044919786011836438) (lf 128108474425509) (lf 128108474425509)) (lf 3522881)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 1035953265466703948) (lf 13490495683) (lf 13490495683)) (node (lf 1062978719843958954) (lf 7305703377987562766374) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539313)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 30239321546787) (lf 704588) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177416278150) (lf 8634112174264247173210) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407411994831) (lf 7674737340853250474026) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 221195) (lf 5100601355) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 8265123215508996046876) (lf 7449468971) (lf 7449468971)) (node (lf 1712335) (lf 828750301493461000) (lf 1712335) (lf 1712335)) (lf 1711434936395595868)) (node (node (lf 3422740499) (lf 1116998268757737483) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 1116992771199516724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843407) (lf 828752500785184780) (lf 1843407) (lf 1843407)) (lf 3375389)) (node (node (lf 846763051944411276) (lf 126454307012636) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421873) (lf 8634058113476532584506) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 7674611231267590848538) (lf 131407277777123) (lf 131407277777123)) (lf 3457357))) (node (node (node (lf 1335443) (lf 1138740) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 128657491050586) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512009) (lf 101165808181280) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 127556101013566) (lf 974947) (lf 974947))) (node (node (lf 253963) (lf 9060401204) (lf 253963) (lf 253963)) (node (lf 35737416572945) (lf 123151745187880) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223377) (lf 828759097586614280) (lf 6510223377) (lf 6510223377)) (lf 17249018049)) (node (node (lf 1243022085866012676) (lf 128649974611979) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 105016045559979) (lf 125351037075508) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248821457) (lf 1044943974596919308) (lf 17248821457) (lf 17248821457)) (lf 3244331)) (node (node (lf 12819095703) (lf 12214255668) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545760) (lf 9150611986836148224064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266394310) (lf 127555698163744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 15772016811) (lf 981870486713860124) (lf 15772016811) (lf 15772016811)) (node (lf 58829174300739) (lf 5682227753418909384712) (lf 58829174300739) (lf 58829174300739)) (node (lf 991349) (lf 1044949476047454278) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 1053942377691824182) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1053944574500093992) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 7674737322161552801800) (lf 14698569875) (lf 14698569875)) (lf 3211529)) (node (node (lf 32437673631771) (lf 1026943869403299936) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 900819986133090358) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 936849887495585812) (lf 15504007363) (lf 15504007363)) (lf 3506491)) (node (node (lf 1008894837821505680) (lf 119858981978166) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14161600707) (lf 119852807929932) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 1044931881579446308) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 1368199) (lf 864776894657298443) (lf 1368199) (lf 1368199)) (node (lf 15906250893) (lf 8043618171436002656284) (lf 15906250893) (lf 15906250893)) (node (lf 44535388872717) (lf 8781316786604770230280) (lf 44535388872717) (lf 44535388872717)) (lf 2039929)) (node (node (lf 10805715085) (lf 1026922978950807610) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 128649974693928) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388745191374922) (lf 7305577262904345001996) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 1053968765970890854) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 8043645209526441345082) (lf 12953575583) (lf 12953575583)) (node (lf 128108474179749) (lf 7674593214670058078230) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 12013854883) (lf 12885524544) (lf 12013854883) (lf 12013854883)) (node (lf 13490495621) (lf 1117021358502264908) (lf 13490495621) (lf 13490495621)) (node (lf 7315742821) (lf 855785095410728998) (lf 7315742821) (lf 7315742821)) (lf 3473779)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105931) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 15435874380) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 8634103170363527299168) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911023) (lf 127555698294832) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 128649974317067) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 9150566931048665137180) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1044923083607244808) (lf 16040714443) (lf 16040714443)) (lf 17181802684)) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 102260353220660) (lf 12886417590) (lf 12886417590)) (node (lf 123159933730974) (lf 7453232280287582666764) (lf 123159933730974) (lf 123159933730974)) (lf 3211553)) (node (node (lf 2214846487) (lf 12214255656) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 8043681241621995257920) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 7305649331493499338784) (lf 131407277777095) (lf 131407277777095)) (lf 3244369))) (node (node (node (lf 1089541) (lf 12483387450) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 128657893703776) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 101166210834470) (lf 15638012101) (lf 15638012101)) (node (lf 1007667) (lf 936857586492899398) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 126450682724363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681310224) (lf 100061329932328) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 114912791167120) (lf 8781442887394336833544) (lf 114912791167120) (lf 114912791167120)) (lf 3195139)) (node (node (lf 47830836371475) (lf 126450683002891) (lf 47830836371475) (lf 47830836371475)) (node (lf 102816351084699) (lf 1008926169741606964) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 7674521155976508391444) (lf 1859683) (lf 1859683)) (lf 3244337)) (node (node (lf 53330676293661) (lf 622644) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 1026930672914759752) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 7453376406470775062560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 819740897712701468) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314768067) (lf 5682263782215928414216) (lf 129207314768067) (lf 129207314768067)) (lf 8121147495)) (node (node (lf 1187857) (lf 900822189384204346) (lf 1187857) (lf 1187857)) (node (lf 837769598262853778) (lf 981894675969933352) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1613973) (lf 1044949471886704648) (lf 1613973) (lf 1613973)) (lf 3326217)) (node (node (lf 50031738707987) (lf 1053965467167572064) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 1008906378532192310) (lf 35738356211759) (lf 35738356211759)) (node (lf 8634112179769926238370) (lf 7674728321559367811092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277119)) (node (node (lf 1008911880453062800) (lf 128655075131446) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8338874188302428700867) (lf 1008926169741606988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288167125515646877738) (lf 127555698196516) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 981870486713761803) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062952877965000868) (lf 8265006121918684200988) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100344827939109294114947084) (lf 6493929528659879837704) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 25233924212)) (node (node (lf 11879456905) (lf 1053944576715079738) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1035947767908483112) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388194831515674) (lf 8781316788803793485836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3277077)) (node (node (lf 15944730714125) (lf 1117021359777448042) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 900822185156345914) (lf 12819325103) (lf 12819325103)) (node (lf 1044961022799544484) (lf 936849887629803542) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227975)) (node (node (lf 8338730055520019054755) (lf 125357211287616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 1026943867054456918) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315693645) (lf 936849888703545382) (lf 7315693645) (lf 7315693645)) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 10469212167) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 15033172054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 891787500862357512) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317522370640) (lf 8781532981377116962864) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9887580933094851559428) (lf 100064886702132) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 9150593952646429409308) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 1044925282630533128) (lf 1712209) (lf 1712209)) (lf 2023663)) (node (node (lf 14161207443) (lf 1117002668079775816) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 105558217064500) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556802080) (lf 828759097855049740) (lf 193520556802080) (lf 193520556802080)) (lf 3162407)) (node (node (lf 4228112407) (lf 622632) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 1026926274868330560) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608413863) (lf 7674593220167616217120) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 622599) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 136354743648356) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027399305) (lf 114361558327376) (lf 14027399305) (lf 14027399305)) (node (lf 111830139851395718072385586) (lf 127557308973136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 837769590141796363) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 1053942375476805672) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 936849886690279432) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 1026940570868416602) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846779546229620890) (lf 1035951066443415604) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913024067) (lf 1044923084412551188) (lf 6913024067) (lf 6913024067)) (lf 3424565)) (node (node (lf 10625756967207516225552) (lf 15301640244) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570617411) (lf 1117002666804428872) (lf 5570617411) (lf 5570617411)) (node (lf 136904835915977) (lf 1044949473497317408) (lf 136904835915977) (lf 136904835915977)) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 15704342539) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906250923) (lf 85767678754844) (lf 15906250923) (lf 15906250923)) (node (lf 8634058124478159274122) (lf 6493920521460625080328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986798647)) (node (node (lf 5435957261) (lf 102263641784378) (lf 5435957261) (lf 5435957261)) (node (lf 11363716796102272647188) (lf 5771984936) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1540295949585891398) (lf 5903624713299868942348) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3260685)) (node (node (lf 85232590957989897410068490) (lf 1035953265466703883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 1116992771199778870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604257418382426148) (lf 1044949472692011028) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408193)) (node (node (lf 2886000675) (lf 12482953274) (lf 2886000675) (lf 2886000675)) (node (lf 55530505183301) (lf 1117012562409111628) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 1044949473765752868) (lf 129207851638955) (lf 129207851638955)) (lf 3408241))) (node (node (node (lf 9740205152083120300038) (lf 1035913683047514123) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877964951692) (lf 85767678951452) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (lf 16712016057)) (node (node (lf 14027202705) (lf 105558217064459) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 1035951066443415592) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 7231817308207136849932) (lf 120410617757850) (lf 120410617757850)) (lf 3277079)) (node (node (lf 88521223397517) (lf 102265050841116) (lf 88521223397517) (lf 88521223397517)) (node (lf 7084410014100092207262) (lf 981886979388571706) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808365639) (lf 1044943975268007958) (lf 61029808365639) (lf 61029808365639)) (lf 3424585)) (node (node (lf 55528894308389) (lf 13422395464) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1117019159478976598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 7305793449980110340134) (lf 1957999) (lf 1957999)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 126457259802696) (lf 15369281669) (lf 15369281669)) (node (lf 927851487757353094) (lf 8486529214475047567450) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7449927727) (lf 1071984265803972646) (lf 7449927727) (lf 7449927727))) (node (node (lf 109960827576454) (lf 102258474024971) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 1053928081825824796) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7010456377123196321800) (lf 7449731143) (lf 7449731143)) (lf 1007725)) (node (node (lf 3422724115) (lf 1026926274868150283) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 100061329932340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 828750301761896460) (lf 6510321693) (lf 6510321693)) (lf 3244315)) (node (node (lf 720662262378037388) (lf 119857237147676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1441187619047604256) (lf 1026922976333447226) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219110) (lf 828753601236353050) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342667))) (node (node (node (lf 1204363) (lf 1138728) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 123159932829786) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 891789700288266252) (lf 14027399367) (lf 14027399367)) (node (lf 958563) (lf 1071984266475061296) (lf 958563) (lf 958563))) (node (node (lf 702640716170477700) (lf 5100699655) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040583343) (lf 109955995041832) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 1044926382142177288) (lf 6510223437) (lf 6510223437)) (lf 2105593)) (node (node (lf 29139004465171) (lf 125351037075467) (lf 29139004465171) (lf 29139004465171)) (node (lf 11585104751532957909018) (lf 5771984948) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843361) (lf 7305766414088694906892) (lf 1843361) (lf 1843361)) (lf 3457321)) (node (node (lf 10671579287) (lf 15435874344) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 9150566950839874437184) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726941351) (lf 7305703374689027883040) (lf 135805726941351) (lf 135805726941351)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 14630469643) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 864776894657396764) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033081294923) (lf 936857582399258694) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859763) (lf 7674737355146901635140) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 1008906381149601846) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 102260353220648) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 7674728314962298044424) (lf 1728707) (lf 1728707)) (lf 3514795)) (node (node (lf 100066162565254) (lf 1053962168901124186) (lf 100066162565254) (lf 100066162565254)) (node (lf 1581245) (lf 9150422830154240180278) (lf 1581245) (lf 1581245)) (node (lf 15369789635) (lf 7305658332095684329492) (lf 15369789635) (lf 15369789635)) (lf 3359035)) (node (node (lf 123705863938193) (lf 105565330604086) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161584323) (lf 8412724213885960978504) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 828755800930730020) (lf 136355080093896) (lf 136355080093896)) (lf 3457383))) (node (node (node (lf 581639) (lf 85765396856843) (lf 581639) (lf 581639)) (node (lf 11879620749) (lf 8264961085922410414108) (lf 11879620749) (lf 11879620749)) (node (lf 42336231399437) (lf 7453151213295266594824) (lf 42336231399437) (lf 42336231399437)) (lf 2023655)) (node (node (lf 5436088337) (lf 1008908580172857402) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 128649974612008) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950537) (lf 828743704692031500) (lf 16711950537) (lf 16711950537)) (lf 3244303)) (node (node (lf 120409073868947) (lf 1117018060974129252) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575611) (lf 8412724203990356328502) (lf 12953575611) (lf 12953575611)) (node (lf 125909316706469) (lf 7305631311597431685142) (lf 125909316706469) (lf 125909316706469)) (lf 3547567)) (node (node (lf 12013838499) (lf 128655343566906) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 1053967664244621388) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071985919098699946) (lf 7674638259462424887334) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 14630469708) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035941177349128326) (lf 9150621008329054142554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943823) (lf 7674755355251759988778) (lf 16040943823) (lf 16040943823))) (node (node (lf 352267) (lf 123154362794024) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8412697168098940895260) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 7231844327605877866504) (lf 16040730831) (lf 16040730831)) (lf 2105581)) (node (node (lf 5570224147) (lf 109960491614280) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 864793387331960884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843359) (lf 1044925282898968588) (lf 1843359) (lf 1843359)) (lf 3391773)) (node (node (lf 846764701413179532) (lf 128653330300956) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421857) (lf 9150566947541339553850) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 936849887898239002) (lf 128108608643271) (lf 128108608643271)) (lf 3490125))) (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 136354072559706) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595147913) (lf 936836691678330912) (lf 128106595147913) (lf 128106595147913)) (node (lf 974931) (lf 891820490707484740) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 5771788299) (lf 385055) (lf 385055)) (node (lf 4362477609) (lf 126450682724392) (lf 4362477609) (lf 4362477609)) (node (lf 101553310987325458780586000) (lf 7305703361494888349704) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17248821441)) (node (node (lf 10537312403) (lf 128652189450316) (lf 10537312403) (lf 10537312403)) (node (lf 105016045559963) (lf 126450682921012) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101206689) (lf 8781559983183671934988) (lf 15101206689) (lf 15101206689)) (lf 3260715)) (node (node (lf 1302679) (lf 12482723892) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595480224) (lf 109956934762568) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870068535266394278) (lf 7305766425083811184672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473761))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 12550758563) (lf 1008892084880736284) (lf 12550758563) (lf 12550758563)) (node (lf 99739700883462732043010058) (lf 7674476113383164837896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 1071984268622544976) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 1116992771199516683) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 105558217064488) (lf 12282388627) (lf 12282388627)) (node (lf 1728709) (lf 1044943974328483848) (lf 1728709) (lf 1728709)) (lf 3227913)) (node (node (lf 32437539397651) (lf 1026943867054456843) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 8043681236124437119030) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 127555698065428) (lf 15504007331) (lf 15504007331)) (lf 3522875)) (node (node (lf 1008911880453079196) (lf 123157516910646) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15235342531) (lf 123151745466444) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176133265261609034) (lf 891813892295540772) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387))) (node (node (node (lf 1630343) (lf 85770967285788) (lf 1630343) (lf 1630343)) (node (lf 12684927117) (lf 8264979100320919928860) (lf 12684927117) (lf 12684927117)) (node (lf 59928820162573) (lf 5682272789415183171592) (lf 59928820162573) (lf 59928820162573)) (lf 206716307161204)) (node (node (lf 11879456909) (lf 1035930175722176523) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 136347495612456) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388745191374874) (lf 7453151215494289850380) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178773)) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 8412580091001303466042) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307497435301) (lf 7305703369191469744150) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)) (node (node (lf 15235080355) (lf 12885606464) (lf 15235080355) (lf 15235080355)) (node (lf 125907571875973) (lf 1026940568519524438) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742797) (lf 882806693175001126) (lf 7315742797) (lf 7315742797)) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 1106053) (lf 1106053)) (node (lf 30239724199971) (lf 15704342604) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453641) (lf 9150612004428334268512) (lf 44535120453641) (lf 44535120453641)) (node (lf 1076488969238724782) (lf 7305766433879904206896) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1400971) (lf 128652189450280) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 1695943) (lf 828752500516749320) (lf 1695943) (lf 1695943)) (lf 17249001711)) (node (node (lf 14161191059) (lf 1008916274136809483) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 981886979388424244) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 1044926382410612748) (lf 1843297) (lf 1843297)) (lf 3244321)) (node (node (lf 4228128799) (lf 12482723880) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 981890277923455040) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 1044925284241145888) (lf 131407277777063) (lf 131407277777063)) (lf 3342673))) (node (node (node (lf 872488965) (lf 12885426187) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 136354475212896) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490495625) (lf 127554489901094) (lf 13490495625) (lf 13490495625)) (node (lf 811091) (lf 127556637884486) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 126453166161972) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 981884780365135912) (lf 12953460911) (lf 12953460911)) (node (lf 123159329751184) (lf 855785093397463048) (lf 123159329751184) (lf 123159329751184)) (lf 3227907)) (node (node (lf 47832447049751) (lf 128649974693899) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844221098) (lf 1026940568519524404) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913040483) (lf 6125012668180596998164) (lf 6913040483) (lf 6913040483)) (lf 3309873)) (node (node (lf 10625612834976808796176) (lf 704564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 1053952271081635912) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674737335355692335136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 11074183301) (lf 15436177510) (lf 11074183301) (lf 11074183301)) (node (lf 11879669925) (lf 837755296490618908) (lf 11879669925) (lf 11879669925)) (node (lf 981897982089117834) (lf 5903624711100845686792) (lf 981897982089117834) (lf 981897982089117834)) (lf 8121147479)) (node (node (lf 1140957193) (lf 102259682131975) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 1008916274136809512) (lf 29140480991253) (lf 29140480991253)) (node (lf 14094467220) (lf 1071984263790706696) (lf 14094467220) (lf 14094467220)) (lf 3178765)) (node (node (lf 85231410240267290920763402) (lf 1053965465221333003) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 1026920777310109750) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 7674737328758622568468) (lf 1876069) (lf 1876069)) (lf 3309887)) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1026940568519524428) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 1071957877390688292) (lf 131407411962059) (lf 131407411962059)) (lf 3309935))) (node (node (node (lf 9740061023700435124228) (lf 1008892087498440732) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280492531852) (lf 900805692481929244) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 100344827939107644646129676) (lf 828744803935240200) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16712130793)) (node (node (lf 14026940553) (lf 1116994970222805003) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 1053962166686400552) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569931) (lf 7305586270103599759372) (lf 14698569931) (lf 14698569931)) (lf 3162391)) (node (node (lf 18143888187405) (lf 10469310492) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 1062975421309026468) (lf 127555698081814) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260743)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1035953265466703958) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726117) (lf 127555698212902) (lf 15906726117) (lf 15906726117)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 15301640278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142137864) (lf 891787501265010696) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 202317522370608) (lf 7674737344151785357360) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 81000833945388945089052676) (lf 102263909990452) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 44535523156041) (lf 828753600028393480) (lf 44535523156041) (lf 44535523156041)) (lf 16577847487)) (node (node (lf 12013756563) (lf 9328836684) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 105558888153140) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401323032608) (lf 7305703363693911605260) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211559)) (node (node (lf 10805829787) (lf 704552) (lf 10805829787) (lf 10805829787)) (node (lf 106115557105825) (lf 8265123235300205346880) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 1044926383752790048) (lf 131407143526599) (lf 131407143526599)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 1105996) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 136354877866086) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 15570763899) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023651) (lf 130857454469230) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 837769595577647158) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 1116992771199516712) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 127555697967112) (lf 6107619411) (lf 6107619411)) (lf 3326211)) (node (node (lf 100615985488019) (lf 1026940568519524363) (lf 100615985488019) (lf 100615985488019)) (node (lf 855786745484361882) (lf 1117015860944044084) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913024035) (lf 7305649324896429572116) (lf 6913024035) (lf 6913024035)) (lf 3473717)) (node (node (lf 106113677910173) (lf 15435874356) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644359235) (lf 8265123239698251857992) (lf 6644359235) (lf 6644359235)) (node (lf 136904835899593) (lf 828753601907441700) (lf 136904835899593) (lf 136904835899593)) (lf 3506533))) (node (node (node (lf 1105927) (lf 15704612970) (lf 1105927) (lf 1105927)) (node (lf 12684976293) (lf 981870486713958428) (lf 12684976293) (lf 12684976293)) (node (lf 44535388921925) (lf 828743704423596040) (lf 44535388921925) (lf 44535388921925)) (lf 7986667575)) (node (node (lf 2214731785) (lf 102260353220619) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461588500) (lf 119852807847976) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1540295949585891350) (lf 6051198665889813790732) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3293453)) (node (node (lf 102815008792731) (lf 1035953267949748324) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 8265123229802647207990) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13134604253569890156580) (lf 8781587009179482718228) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3440961)) (node (node (lf 3422871587) (lf 119859250413626) (lf 3422871587) (lf 3422871587)) (node (lf 42336097181701) (lf 1026943867054456908) (lf 42336097181701) (lf 42336097181701)) (node (lf 1071986469458690250) (lf 1071984265669754916) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441009))) (node (node (node (lf 79174032212100) (lf 1053928081825431563) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 981870486714155036) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 1044917586049024008) (lf 5436465223) (lf 5436465223)) (lf 1153058410315186360)) (node (node (lf 7674638256168252833928) (lf 105558888153099) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 1053965465221333032) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 7305604284502109274124) (lf 6510321755) (lf 6510321755)) (lf 3293463)) (node (node (lf 103914654638235) (lf 105563585773596) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 1008908577555447866) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 1044949472826228758) (lf 56631493189671) (lf 56631493189671)) (lf 3490121)) (node (node (lf 55528088969221) (lf 13422477384) (lf 55528088969221) (lf 55528088969221)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 7674728331454972461094) (lf 7449960551) (lf 7449960551)) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 125355399856260) (lf 128656283091016) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 8634103167064992415834) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 7305703380186586021930) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1138699) (lf 102263909990440) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1116978477548535836) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 7305604282303086018568) (lf 14027448523) (lf 14027448523)) (lf 1007709)) (node (node (lf 5570207763) (lf 1035933474257109003) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 981884780365135924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 7305631306099873546252) (lf 6241755165) (lf 6241755165)) (lf 3277083)) (node (node (lf 846764701413228692) (lf 123155772080156) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 8265123232001670463546) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238163494748198) (lf 7231889373497756303386) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375437))) (node (node (node (lf 1335435) (lf 425991) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 125358956118106) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035271) (lf 936830094205911060) (lf 128107132035271) (lf 128107132035271)) (node (lf 958547) (lf 891817192172601406) (lf 958547) (lf 958547))) (node (node (lf 253969) (lf 5100699659) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 5100699688) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 828755799051681800) (lf 5436448785) (lf 5436448785)) (lf 2105569)) (node (node (lf 10182836931262867980292) (lf 125353654517836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104749883086422042) (lf 119852807847988) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17248821457) (lf 7453376395475658784780) (lf 17248821457) (lf 17248821457)) (lf 3162411)) (node (node (lf 12819095707) (lf 15704342568) (lf 12819095707) (lf 12819095707)) (node (lf 7121298999747529801888) (lf 8412724209487914467392) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407143297191) (lf 891813892027105312) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 14630871130) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 85767007567900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 127557308424272) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 1044943978355015748) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1026920779927552054) (lf 1433735) (lf 1433735)) (node (lf 3959840787) (lf 981886979388424232) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 1044942874816839688) (lf 1728659) (lf 1728659)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 1117012562409111563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559197) (lf 864791189114060854) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 7674593213570546450452) (lf 15369789603) (lf 15369789603)) (lf 3391803)) (node (node (lf 123708011454621) (lf 109963377180726) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235326147) (lf 8634085142770878251080) (lf 15235326147) (lf 15235326147)) (node (lf 136355080077512) (lf 828759099465662500) (lf 136355080077512) (lf 136355080077512)) (lf 3359083))) (node (node (node (lf 1122439) (lf 837755296490422283) (lf 1122439) (lf 1122439)) (node (lf 15906250917) (lf 8412535038512355262492) (lf 15906250917) (lf 15906250917)) (node (lf 51132727140421) (lf 7674512142180183867400) (lf 51132727140421) (lf 51132727140421)) (lf 2023607)) (node (node (lf 5436219409) (lf 1008908580441292858) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 119852807929896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644833480) (lf 7010429357724455305228) (lf 16644833480) (lf 16644833480)) (lf 3260687)) (node (node (lf 6862900449933387776138) (lf 1117018059967332363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575607) (lf 9150611981338590085174) (lf 12953575607) (lf 12953575607)) (node (lf 130307766132933) (lf 828753600967917590) (lf 130307766132933) (lf 130307766132933)) (lf 3457347)) (node (node (lf 15235063971) (lf 136351925076026) (lf 15235063971) (lf 15235063971)) (node (lf 15369543875) (lf 1117018059967332428) (lf 15369543875) (lf 15369543875)) (node (lf 1941613) (lf 1044931881713664038) (lf 1941613) (lf 1941613)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 15033172044) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 9150639022727563657306) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 891813893100847152) (lf 16040943791) (lf 16040943791))) (node (node (lf 614411) (lf 125353654517800) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 8486484144393913319452) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (lf 2105533)) (node (node (lf 10134659219) (lf 981894675969933319) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 900822184887795764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794255) (lf 828753600296828940) (lf 1794255) (lf 1794255)) (lf 3522845)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8412724206189379584058) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 127555698114586) (lf 128108608643239) (lf 128108608643239)) (lf 3178833))) (node (node (node (lf 1597603) (lf 12214951990) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 125359358771296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 127554087247904) (lf 14027399365) (lf 14027399365)) (node (lf 974899) (lf 936856486981271620) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 123154362794036) (lf 647199) (lf 647199)) (node (lf 3288670225) (lf 864791188308672552) (lf 3288670225) (lf 3288670225)) (node (lf 123159329751240) (lf 7674638242969750470664) (lf 123159329751240) (lf 123159329751240)) (lf 3162371)) (node (node (lf 10537312389) (lf 136347495530507) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 136347495530548) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248821409) (lf 1044949472155140108) (lf 17248821409) (lf 17248821409)) (lf 3309867)) (node (node (lf 1564831) (lf 12885426228) (lf 1564831) (lf 1564831)) (node (lf 9445602264933327044768) (lf 981894675969966152) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8781695141208057757862) (lf 7305793446681575456800) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 15033524320) (lf 13221568645) (lf 13221568645)) (node (lf 15771984035) (lf 1026906483658653724) (lf 15771984035) (lf 15771984035)) (node (lf 99740291179273090748661770) (lf 1044912088490803208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 958517)) (node (node (lf 1695919) (lf 1116992772475125814) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 981890277923356712) (lf 12550824099) (lf 12550824099)) (node (lf 1728661) (lf 8781541966586139164680) (lf 1728661) (lf 1728661)) (lf 3260681)) (node (node (lf 50031738724379) (lf 1035951068658057312) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 9150485880549023481910) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442819) (lf 7674701299961603538964) (lf 15772442819) (lf 15772442819)) (lf 3162431)) (node (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 125351037157452) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133265261609002) (lf 909828290805055524) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506539))) (node (node (node (lf 1122313) (lf 85767007469579) (lf 1122313) (lf 1122313)) (node (lf 15906152589) (lf 8412553052910864777244) (lf 15906152589) (lf 15906152589)) (node (lf 100344827939109294114947140) (lf 6051207670890045292552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 206716307161204)) (node (node (lf 14026940557) (lf 1035930178205564986) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 1008926169741606952) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 7674512144379207122956) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195157)) (node (node (lf 18143888236565) (lf 1117019160754192486) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 8486367067296275890234) (lf 105015911309471) (lf 105015911309471)) (node (lf 1062977070778040516) (lf 7674638250666331865110) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162439)) (node (node (lf 12013887651) (lf 119859653066816) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 1035947767908483158) (lf 15369543813) (lf 15369543813)) (node (lf 893029) (lf 891813892429758502) (lf 893029) (lf 893029)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 9060401163) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 16643981388) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 666607519493423112) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 7305793455477668479024) (lf 7449747505) (lf 7449747505))) (node (node (lf 1663115) (lf 136348770959400) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 8486511165991677591580) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 7305649318299359805448) (lf 16040714439) (lf 16040714439)) (lf 2105583)) (node (node (lf 10403111059) (lf 1053952271081603083) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 1008908577555300404) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 7305676342096147333132) (lf 53332555735073) (lf 53332555735073)) (lf 3277089)) (node (node (lf 2080595991) (lf 12885426216) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 1008911876090331200) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805324288199) (lf 828753601639006240) (lf 135805324288199) (lf 135805324288199)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 13422878792) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 126459138850916) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 127555160989744) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 936859785516154954) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 128649974415371) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 1026920777309929512) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322158224) (lf 882806691161735176) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3260675)) (node (node (lf 10256632915856606773254) (lf 136348502523990) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855787295844221082) (lf 1035947767908483124) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 1044919785877618708) (lf 7181475939) (lf 7181475939)) (lf 3375413)) (node (node (lf 10625756950164884652048) (lf 14630469684) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033730115) (lf 1117002666804346952) (lf 5033730115) (lf 5033730115)) (node (lf 136904835916005) (lf 1044943975939096608) (lf 136904835916005) (lf 136904835916005)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 15704342535) (lf 13221666949) (lf 13221666949)) (node (lf 12685025451) (lf 864776894657495068) (lf 12685025451) (lf 12685025451)) (node (lf 1053955576127045770) (lf 6051198663690790535176) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8121147447)) (node (node (lf 2214731789) (lf 102259682131979) (lf 2214731789) (lf 2214731789)) (node (lf 1387172460461703204) (lf 1026930672914726952) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 47834326425623) (lf 5534689831825006821388) (lf 47834326425623) (lf 47834326425623)) (lf 3195149)) (node (node (lf 85232590831888008332066826) (lf 1117015861950873696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1026920777310191670) (lf 34638576148527) (lf 34638576148527)) (node (lf 55531981545509) (lf 1044943975133790228) (lf 55531981545509) (lf 55531981545509)) (lf 3350935)) (node (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (node (lf 42336097181763) (lf 1035947767908483148) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407411962027) (lf 7674737337554715590692) (lf 131407411962027) (lf 131407411962027)) (lf 3342703))) (node (node (node (lf 9740205138888510980100) (lf 1008892084880637963) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877965000844) (lf 8043681221830785957916) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 100344827939109294114897932) (lf 7231799291609604079624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16712130745)) (node (node (lf 11879587985) (lf 1116994971498381370) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 1117012562409111592) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569883) (lf 6125012663782550487052) (lf 14698569883) (lf 14698569883)) (lf 3211543)) (node (node (lf 51129505521685) (lf 10469408796) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819292335) (lf 8265042167208377647162) (lf 12819292335) (lf 12819292335)) (node (lf 1062977070777794724) (lf 7674728322658879438870) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3293511)) (node (node (lf 55528088969251) (lf 128655746220096) (lf 55528088969251) (lf 55528088969251)) (node (lf 56630687899719) (lf 1053967664244621398) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941739) (lf 1071957877524906022) (lf 1941739) (lf 1941739)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 10469212171) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 15435874390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 909801899371872264) (lf 114912455614661) (lf 114912455614661)) (node (lf 1657385143260282928) (lf 1044943977012838448) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9887797105876965343236) (lf 105557411659787) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 100059182432296) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 7231871349203642138632) (lf 6510223439) (lf 6510223439)) (lf 2023615)) (node (node (lf 14161240211) (lf 123154362794060) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1008911876090232884) (lf 1531963) (lf 1531963)) (node (lf 1585320401323032608) (lf 891813890684928012) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227943)) (node (node (lf 10805829783) (lf 14630469672) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 8412697187890150195264) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526567) (lf 7305676353091263610912) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 622603) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 136355146301546) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638012041) (lf 936856482484977732) (lf 15638012041) (lf 15638012041)) (node (lf 2023635) (lf 7674737351848366751806) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 864791188308672523) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 864793387331960872) (lf 3959857203) (lf 3959857203)) (node (lf 5839151171) (lf 1071957875511640072) (lf 5839151171) (lf 5839151171)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 1026940571136852058) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559227) (lf 1117018059967332404) (lf 12953559227) (lf 12953559227)) (node (lf 7181459523) (lf 7674584206371291693076) (lf 7181459523) (lf 7181459523)) (lf 3522869)) (node (node (lf 123705863954589) (lf 15704342580) (lf 123705863954589) (lf 123705863954589)) (node (lf 97322144410151951708749891) (lf 8486484168583169130568) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1117020816129425608) (lf 7305658340891777351716) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539301))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 11476967565) (lf 1008892084880834588) (lf 11476967565) (lf 11476967565)) (node (lf 51132727140427) (lf 7010429355525432049672) (lf 51132727140427) (lf 51132727140427)) (lf 2040055)) (node (node (lf 3288473609) (lf 102263910219834) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 123151745384488) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 6124985642184786214924) (lf 1843401) (lf 1843401)) (lf 3326221)) (node (node (lf 102814874558611) (lf 1053967666190827620) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732417495893667069982) (lf 8412697182392592056374) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13134604257418382180388) (lf 6051225692985136201750) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3473729)) (node (node (lf 6644097059) (lf 123157785346106) (lf 6644097059) (lf 6644097059)) (node (lf 11953832472922519257092) (lf 1053965465221333068) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071986469458690218) (lf 828755801064947750) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457393))) (node (node (node (lf 900799099506311300) (lf 1116978477548142603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 1008892084881031196) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (lf 1007723)) (node (node (lf 1204243) (lf 981890277923356683) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1053967664244621352) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 7453178237092054122508) (lf 6241869901) (lf 6241869901)) (lf 3326231)) (node (node (lf 86322065875085) (lf 109961632350236) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 1026922976333365306) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 6125039693076896153626) (lf 61029808136231) (lf 61029808136231)) (lf 3162443)) (node (node (lf 55528894275589) (lf 119860189937736) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8486511200076538052698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 7674737338654227218470) (lf 7449960527) (lf 7449960527)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p28762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c1bf82b280fb01a40cf807c9e6f066403182e31e6d3e3e02480e91cf93e362b583f09e8b3d141b04f8b834614940e54f898a4a0732206c06d08193e1e1a083388eab03e425943af8f4e1d521d3c3af0d1e0e9a751c19b1db91e163ab87848e43013475147018ffe1c0235cc0130d721c827c2c101026d3e0e13c8f8181da0ae27bfc09303523dd27bec1fb1cc53dee0cf80d08e531ca41234f7980ce013404046e7892a16d2059c6e7016539fe0268e7e9eef03ec24480d09eeb03ec35fc48b01a104fe35f809e80fb04fc00c807c9ee70a6415c46f38fa61bca7b8c76f0d911aee02f808f0d763d5a7b7c7e30eca1d8c1c34f6d80d6109c2cd840a9ea30ee47a84ef39de602ca768c2871da11e0640087809ed7025414980d088b3025c22c46e180be02cc37087ff0d9201e40028f4a9ed303dc0e54ef581663bd409c445b812e116a7b3c06b052a03427b2c41709593d860cc808b1ec13d8e1718edc9ec30424171813a9ebf00d404f4f5d817a0ae27adc6cd0e553d5e23d805f07723d5a7acc05f1eaf10541fe46e581661b9436680789eab14b425b46eb8dd602ca7a9c05f02713d462e584509e9f1b343c94f4d8dc202ca7a5ced304353d167a280b28fcf201c3f3863a9e93017c119803900e91cce36687329e8f037411a82811dbb017c77d87a70e42086400680051db93bee02f86d10dfa3bea779cef304393d1637387538fa61d4a770c01301663b84359472f8f4e1cba7a1c10f1e81050e03481429e8301a40d681408edb1fbc3b647798eae1de278bc38f05711afe35f80b28dc71b8c0594ee3864202cc7718154824f00dc02f80dd02de01dc78b81269e7f3ca41c34f3d9e1a06d2774c1e11dd13cee02f80d5013601dc79cc6cd0db13cde084813684870c841214f3589fa12f42764ec980d63b22797c0cb1e5d3cce04682428e8f201c3a34f3180be03740c981b5026e1be438a4f2f81720ae2796c0f705711e563ca87570dbd3cae14a82b89e531fd43ae46b98f4e1ae2793c295044d19be3378f258d161fcc40388048e4b1f843924ecd81663b3403b4ec9852a3b22791c4b90a351e76403879c9e43109c2594f1f855a0e023fac7f70fe91ba637480b29e3b193c15f82d89e37071c1d64f19857e0b5a78bc6ef10021b2a78ac48d01a13c2e3278f0a9e2701a40d582f3027d3c2e15f8f0a9e230914394c0b31dc21ca2393c7ff0e4d3a860268ea09e1f076c2bf821e8e3f1fbc38f4f0d8e2a1b363f786cc9e0f018c11a8f06827701840598ef502753c2e16b8eb706491d1640887449e1303e429681d09e0f00dc03a46d790021b5a732c63b0d1639943f24f058e3a3bfe40087289de73bcc38f4eef838e0ec238dc0631dfd1afe37087ff0da91aee3bc80b30d7e1baa358c71b0e421ac435d86c90eee3bba781c6e501653bbe77780788ee71fbc3b94f018e421e9c3bb4eff83b6086a77ec1091de13bee03a8003026d3be60268e789def025c24380d09de33bc405946f98fde1be277ac6f91de71fbc3724ef18dce1bec09b47358d761cd2777c00707f91bd63ff86f49ddb018401c80dd1dd701d40598ecd9d9a1b22774c2a100d60bc411347078fa61c1a76cced90e353b9e0cb81369dcb1ffc38d470390021c0a3b7c7ff0edd3b8e3818ee190021b8a76fc711036d3b7609b80751db71bd476cc7ff0d913b5e40086ee9d0b025c7424ed58d761c823e4c8070f913b4e39080b30d761ba20b5c09302d53b460ed821882d7045c0b54ecf856602cc3988ecd8ffe1b82765c06b05423b260f082268107019c04147df8c3a1b0e36187de9d8f01b41e084089007200c345407d81e201f23a1c09302d51b1e36387429d6f3adc3a24ec583d607b43244ec38ca619b2757ceaf0e891ce640387388d831fd4360875d07013b0615383809d771a2c28e8ebb10091b163d786c50ec20e0a75fc1e700613af61c182e90eb31d643a0c8110e813aee40387a89d7306cc1c14eb790221cda744c2d90e771a2c744873a9d6b0af410982e69d67197c3514eb18f461ec43a5479b90221e6a757c8110fe11fa631d879f0fee1fa23cbc8110f2d3ab63fb873a8ed30f7c00987690ffe1aba755c66d0a3212e63fa87f70f5512be25780bd09713aa6352867c9d4f12547404ea586ca0cda751c06701e601f2750c067087e020a74fc113026139c61e48e709d3b025c24783c908b53a6e1a0833a9d3302e405e85128e9f1ffc3a74e978d523a561a286929d2702f406681ca880b01b420246fb8fa61bea748c4071d1f16342cb86489d1b030c06480309d171a2c3dc8e898fee20220f3c1e503ce1922743c06d091e1012742c49108b53a0e24c80d09d03068c2894e7f81e239f6033807c9cf703c403fc067086a01fa0e9c0b7018a073a0e6c1d30172073273cc067087a0202294c5291cef122c25b4e7580ce10dc0404e7381ee0e7c15c4e71812e123c22a45318a621a4a293c5270d2539be3458381100a201c3ad4e6d86921a4a735c3470d2539a627f8681089217b4733c4eb0d161e6c732c8111005398e325866f0ab639863f987b7900e1eda72fc68109fe11242784e5d823e05a2338c64b0cae19c272dc4c5098e00c272cc68305860d341914e5783d20a6c1174e5589fa394e34084bd09d5106625084189ca317c4281846e9c9f084c11c466d8c9619b220cc3f70831) (ReplayFast.packedGroup 6 0x40a6312902911da40b61a08692a05340a4341808b011a22cc40182bf0e8a0c9a815c33f0d2540a632788b2a04f094419a50259de611ca811c78b0f41408647688b30f9f0afc1934625a03e179c3e78625125211ce047808908e518962f3808f011a1e2c810895b0bea25a433f85d30c4a1faa810c5e7203617dc4b4501b811e023480947cfa03e179c04780890f9e1e3480d501f8a0624a280ec7f50f95406e4948473894a11ca80cc08b011205e60d98178a02f3cd43cf90158fea19b2809c5370ba54046781800b0435403e04880eb01a140361e0842108093efe0da8fbf0135402e02980a4a01301541034f7187fa3dc403c46bf834603e435f5007807a018406b90050ffe1bd436a500582ea026a801c28306fe0d6a800c5490bb93ffe141837f0dd20ebc1ad4ffd81b21194020809e9ff700ec20983fd1a5b3dc403b4d279a5a15fc6934ff9809202927fbc299091a18527fac0930a161424068801f02d13fce27b8e5c9fe3026c7df81b69ceb03cc0278e749e9b066c1718136825708d47a6828703b600dc78381010d921b2c77287271dae3b4412382e30faa04aa7dcc5f51f713e5e2a88f968b4713a4289459d8b3a168c3244fef898613ea2a9c5530c913fb6135839c879b0f341e586489dc702341448ee28e53023414483210e513b6676c821a874b0a5c1c78fe2873b0e941ce86929fd71224203439787160e5c3494fe9833e05027f3c1d71e923b6410c4fe5885602027f1c0fb05713f4607b8fd09fc3108c203439b87361a4a7efc2df02893f7601a841708d601dc79c809c9fb703cc7854f139e26006473e4fd98a8615ba7ebc1ab052e0e3c179837a9fab13f43f24f7b80d23dea7e9c4e902b53f461ca82b89f9f09ac3494fcd835e0dea7e5c321033205527e4c38f052e0ae27e3c297035e3dd27dec1af1f793f162a485e29f870ed41fd4fc18bee09e27dfc6d70e251d9e24a840c877f0efc3b34fbd854a3a0a7ddc49508153ee62a185e29f6f3c340db4fb587823ece24a84049d6f3c6475b83229f6311ac04e4faf886a020a7d6c2df06f539e607a8e789f5705cc0944fa987e200bc1034fa7891210127d2c42308093e8e2c9840c9f4303ac259426d84de09b4349439387261a4a7cfc3c108093e5601783f09dbf1dfc76f4f858a4212da3ccc799036d3dde2bc840c9ecb05b40944f4d81be09fc7a64f61806e1bba6d9c47d1b653d7e1da83fc8a6314c40e842758bee09ca138c2750d2209c27acc5ef0f613d4e0da8799878e1c5231dc7990c753d460d581449e9b076401c82451eb601d27a5c5f704ed3d1e36c83c78de204a21e2c3c7078a192279dc0751db63b9a787c0f11e17012c73e4f01900a1ebc28c4ef38f1a2012186c05103063e52182c3050c820c32776cf0107f904fe044813e9d23018c7a54e5180c63bca408c06d1d211aee24086ba8d630194358480f83263bb2121c08d048520360708f649017023c7a84809851a3d82403c0651e1d049e08181269003022479d47ff83263e123fbc06d1eed1fbe0c98f528fdb064c7a347e188fa3d623ebc0891ebd1f563418f0a80f3017c03c407580be01d203bc05f00ed01ee02f807a8ba319fc2e845d38cfe174a2e7c67f0b9d173633f85cc89e71a0427944ef8d0213ba275c68109d51576326855c82ab022c0aa421980c6086204fc089013d0916046824482af022c0ab415b8116056a1fec06507f9026e044809a889f023c22743fb80ca0fea1ffc06507fd05660458158843f018c10f421b80c6086a10ec063043904e60308138826f018409b444d811e113204ec08901391f4e2528e5085b7193c16d42d98c9e0b6216ec64f05b90b5e32782d6848f02341234451811e1142191c683064513c634084f089db1a0427643298d060ca2193c683064d0c9634183248ce7192c339455f8c9a157a2acc64d0ab1156e326855a8f871fdc3e1477b8fee1dea391c7f70e451ee63fb87b88f63201c3f64789900e1e22386c8070e191ad63f786b48de31fbc378477f8ffe3d32357c7ff0d5d1d963ff877e8ec71d943b1474d8eca1d3239fc7650e7d1c3e3b2870e8f5f1ec43d747a38f621e8a3ccc7b10f311e363d8878c8efb1ec43be43bf8fc20efa3e6c7e10f991f163f087c48f171f843c547bb8fc21eea35ec8110d791f1e40887c68f8320443e047578eae1f5a3d3c7a70fa91c5e3e987168d672004359476b90021daa345c80f0d152016406868a8fdb201434547eb90161a2a3f2c8090d1518ee3f6863a8ecf1fac31d46bd8fca18ea1dfc767077d004e35e80128d6f1adc00946b58d6a004a359c6b300251abe35780129e7b037402f8f3c9f3b0c840cc828906b53b460318ed09dcf04240308ee69f3306447cc4f6d89123db2793c06b1e4d3c663278f189e6b1a0479a4e9f80aa3a7a294c0f90a51115604b8454844f01ac1134457812e115a117c06b045d08ae035822a845301ac114422d80d608b2129c09504a5101e0368406828f01a40a3408580ce02120a0c0690281020603380809cbb024c72e4169812605a20b3c09302cd10260368408881701b42054e8787923a1a77cc0f51df139ee0278e7a9caf01ac72b4f9b8d4e1a4a377c6cb10021bbc0944f3d9e7a01d27ccc08b020605bc0aa4f978a9e00c2783c0df1e0d3e5607580a5812202927c9c19f028b01a40a24f918506)) (q (ReplayFast.packedGroup 6 0xcda862c1a5028140de147821a8093012481b4faf809e3eba861c47b08ba430622683df217f1db43c14e8d9d1a101a85ec497080d42ee2a485e4a173166c83c50b7819a02f40e850b58c1615242d550b387861152858c6670d4542be27b8742a15b3b1411350ab86861a4a854c3d10c91428e27c8e70a0a30a1c10f503781d202027e2c3490312063408887429e37124c2ea83d108ad3bce3e687a09a170cfc81b4cf780d608a401380d097c71fcc3db855892e714dc29c8be291ef17cc47b496f8d5a3a524b5c04b0105257629b855891ef0f6c2ac48ef8c5e19b2475c6910d1a3c6a467c1a120a1232e12e8fb891931504851478d8f1a1ef23e9c5031de61f4a463c5fd0a7217321f6c3e507da00c244bc097012a3f12447c7d5111e22d432f8896916b1aac67b473b8c9e1cea44dcc9d1bda104c6f74897917a138c2e1488f818222741a287d50186025c0488095111e17047dc85f90c2a09dc13c82a703ea03040138227113625bc467889712e6084c2fe8df69137232433687f30ff21ce43928f19113622d47278880911f0d143ea80970122025447788c711963ee42fb85e3111e09dc13c85e10a6617bc15381f50bf61874471855a9197224406180c1112a18542fe8e3c918f23241a287d50186030404b8095118e382471c866d0fe61edc465861512d6172c71e48cb812e024404a8fb90bee178c4ae82790a6617bc0fa855a918f03040138227068a1f540618097012a23ac46586151f7223dc2f788c691970304013822711d6232c71e48f79196025c04880951f7217dc463827704f20a9c0fa861d20ca238e3dc87dc9197025c04a85fb0bfa238c46548ef8182009c11387d512de233c44b88eb842637d2471c5f70bc1237e33088bd8d5619f244ec3450faa025c0488095113a22f41388279054e179c2fb85f9110e236447988eb0a6e07ec2ad8dcf1a1637143db84610b961f6c30f48bd917a238c04b8095215223ac7dc88f30cfe17a446f885511ed239e09182da91bf1f5485488eb018602d401486ab09c2239c46f90ab0b7a16dc46984b7080a23bc25483f71c6542ae32f867ca153005c0138555040d429e75682d691c7429c473882f10d214044714ed99db201e2853c4fd11c7427c47150a58f2e1372851c5b90add4286251861aa13714d43268e64a12b009c1134d638c961a0c3374d618fe61ce478e4d5fa1060b6269ac5e70d2534c62fd86a299ef0d144b64c858122025413b82710bf24232640c7bb0e7931fe15e82d898db0244049818a905f0d1c0488093105d111e22284471dc1232632b865311911cee39d8f1898971fcc39c8f1890ab195c419c64b0cdd1f563ea8318905f071c0c447d58d561f541a38693002e009c84d85f9040d209629b855a9043112427547d58182009c11390951a622084417909f004a005c09880b51cfa02fc4158833104a211c0a7885518961f5427081cb19ed215641280b5002e39f401380931ac231b4109823310aa357c6b185b7040d1f5617182330fa9312e04880931902312c1718175190a0e4463f4d319042427c0128017026203040138227212a20bc41982c3012620ac42382d9029e1cdc6988d350e8a0b8c192509f812e024c7f7509d8122024c0c4509b868e024404a809304e20e7c0c450998bf23a5a84bc4bd1cbd425605f8025028d35fe01a80748b17162c3244cf78122024c6bf8d3502ea33da849c7eb0d86186a3efc7df0fd542463f587bb0ab1423e13b80c1016a0ae2846c017004e081a845c6250b9d249e04b80950bd217c42f7892d1f72249a844c6830f61258e2f785e912c51b1e32b86c6a1071cfc84146c785d219b436387fca10f0afc7445085806a01dc79c87d6a1071ff43365081853607a4114507f9db604da83ec29520f141ee315863509b507c60f781f10c9141e60f08228a0ef03ec25a4fe187823f8283ac1a70662059a839c0f703420342838c0f720df068c068506d892e102a835c489096541a60d08297072a0dea833c39f07223852832c5ef2065418e730866ca0c3118422e8ce8a0bf187482ec6c30ff134b669683faa0b711542f2505981f203ac6775057806a118404e5055832e04240aa50539e72026a828c095053a0342827c2a1044d4136080810919b1412e08e87429deb018477a4f5b9eb63cca824c1db1e65411e02c90458ad6081a821c059006141062a5903f8cd2192281ec27f03b2091281dc1a5022e051a80cc48f203140e60d38331053a0dea81bc36305920cd281ac3f71c9540ce29a855aa05f1f043da50298d561a4a810c11102cd407e07784b4a0330f24203496d8bf21a4a4b4c7eb0d86188a4adc5eb2035254626184d492831d247568f1c9267094474d49298a861772483c1c7075521ee3d48518864f0c9c3538951203e21ea476c5470a8a00c243dc3270d4e254443d87fb0f5e146425289289167141480c487b864e1a944b689330ba319543364327864e1e943a687a10f9a21ec4b485e92036256c2fc85d090f70c9c3d2874d0bee1746349808b011a0d048104383811e02342f485d0838b3ca41c141bf838a06fc0684327864e2544045808f0a12250449984bd09e518963e687ea864f40cc476902f10f640a434486250116023474b88b3120e0afc80c83270e8a1c2a819c625205940c612885dea05f189473650298c4a40a42828e6d10f5) (ReplayFast.packedGroup 6 0x3136062801f0e860d0c0b44c4181be08d4140877f1dea1b2400180749277076c74849379902157a46dc2870e3523061198fe691570a9c11a90f090db066c7b14843990e0f761a08166827708c4865410da10631fa085c40f0776042c891810d0276103c29183dd0822019c42184d3196d210e033884309a6331c33d912690871a4c00f8015069204c21eed1230a46042c0868067003e005465d8cd30cf64494891850907b9187e0b182c9066d0f7608680670216448c2698cc50a4a3244064802308aa334430f883d00ce0324011845519a2023c0348c7b032601ac651805d07b60f742328c4d02fe09ac6448caf04de17e4084828101c6326449d81d7088d187e06380c5016e019c00a8ff5014a3224626817108ca21b209dc10d00da019c665813b0c3e0434033806d1972333433d885f0caa19b43f8879709b612f442148178cce4372404d07b0b0504ee086806700da32e4666867b126e187c086806700da32e4666867b224601ac650806918f204ec16f82e505c619b466087f30e7222ac18b8f1d06ca236a09dc06700da149464780e500d231e40c988091982019c036806918f2031400f910b0d421a7c40b88c1199e437423f874302760424643480980ce01b42928c8f01ca148c0358ca100d231e406380c5003e00841a588c12162199c86e88db0e86321c404832108f632a466485d904a5187e2849122821b448c086841309c2443a086d12302161484036810d09a638b4717410d8216448c89885210a4a148c629801f002a1384269884110be19540868693105204c41a1883103bb420c78e410d90be192c32a881301ba01b4035806900ba179c62a8e451aee37f462083f707ea135c33687f90fe21b0c08681dd051e0a0430f4c558bce195420a866d0fe61fc43db879720f615642fc885098a701b42698c2898a336a420a8da6985336bc20a8db0984f14847174c1983f622ba60bc2331ba1259631782d88b030b8c71f410b821601b42ae8d5500da019c6318d5718c201ac6a2840f004600541f8856b221a34f22aec40f07750ef620790d28217103c06480b7021610541de8f851ab50ef60859131081e0ef4869855c8afb08d4446455d882610546a9855d21aa34fa2aec06b1a8e08cc44643bd8216105489885211a9619ec2928d3901ba309c614806b1a8e352c0348d3300ba2104409885f07ee135c26c83f50cda1fc408681dd051e0a346ae86a11a9d0eee06480b70965042e898840f2242019c0358c5900d2314462e80c900ba149462a81930a42319c63090fd08fa1044072867b02160fdc26b84d907760ef40ee808f0116319462983ff89f242ca1dec06700d6316406380b7051a0a0462f8f1718b507760c980b30dd21c5c76a81dc8777019c62e867b183201ac62c8c1703ae077c0868c570f6a1fc42b5855d0cda25920eec193043e0b7c18d837d037504360ef81dd0d79042e0338c1900d631640348c51182e017440b893707760ef414682e31e0604ec3b9800f021604341ff85810afa44da1dec067226a31aa1ddc57f051e3c0c3b983ff001e0ef41dd813b05ca0b8489bc66d0d7a1fc289ac6a118bd44ce1ea85330ac215244a589530bd61562898c515224544968928692a25f14dc2f5855a996315042b84ca599623292896c673083a44ae3be87faa253171c2e285410ae9449e2fc85c6a24b04c41a3831ca247103c890c38b09cd447e3c0871ca23b14d42ac511b851a3d8a2d9c73905b916be2d9863d0b5d446606280b703a1445e7199115882638ba86ac56b21a9360688a8d8102e6341a88ac17502de33f2889c6730a6e17ac5f151118dea04da887c85f1082195433987f30fe21ce43cb882905b218e426d510d8466208a885c06b00da019c650828f051a333c3508cc0a2130ee42264323869e0c8a883c7f3220b1ce416b510383f63c626b0cd610ce544067168cb8a1ff019c65e50fd80ce31a287dc011000a3dc263ec06900ce31f2754c65f1d5143461a190d09aa3138c41b438b8716138c6a850f9807601dc1f0876b0d95354687a883698c301b46308415082e3542630c06d00ce318c2088c609c5b105420b8e2c917b198c18888bca1ef08c441150f58952212a879c2ad070d3fee1da8ffaa1e301b40358067194236fe6df82371bc5379626185129b8301ac0338ca31b8208dc6f250ef83f643b683290eb99020b5a1efc3b507bd43a6365876b07bd439e462894f04262232872c1d1068e072a870c37d21c532c61188cb0a1a3058c0c3438b871619ec27186a5019202dc41184b700d643448728e03046a388c13190e0a1cb019c66950e3818e02dc15c50df86ca0cfc1d650dd80d601a41b882c9061d4346035806719a6380c1198dda87171a9432f806b00ce3aa486f843921ba37cc65d90d1104608d41198e111ba20e2c870c2670d250e2e0358df300d235cc1c58e2905c620b2429c853106e0fdc42050df819202dc0358067096e37cc65d90dd104608d41198e111ba2099c74b4dc7846a08cc6e350dd80ce32ec0358df3018e02dc15c8e1121b708d441150d980da01ac86bc5410b6137360368067197208cc6e650d5802a008410350d3819202dc25b50d180d601a41b38304a19f10fc04250cd9cfa006c11347758d9e1dd420a83fb000e01da801c1952005432e1408e90a1931ac410d4ebd832e066475e50c78682))) (q (q (ReplayFast.packedGroup 6 0xb9465a866d0fe61a8434f87b7197e15fc4a791330b6908560e980670aba32ec095847d021601a463a80c7018a02dc02e8c8b1026064c07284a91096085437c87ff04ca02cc38b81b702da05bc7fa8c8284cb019c0358c9d041e208a10ac06700d231d40c9806b193a017400f87151e0606dc146828702da05bc65a8c67194d074e0e980dd01be03540958415081e08547088d1b07ae368a10ac40f019202dc259806d025610540e980d51a42037462880c7016e3fb415c41d382561054036806b03a6157488b8df31c763d2486a8dd083a704ac20a840f019202dc0e98e3b1eaa08520e9c6c90dea1b2c0958415021601ac034832d042a0e146b98df302023d347148525021604ac20a80691ae604042078ed7006e0314011801f002a0fc41ee85671a4204a4421816d03a636341cc8264870b0efc10ac55d021601a440986c90dea1b2c0958415006e01ac02e8da91ae637cc3ff8193020204e41f983f50d6608543bf432d825610542098c270256104c20a83bd1c5d09968158166825704ac292826500da103c09580691ae2317c719806b1bde0e2c2548957065a0e141a582e3060a23121c2c06d1c1e06c4713839512020e14225cf290ce50cb6196806d04ca103c0958c5f1c6612a4035857d1bdd0f7605b80151eca02921ebc0c91f410996196810b02560994207806d07ae317c1ee90d5115600dc034853f01c201d436486f5093a436c6b681011e9a419c225449d881e01b462f83dd21aa099401b806b1bc601a4036806b1ad20384409805d115601d436484db1bf20a0c0cd877f093a20f229fc32d0256103c0368c5f04ca01ac6ff90db1c390f7613283dd09b70e44225c52522310f761ee806d00d638047258e1f1c820a04070823510d90f7603680691af50f5e095832d00da103c1eb8c5f04d10f5e085867b10be048c33987f10f2e135425d88410caa136a1dfc40f18bd09a672384171c9509961cf90e282570cb4085806d0256369c1328da504d209ac1d0426980da00dc68380d504d20efc1e3c6d901350efe134806d00d235940808037078d09a60368d0701aa01a46b2810100d6366401b80c5003e05b46c08167063e0efc6d6819b051a3d8c1198d9304aa09a21dfc01f018a059c18f806d20ea09a66cf806b00da36640ed828701aa0224207805d00460054799872b0e5e1b3435a86dd1e921f5c6c983d71b6e3e346d74265865a04ac036806b21b63662095c10b065a00dc036806b00d21574095826504d202b40c981951ae235a46b68f07046a35ec36486cb0cf63b9476b8129001a041410c86c710bd09a6196810b00da01ac03482691bfe35e470e83bf1e0d09a6196810b01ba00dc036806b00d212a40db87150d9a1bc41ee8f0704d235a21eec06d00d235b4134c101025109960958269065a0374085803700da048c0358069089614fc25483dd1bde35c40c98c61031a09946e643dd881e042c196812b07ba0404870858087bb01b403483dd1af5160606e803703263d4a29fc12b0aba0cb4085806d00d601a47198dff1af20404871837d071e1604798444b825620721eec67b18ad0efe0808f6082571574196810b01ba0314036806b00d2007c0b6817502de04ac6ff8d791a5236440c98167063e0efc13282591bae382c7a481d7050e3d6a1dfc01f018a059c18f806900da35e40358dff1c3a218c78382351ec61b2471f872720ea4124705412b821605d40b6806d016e01a400a812b014a33d2095c16d021605d403680b700d6005409580a51a2104ae0c9810b020205b400f832d082e0f740b7817501ba00dc036840f00ba31e46128c231a3e34ac33d8c571a3a218c78382350fda3d8c36486cb05ca0b8469286f520ea1fbc68b808d025630743bf84bf089614fc1df486380da007c140828d050e385483a8e0687bb05b403680b7002a21d2134c10b00da02dc00a826910c605b41ee8875814a3602431c34910390f762848c4c84d31574196810b006e048c1ee8269013205d46438185191e12a4035806d1bfe218c648823504c63872134c55d07ba042c091806d04d206146c08d29095221d2134c3dd0d1e0cb4085826d192212a444682691155324606e8037018e0314036806b00d237fc6bc8d911bae064c0b782331e7a218c79d837d06860b7c171837b1c7d0f76062801f06920f72647c19301ba3fc2643c10b00da01a46bc8cf5095205d41a48874915722ac03690f118f708cc6e44c79816e0054052432d865a210260dc1751835307604681db0d65306e06b809c908700f47d5432d98f6149463d84e10d4e0cb220dc3d512a10cb6085806700da32e463d8515191e157466580e5065a106c3494713894620f220dc5e710be19540368067183a306c085841b0cda1c4c3f981770f611c4e085804500ce01b42ae8ccb01ca01a463c819318f614540808798865b019c036806918f2064c080806b1942031c062805d108606dc38a87130df21c0c3ff8f4d05be33041c4837b063e0cb47cc8c86908703140368067003e05b40b788429913190c26a441b8cda44ac20d4c7b80ce01b420790d321ea332a63bccc70822334a635c4111945319e83a8c8298cb01a40338c77082231ea631c2e30fd931867db807498bf14b48694c5d8a8215ba62dc7f90ce531663b1838098af449c1d0d0e307370e841cd4c5583ae0862629c17b0149) (ReplayFast.packedGroup 6 0x2a5a54dc3d512852a1e6fc8a870a062a6a6fcc5070a0a2f8254aca950a0614145404de38a0e293254acbdd0a0e2a5252fcde31652141c52f4de38a06141452c4dd78986373602c805509a9372616486630c911b06360866c9b830b2419e4dbf8bd6418c4ae4db79d1625726d6c73f1b5936c6329866e9b5f0af489b4dad8c5e0b5a6d3c13b19bd36661fb8d989b4740742e64d999b3219b26cfc7c10fe136663fc87c50b05364e29a86531cc536461a58ec09abb35743384d81836626e26bdc2bd05ad35e61e790a89aef0cfc1648363066d35c615e81f505ad35be2f981de8cdf193c3374d6b8792123c22b41a1833a068419c4d699d360cd40d381689acb3a2c2ad4d5d857a441a6abc6610b6935560d98a2e9aa73314336498d836626326a7c34520512cfe325864d167d351e1a681c49a8b44a42bb4d3f8caa19ba69ec79d10f534e62f78c8a9a67048c16c4d2b9e7e19b2692c5eb2025347e33285410b693476341864f210d345e249829f1a2d346e33285b49a2f094c017845a9087194c42188c69a230c24683c1a5022e05a267ac1f50ae93346883867292cb1ec43f287f31d5a25943364cc98b6e15046644ccf8a6a17bc8484c5d8b6e3172665c537114d332633085aa8897112c1c34cc58b661fca660c01d040d32fe15b827a9973032c0e844b98a3e12e43394cb587ee160a657c5e9100932a629b87e6838b07143384ca7840a15d264cc19d01a132462f7868a991f0a4c15c4c8d83d20a6c12941cf833a073a645cf250ce5257e2f485ef12bd2c66341867f1631321e0d98eba99070664771472983321ca23bac0e10ee931f6078808498f70edc86146bb81c21aea453c5ef114d31e632290c684d3126c13443dd8bee0f7201fc03f013d30760318c1c98ef036c7d84c7581f641aa639c29720e531c601e900488e717c42394c6f81b63f72121c2890485202e240880a900f0a2c4034801806a200242cc1eb10b1160623d858089b30a5426c4c6b83520fd260dc03d1835319e14c8e7298cb045c86248c78bd2231a630c0f31e251f5e06a87d698bf0cfc75248758d5221d2494c5f51251315e0d486dc877f163c1df4c5183523fca626c6a51d6530a622c845709860f0c26a4c278afe1fb2612c08b011a1f3a611c499053e034242dc4952019189645085f70c4a216a610c4a50a31250e09184d4926b023c49a8e551285307e32786830fd5253615383ac911717e42fb89608c4b179c445864f011e0234312901b0ba618d42fc867f0fd639a43c5893d08e614244a649258b6e19f42d685ab05420bc424a900d0ae622de0f082268c4b179c33f864f0c49222e2fc89250bce17dc495901b0a6e1f2c3dc88a7111522ae1648306914f07ec2ad48a1914217dc45b48a191561f2c3dc8c1f1172179c2fc88b1114e14dc2ac83db09c6228260fc5f7116e22ac3e587f50cda195445648ab8bce406c2fc88b090eb0d9c858486d852a08b2431c02b0032081a42cc2ef0455214e0f0822a909717bc2ac4843a03a19b241ec6450b6120762a185f50ae1204e311905d0ce51ffe249829f0bb218523f6d0fb21911d860ed90508e3717a42f885ef17c909a620a82688e2703cc15c46f784aa0cea2aec0350ab91b7608f90ae8d8f075c14682188d6b03a47fc469f8352408230cc54d006116061db845d089915f62c990bc8abb035482980748a7f36fc11a8c7a89b703c486744d98b2a08b21f9c09700d20c0c17e8ec50c920f4401843dd84a209ca1dfc63d0c863b141dec29504510eee07990ce865b021404180bd05cb007420242e18be615620efc6530a6a2f8c33641d3857a3992095c5f31cc5042e2bf9036802b157400a81df00d2019c63e812b0216074c86a8c6e83a701a400a806703be103c0e98c7d0cf6315c639806b21ee31c20efc12b002a01a40e984151afa19ec00a812b00d210546be840f03a6077c62b8d6e83bf0054034812b082a01ac86d8d6a821701a46328413082a35da00ac12b00da00540ef84130aba448c08585251851042e0e9812b03be104c20a80150aba392433d840f00d637f4085805d05ca315c70c41df881e448400a81d30256019c0ef885f0cf6148463b41df8a2a204c00a812b0216048c20780c900da01ac03380231082214c1f984d909aa19b431f864309861fe42da86c30bf6182442c845b0bd2186c30e849b0822128c19681df0a4a323200ac1d307aa1c4c00a867b10be44b40e980150cf6217c389812b1082136433687f90d86208c207867b0b8e103c2b5883d077617c431182a7046a370200ac12b081e008c00a83f110a6199486c41df88fa1054080828107ba0fdc26c84d703bd04ee0eb813a83bf03940c9847d0202019c02e86e9077a0efc7788ed50f0206ec0db82e10c32185c156816f02ee432c38d81df09b6307c6108e6489b7113422784ed1de6173a24ec5210b450fd627c816887bb064c0718ef4877b1bdc1de86e287af0b7c81c43bf8e2a1c4437c877f077b0fd409c438582ea035c7df432d80d6019c6358c9e85cb064c06e81011e0e08d414086c90d9a1bd477287ef07ee0fd48084265870e147c3d78760842b18fc323830e83a708540e980670256157465d8411196e43fc0358c9d00da01a429284a904ca231418286a10d3e32fc185857f0c8a16d44a742658716255c033806918ea01ac64e806d05c6)) (q (ReplayFast.packedGroup 6 0x43e270fc06d00d6389470f857f1bcd458e335806d00ce15542f781df0b82418c1ea849b0881458648082ad016e031c15c85550cd601ac16f916112a6458c87385c11bcd458e036806b0a92346a8b0c6570bde14dc8afcf7d115d3066036806b00d219a460c85b50c8a0c3c1a586730ffa21d43b18f1f120130662f7860912a614dc60c8c5aa20b169c69e46b983ae1ae43634f618d523d8286dc5eb2209345e2f590da92bb176468b43dd8bd6257206cc34107b900fe06c803e98eb109c63a4c7181ae31c2239c50308e544fe2fc913e967f193c59f41d38c9e074a223c08f088d3bc60308ef09d7b064475e4fff832a3ffa492c661124934b62bf8eed02151fbe20b803b00ed1dd63ba84150df61fbc00780031a59457615b82b501a1456e27f87e4a2b3152c2025157809602028aac3450759454e33286130d4540fe81f866c9e2b03e478a51518d460a7c7948339023a05a28a7c3a9229b0a64838514b86d60da40684f61867e3d8228dc1b30a0a146a5f5c5e90be22faa8a4c27b04f20ad4129514784aa0ce265fc0a1197d451602780829f6f024c04b84fa824318fc320812096533edc59445458a8a0f9c2b751438e061b2a2d2c5a50c9132563348e5b192945062818d3ea27f151c1018570997302ec65c513d833a1d0a7d8c03102be3ec289dc3e7098a135289cd139170e13fc5be513989fa140c5bd433b8126025419d51378d1e0632896c097225944d60d783368abb08dc2ae513385260a642ef4c77808231da898c1a70e8544b61e18030a257172c1225129879e1152892c2a1045144861908994a21f132c0b09077a02613ea6e3c669192b30343244bdb97b632546e38dbc9fdb0c2c717c11b0c9130361658e2e97b730345ed4e2f859a00c269ec2a3045131060318c409957058427d4c0d846e08c464e4bfb997a384c5f0c2351be92f6e6f08dc719552d6e16983c4822b044c08a8648967b0b341834b3183520622597c67b1c5d2bb60ed87288e6f0ab4251869c837f06fc06880a11f891a762f8896885b70c747f642778be220ca011c3490a8617dc12885df0046058c35083388047449c2a185f704a2177c2f1849308aa0f3c1e191250aea008c0179121222e025c22183490c1e1824887869d044e028415d8277054e41dc07b81f50d2606240c686a50292048c5f0831517b62cbc16d873d0e6e1c943cd84f1097a2d6c5768e4f17f52cbe5978b311a7a2cf25edcbdb15ee300c5b18c0d094a084c6f951278bee0d247cd5121a2424496128912386923a2a890c5f70a8609442f185df092611541e1857503ea0f3c01185fb069244840508277054e182433987f30ff21ce439286c30d3a0aec30e85f105ae2c0c5538e4f16591a7619a869d0c9144862a185f704a2177c2f18493012e0d24887c60f01a20dd488751178bee3a5a887c15d067144362fb896ea21724dc16b5107976a13fc5e04dd58a6e23da6e7ca2d09fe285a6e2cdc51baa172c6e751058a6e173265ac5fd196940de81b8802a1ff0d0c1ba815d066d3ca61b98f29066934fe3258d3ea1ab17ac86a50fd89fe2f7a792c67f09fe3c92714ce290ab518662a5861898b7316c2ad50a5a14a1fc23cac7950959316e3dd8c5a904b20943394daf8cae36ba87bc64d1a7120967308824a0473bd4068446fa04611ba87ac15d21d543c656f84ff15dd43ae8548512a1c30c4c754477d8efa1ef286ec4a51d75436e29b85ce9b6f19fc6db50d5a1d62092869c7e51d5a1ee416b86370ab53dbe7b786228ebf1d7c1c050cf91c6188a864c6810cfe301a862c0f10319430e29c865b0bfa42be1098584a153126462650878922144a7f7c1631fdd41ee1e6840c9a7b129469e5073894611ba835c2a32159366632a8d98a0cf12a4409475f8d861d7a80bc655202d24962a08924a0c70ab440950538932144a828c6650d45412607c81d1019a12d281fd05d0c4540de3cd84eca0671a0433f8bd8a0431124277501b85e20cd23ecc7c10fb1404e2488456a0231fe43e285848ae715042b950058d0219fc6004ff98a8240fa7fac2bd0cae0b9a6ccc5390bfa366241bc015106d3fce16783349fe313f469e4ea3851a0b8c06f8ea29fdb05041824d3d9a7a3cd27f3c49108b13f7629c85fd0b9d2c1632b865516093efe3258c8a9f6f140c27e8b269f630cdc19c8095059d3eae049809506713e8624c8e809f1b02d405f81d121390b3e16782d1006130862818c209ecb140c744c64f1d113d861b283aa9eb7140c27e8a0c9ea7061c0c580eb03a13d36340867f181d3d2633987f519a218cc3f24f3f8a0613f45a84f29853e1a8a792c8030f36397a78bc4a50a063c02789c3c308ad3c1e09189649dfb018477e4ef583860eb2699c4bb0c7234ca779c5b10b5a3b8e24b84049a6734cc26a4ec196ba13fc5a94eb385920dc419b4ea5847a3a2e1648371066939963d8875b070d39162828503150925964b286290c66357a71fce630fe618dc8824e298c5e43aa662c123198a19ca713c50309fa2f62640cc812065386628184fd17a92f8670c84ff09fa2f8270ccc030a062f6a70ac669166715343244b29965213fc5994e018c8618fc70049658c962592707c4a10a312e5e7078b9709fe2e72707c4fd0a062e52705cbdd09fe2ff2703c4fd149529ce53884fd14e5380611285b49bf3191419a4a978a06) (ReplayFast.packedGroup 6 0x26e40fd8693065628cc89787bf0e7e28bc4d089b903f63c641a089de86570f4c51a86a500ba1a4c3108a2f134226e40fd85490c12177c626823d06960cac4ef82bf1d6d0f3e1e784f508b50f4e4dc8621145e46641e98e2899170c1c18581ab1fda050245ac36507511a7e34f84fa880319242da82f99d8a0be202eca0f00ba22d426189b9080218845178537144a286c410879f0f72229c4d044018bee28ca02ec401146a01741ea8621145e17dc8898a32909f18242d5440180ba283c2718a01095e128c42780591372188451783d308012cbe2fd8874909f188402e84e303ba283c25784e31402128c3108a2f13720f4c10384019bb619ec6e843d383f626820eec01b1f2901763108a2f0cca213c02e84d502460f4c00d802f0a9a192416582cf137227344ef81dd080228d21e9c4d5141e1884517864d0bee28cc33f8401146a0f4c09689870a0e34e2200ca0f09c6280425783db09462cbc72443d38c4246642fb8a330cfe13545078a2f0c9a213c02e8a3507a600c40978c8b130d0f4e3108a2f146a19942fb8a33141e1a342a5864907a6280425783db0946171c72443d38a961884517866508020f4c50d84430caa19b43f987c921b617ec35185b505f30a8417c8226a33b07ec71451998c4217bc51746219ada18828cac60910e922d627f84c3144918865078a01094646642f88621102628d2310d199141e280425184af232a388c75489250bf618843ed8739116a17e465881f504aa098c4dc83131d16466e78c89dea333466484c89f0a3330ab44d051978bf215c2492c6a5124a31328cac9a10bf246542db8a350b7219cc3fc86c31402283c2f884a30c4546561568e9713e1453624c914ca19f433c2af5135893212448004de7835244d26e1c6650c1216b2652cdc3194a326a6e1cdc3046a08cc6e54dc39b8608dc6f351938d2206228c8c02f004e008400d83431fe5463e8b682370e6546367e38c4ca317195475547998202064c3cc50bf876e113c85f83e0904312f441051898bee094419c83350c8a047463585e2984f12146135187832a03943755185893218528c1c29f04a534ee6e98e13046237d269bcd3b19e205c469b4d8382ea05cc6c15095a12a03428b6c03922d9460601c8076a2ff08b411482f71d8945f60848138822b0454098500983ce40228bdc10902ad45e61a3818887ff12441ff517783d216541145175806a026a8b9c4e902d11cce39982b2a2e319ac2e3516f8b1e19228b6c23700e945ae1dc848107f945a601a8076a2cf02e406684b2a2cb0064873516385860c928b0cf6b1a160c628afc1a902cd450e0d68144a23302340458cf89a5311fc2428d28a1cf00b41f84b5b805e00b45ad50d9811a09fc76750a583ae086a83dc1e90536089a818cf53033e061a813c0f103a127b624783c90819260e4f681b313053df61e19012905317d441442eb80c2018c1754e3f854608b2714ce3f0c5638a271fce3f0cd936be3278dae9e1b190c27d83d120253b36248845491c7128c1ed861b11c60b82758c64b1917141c6454e2180b244b270fceb109d938762bf8e349c3706740b346e580be1b9270bcec5045537a604a809104e137962cd8fe09b4b00dc081816f01ba055c8a1807690b32164206907b005e0bdc1154d51812a0a6c068441f883e3ed242fc11718d521461cc838d0d25210621d883181ea20b62908e769053150c2ef4015802a2102411c3670631077632b81dc8717048c8684015802a0e2c32e84e71052217c15e85d10fe61ce46bd88231abe048c06480c51bca1352411c3e910a207ec411481781be01e21c5c38b018a032428984e7105220b442f88170caa174441888230fe60afc6d2873905ae0fa40fd8850802b00546a84da583ba048c4a84d6d87d217e44644d1f8a92206267ac2df06311f4e2f887d29967140c3d844dd8202130426e495f82c6255e1a1833692a712140eb8d2c929f110c2ee494b857e0c92489d0a50ba1240606e81b51e1a01da472c4131c91231634182bf0d7922be39c8683057e34cc35e488d8866135202ec05d1119031e161834d05cd017606388af002a244c1c58957129e24042dc894b0bde07ec02e89530a6e44bc7be87bf0cae1cfc4628f19102e239202ec0c70c1201724a7c665018d247e1a0902692030e2c4ab88af018e01b403585b121b214cc2a4894b12be1c960fd8c5a818f32cc4a7805d0bf6194c33687f90d86031c48082ad0c3a17c448f40c780ba032406391170c290176659805d0cd61c944a786530cda1fe43e28cf50bfa254c88b805c99eb21d4873894f00d638142c285c10a72254c2fa8e96991317e46448574983320641288df8903317dc8184725802a244c035806d0b5e16e44a585ef00ba346c43a8533118a195c8af405d80d601b402e8d1f129616bc00a89130b76255c8b08c191189017648082ad016e031c15c8819129e387c392838b12ae17042e286530aaa19b43fc86c300b91c963928cb38716255a392c94f016e031c15c806b12020ab46f485fd12a624044a786530cda1fe43618725002a244c05b80c705720ab470f881922c6252c2a185f500ba08e42198cf480bb00541568e1f00da01a4033805d042232cc6568d6d1c4210e488c84330c0638746d28e1701c2064c01d8ecc9967005470f80670afe18743108cb30be210cc0708e1b076a)))) (q (q (q (ReplayFast.packedGroup 6 0x3f046715259880a495e1e584d4a4730bd491c5255890a11fc2418ceb19de3d5667684251d0d216621c8f54901f0b7c83d8ce105160234065822703c2337400d822d017239f4624880f19e212142cd8cea83db33c462480dd0196216416f8227045a07b40f585790b3616642ca864919d633cc2428ffb24a71334674485999e2312406e8ce7019a493466e823719c633947e08cf324a233ac2cd88589f83033405c80cb0b2a0ae430a9081068a3f02928c18f052212140d48cd9209a493e0458ef0a49b33c462480dd0196078485c907919d615e42ca8cf3090a3fec8238ce8a4973b9c66c5249a2da3372923d07b011a3382922c2df044d2cce07086e4826707a4670808d03c2337466b9245054206bc0ea85790d4233cc2429247166633b40998cef20b203ec66d8ce3046e203a599c0bd03d207ac2a6802f16660f3e27a905b079d491e66e8cd703aa009c010801b01a2122c2488cef19da04cc359ce7d189104ce1dc806500723d5c35d877102661aca922c1e919c2078466e802700420a2c67992411f79490e2d391dca4830a2c679827f19c648a48c0523f8356051a91ec2830522338c67980fb091a3d9a91dd07b19c148e6113802b02853dee07b8f7aa46f11ec1db844ea46b002409b522f89b633c2852c233214948b61bf877f0e221ba41d782df05ea400c7ce8cd7063e336477891df01fe486a17fc193032a335c17f8ce69c5f0464717518181f633bc91980d301e6312407d8cef01ee336c9178cdf0176460467592350451460607b8cdb01e631240c9808d00be03ec67780d3082a460436486cd0efe485c145922ca46b00bc05e840ca46711ec23e923199da27b4675522f811a064c1438233101e446c23f922da416339a915d1eb1cae48a62ca8cf0a44f33bc912c42719e1488e03380f301a1488612a8ce0a43f10542908ceea43b0c7c90dc16d02cd48660ca82830efd485e04682891e05461e82c847d08f611fc6758ced19e6461c4f652158466339417a8cdea0870f14821521380d645b403a8cdd0066078401d8031078a33a2908cce505ea335a907c01b1cf91e3e1dd878f19c5483630b920b8d4233ca830cf4119ad1e3e3c781930322335c6d3cc6519b11e3e8bb8065011e11ec07286e30f021dfc3c74437886e45123c7c47b011e10fc7508cdd1b4e33ac3c785151f5e021467480b9017a168c2c04da79f7615e42cd8da68f1f11ec3c78faf19d2418420884aca2ef09f413f8281050a338466f917719e5481e30b8ce29fa303c482c8c4923de08dc01c91f089b3088c0f581e903c209c41a083351fa207a40f082710446009c03584d91eea33ba26cc1e90056336c6708225063e075423e80e509b233cc145920689b307a40f08271044a13646785209871e3392903c065011a3ccc77f86e3032648160a38cd6a40711fc67951ffa3fe006c9008080a3ff02f48ff9201885a33c28ffc02f080947f620280bd010147ee677843d010947e679691f7873e33928fac61719e547ce30b8ceea3e3038403c51ef882a10446248e7b19d147b617a8ce4a3d70bc4672493b811a24ea8f4cce12072336277ccef919e1479e118823519e2337462486171df233ba073c0e7051e08d48f2c415184d3b66000800b1db1461e2c98cf09ec73d8c66b4eed86860632694d08119c131860c7814480fb33c48e7840f1cea33a4216843d19d634a42bf83b51dda39d467480f3011a0a3c031857f100e12141da82df00fa336c6728c6119ce0214207843d07fa461c677458b8b22162a8f1c4230af947861a480a103192e2e33f8b8a8b0f3b0c6cf85350b0d477e06e81b4a3af0d048eb4b8b8d021a0c5c54d59a3be35642328ceea3bf11ac22e8ceca20b125c88285a7005e10328e3c08d238d421606a9084a3bb125c20651dba10241f413c42658a0a09928eccdd31bea08cc65e51d79d36069c19a51d5823a059a8e9c0f522ad474620a8411198d013e0278080a39f03cc0424f258bda3c9286ec50321b94736341867f11e53abe252851e9cb3025c04a8093067a191c27d49638ce23abc72c48978bce225c4b151cb863a0c228e4c091012a1a343478278a38f0a2477851c58052103285dc097012a42ea2d5c6410c8a16aa770c0c3017e427c27085129ccb17e44b7414d8a0a1a0c0d98e648297052c0a68ee086770b2419d51c3869242728e0c0c10c29321e2828c86907b190441e51bf812a024c1b88dc0a37b05c40db51bb8ee60ff28c3c779230d46e604a8093236d3e1e04a80931f0d46de19f8338909f19942a4884ea36b0ae413851b3805e00b416951b18cfe17b428387b09667199459951afa2be13ea87ec6892339408e1a4902294e729cc2828501173929b6281850714d93ee62a1802d04a20b4440c8fb91d36124c0b284549c4f389c87e8c00a35b025404b8fb8994f17e41f78ca6a35709441a080d9235309e407680a486670ccc32451a78cfe17a441951a58582049416c51a38bde18728d0ca35094a285a8cfc0f11ef139867309064a33313e4740514f8be638a2889c63705ad408e8ae9022a1b717bc71450af80ba28c27f6c2511a153e5607087ee9b6f17ac6db4eb78cd20c3a737c5f70a92177a3dfc65b215d18866fa8d7505c638aa1e9c3652152313419f86a9229e3d820e9c67f0a6e074a195c6831cdd017602e8621145e0f4c51a86a51342) (ReplayFast.packedGroup 6 0x67407f802d005619242a491db19c2076c1908e9d048e172c67691ed01661c1c0ad84e91d0947b6016847908ad3a76045819d01fe1cb477f87070dc6056c242848309d233ac74e8ceca3b7431c12945a9a3da476a2d0c5a10b521922907c0c5028947fe0158228a3f300b492151db8056089a0ced1db04fa00ac11391db23f233cc148819ca3f3476c13e802b24bd16962cf85a4a3c7162c67851db99be0a34673828f241546ee24c8cf2a30300bc3b34fa7884e3e9a700c2cb1c02385289ac47f090a120c6778ceb19da025c3fb4e8385323a0a882ccdb03260b7c06980b519c60a8c062806f01fa33941788ce7247a0dfc1af8cf10ea21654366907924913cf60c980ff0006413490d8f3c9a53066c3668061042e485c67086c900121dfc1468cdf24524202007c19b00c2085c37f912b0d921b343b786f5026e00240078fa519e64414675847d0fc2485c2bc8d28a257085c3f78ce9078a01dc207841519d633c42cd84088dff066c03082170002001c0018039026e337437f86f920fa1de42bc87e119d6169c6798fa588fe0a447814da780c6338404686c90efe307667388178336335c0cc8da68fff03140a043f38d921dbc365840f074a109c2188ce719d633a414683b504aa33840ed8c1d01fe0fcc14c8cf3090a15fc1fe43f384aa33841d28ce70d9e1c5c3648727018a3f8c739837d19b63ccc1218195063e336490d81b4879f08d440b406799d233ac1da847d00ca025c2078217018a12443ff8cf31f4a336c1e7806701e6488c7b38f6b052e337c6708ce70afe06548dd9216879f025c24887ff19e633ac674849b018a3124220912b0af215fc66f907d052a3d9c1df8cdd00b64204436822919c200ac0179181079e0fcc66b512b88fa085c7fd4fa5818a03dc29291f703a11ffe6758ce905321ffc8fc8cda8fff031424882992446312423e82170ffe15e47fd47ff88fa019410b87ff0d423384673808d032a0a247d250cd887a03ec042453181ba01da131c26704c614c2363c295057211f4248813d19da3d5c3bb87a70d8e338414587298b96181a363c295092233b47ab87711dfe1b1c3bc86d3082a0d1410b825520f607a412d8cdd226a452401c836300f2339c90a829119ae066c35d46c7a10208a467081d503db0a2c895413d8af204f466f829510da0ae41a291db0bf217041888ce4827b15e423e821700ca03142bf8cf309320a6430a86a10b92339c06f8f6b01a2338404981db0e52336206fc28d00d2335c0cd82e321c60df41af87510ea61be491a80b2818b037c62480c5081e492c67580cd017207b206fc0c501be33bc9258ceb019a105c8ff40c581be33bc10b924b19d6031466f813d08fe11ec6798ced035a06bc0d483c919ae339c66c82e30d8e312477386fb19e21b3c8f18f378fde33a2363c0df19de04f423d8ced249633ac2158e86827b497406f8cef042e04f479b80c519be018c06f8cef042e1b1c0c7828d1e061c7c171821f001a3bc2363c08b0d8d3e9678186cd0fdd203e1e08fa4842f0384072880e827b15e49258ceb027a3124900924b19d60334205413da19a031466f828d042e0844673920f027943362bc924b19d603348668ce9249f3f8467850cd81be33bc0628cdf00c6063c01d87ef219a1b2410986f50efe022c0048cd9026e069466b524ba4963cda926c077000e0ff27e1c4111f85492e06f8cef08fa031466f818f0346336c07281af0352339c66c904d051a0b8c92740df99e2037c624843d0172021206fc0df24b948e612a8cdc81bf037c79bc1ad19ad037e0628cdf01be3cdc363c1a919b1037e0628cdf05c60a340c780cb0dfa0ebc76a80df046a338c7f1837d06bd037e0628cdf05c6063c88d86c71da2037c919ccdd19c2484612a8ce2a41f3b6c03d51ffa01a33a2866c0c519be018c0c78eeb011633640d281a7219947ee0f88252a24315242ec85aca19b3d8c6734fd384a6116c18f8fd29f83038c06f880f99b648bc62442fd81be45b209ec1ab034e492c66b40c5818a032c91c8ce4818b031409e8cf0833b47ac673413d827a0bf46798cd7033a032c8ff82e58b3608a2062ccd7018a0b9217ed2610172006c73e912085cb068c66d40c59892031406e82e519e649840f08cdd007201d436887350d423f0467342e5989249541728039249a3372172c0c5101e03740c782e500ea002483f42e580be03140c780dd101e3cec7758cd90522069c67341ed85ca020209ec0b901964332062c0b901960314866921103da04f406241ed8196089c00d80b91cfa031209ec13d19e216542cd8cf3033b33ac05c82df245e336c8fd80e524a2497209ec0b90196483c11440c5831e032c62480c520f242041168cdd24b6338416f8237242a33cc046828b19c6335c672926505e23f8c0f68cef19b648cc070819d209a3bc2062ccf11892017c0c780cb0af216542cd859919e633ac242926319ae06ac0d2819f19ce336466d8291011603747fd86e319d23bfc062822720f607541218ce0818b031405f8225242a0bf409e904319b9498e0d781a324c549966248ce5046e338c1cf838f24c707b466d52618196497e9148228a243448492ec1af19cd448662481e124b607a467081eb0696497466d819d19b20cf4890525d9892078492d8cdd0072037403a86d10e6a3f067c88fc0a4b7337411b8fc199e2)) (q (ReplayFast.packedGroup 6 0x1b8c37480cf19c21c0c3d3832102b613a482d845b0e5233b2053c59d18920f3c2bc80af05be01f466b819d005a007c01286b319be0b8c6738ce5081a029c0c9819719b6336424a8391207231cc6708ce303b608d410d8ee50d92370a206c07d19ae02bc3598cdf19ca0b8c673859d189210341e7857905be06740168019003e009406286fb0dc2338c1c7837b0cca0b3c384823319e233742c68649023e0d0437b4709804a01f466b80af05c6339c0ce83cf0af210342ce8c490df60b7c0628ce50dc2338c1c787f719de085c49d8ce1207233640458e9103ae48e2370c59d189210341e78579033a00b47e082350e12125c202840f1db21b82384ccf119e600b430b8fa719dd1bee14b829d19c633847e0823512751ace1e7859b19e11676900802d003247f2206c0af00fa335c2ce8cef08fe33cc2068cdf0b4f0b8c8ed459d805a11e438442f380fa335c00f8025018a0bca1e7c02d0ecd0bce7e380fb19ce3d9c1718cde815f12540168405015e1bec367842b18920f3c66f82f319c648946778fc10fde33a4211cde519e1103623f91f919e50bce01580c505e60a542d343cf8856312405786fb0d9e1bf476a840f033a0f3c2068ce301520bca206ccf1084e108c79b8cee879f08d41e78005043102be03e8cd70d6602bc0cb8cd9023a047c91382f319c600b4206859d23e91ace03e8cd701fe04da179c07d19ae01840ce802d0d660a5414b829319be339c670819b011a0bcc781821719de1c2691284048d6701f466b819d01fe00b400f8025018a034491180d301ee312466d8193026e3bc437d808b00021b3c66c8077023a047c207881119e1169e89a8cf30b4e08a22ebc29500564912179c71f1eee1d82115c2df0455091e384872f15d901f6016807d19e6175c92582f300fa33cc1518cdf048e0a7c670801901760a6467185a91da20b7c90745a9846a1aca123c2f300fa33cc1518cdf00c6045c66c82a519ce0a7c670832103b60a646718fc10b52033c045819d01fe00b438e871f1dfe1c0c781824702b612042e48f508baf01f4679811b0232478a03ec5a905e6045c66c808b023604640ce85d719c60a4c14a8ce119be3dec7e9807d189233946788f091d1e33aa784ccdf00c6031424286e3042e03746778cdb073e3c227e9c2f30bae338c14a8cdf022e336414b8ce7052633841908119067a3f4c675857f13c53f4e17980cf005a10327bdc11719b20bcc2eb8ce3052e339c1498ce106420a5466f81db0b52033c0ce80ff005a3bfc381824702b617242e58f5189d2116c67645d78bae337c67282f5241d3be62cc916e8baf479c2eb4e799f8215fc09d8cdd0c2e3be46774dc380f6103c20245d7805a175c23f848519de33ac7d38cf08baf3f0400c85d71892185c6788e7919dd175e2d4811719b2022c0ce82f3019e00b406285d719d615fc7ef8e508baf10342028579081e1b822d4c2f3019e02ec08b8cd9023604640ce802d003e009405381910332336c6738fbd245e31cc1508cf31892338c66f8235240633ac61380e7081e487c25b8cee85e7009400f80c505e603442d48cdb20b248a46798f7b240d16a62eb8ceb249233b49148cf30b5200b47a8847f242a47b467785491f4e370a7a8c11719b206447a8924919da48a46798fd7004a007c06282f301a2034c2d48cdf00c6022c0ce80ff005a00ac05986e90e0e1e9c49d860719c217247e94f518bae33ac92489ed99da15e44f645d7a45233cc7eb8025003e031417980d101a6175c67385a919be045c66c819d0afe12147a85249a45233cc7eb8025003e031417980d101a6175c67385a919be045c66c819d09064924675857f1ea3494466d81911ea14946069922f20b247bc6138c48a4930bcc08d8119005a480e20686650c9216346784f518116394416f8f509faf009400f80c505e6034406985d719ce16a466f8063022e3364045811b023206740168cf11fae33ac408840f0846109c2168ce919de312401d823519c631cc66d81910a621b243bf86a124053f5e012801f018a0bcc06880d30bae339c2d48cdf00c6045c66c808b033a03fc016922919e615fc8f3848519c6488c63980fb1892336c677819119ca02cc37486bb1fae1c1c3d38ced063e056c27486070b92116a914c5d723b71a8467342f385e6085c9144e9d874a3392179c5d719ce3a7467282f318c13a7623c80bd0bae339c2d48cdf00c6045c66c808b033a00643748f031daa1dcc24c8cf323b6123c2438ceb19de15fc74e80110216479c671920905713a7623c80bd07fa1f8474e51db822e3364045819d08f216a466f8063093233cc7818773017a00646768495091633ac677857f07723d5c1fe8e9d9892103c04045d79d3a126474e811b0232478c0168e9d246a045c66c808b033a06642d48cdf00c6046408d92490dd21cbc1a5802b0bae476c6708aed83b6090a2ebc0630b921a6c32485d715da3382925d1dd19d549268ee8ceb2492120467652498c2a17562ea92438d36192291ac01f004a0314069821701a212346774e9d803e00940628e9d2463034c10b80d12453122c6774e9d99e63a7490a802d0ece33ac8a185a919be15fc031811719b2022c0ce81990dd23b5416f8761043e394467081d723ce48469088cdca42b121424192309d3b1994679811719b206641a585a919be018c045811b0232) (ReplayFast.packedGroup 6 0x6ec3f6841319d215ac66e81d704363b94364916c8377004400f9060833b055407a8c49023e338c6788ce50242058466f823519b63f040ce807b0da21cd47c891da833b103c33d85c482c302ec2ca822d05ea441466b415599e2123421c8f8482770a8c2ca8cf6824303e42468858823f33c424680fb023e12cc2ca8cdf219a31242bc840f086233a401d8ce518ce0e9466d8ce701ba14c414686c907e63b948528cdc823f0a647fb91171fc502be8fb8cda815300443ff40a7852a0482012c5f704f5007e66d8c49003e0094671835b015202c40358cdf19ca0b8c4608cdd04ce0e8200fc07d018a007c14c8f7480fb004401380170052025c6768cf1090233ac2c984271d190096035802519bd007e66d8c4919c6007c23c80c501a2009466f86a1220a339c1bf8c49003e02a405888b7231e3372012cc6323b5007e15182a519be318c6734011805a029c67580af19b2047408f801108f212142408cf319da13e42ea845a802306ec66f80a719d6031400882171f8208ac6778ce3019e148417982990526144c6798ce10afe1d8488f849c8023029c675807d19ae06ec66f80af19b2007c01280110326066c66d8ce7245e14943508c4919e604ec35f8cef01ce338c8388395216d04ee29280bb019e3a041b48161039d00460dd8cdf014e33ac10e8ce700220a5c14e82a519c63384679808d03b615fc8f390ca802300440aa83bd19e5004603e8cd70376337c0088ce505be087467380a719d602bc66c8061033a03143718eff08a21674105813b19c60e3c81c837b19c20c7c799413b827608d41238cdc8b3b06ec66f80af19b201f466b8061033a24ec7488ce103ae40e466e825506fa3b3c67144518afe482a008c21d19ce0044905421d80fa335c0dd8cdf033a03fc171821d002233cc0aa8ef0802308740dd8cdf015e33640538ceb00fa335c030819d003e15fc1de8f031ca21dcc38f91e7043e338c00881d71efe0ff466e8cef082a1c8462443bd814e33ac0dd8cdf0afe17ec0578cd9005a0234047832719c233b424884f908b6176c68d421d8376337c0578cd9014e33ac01680cf043a02340478ce119da0a7c27c845b19e6176c2bf8d1b064d08761de8ce3017606ec66f807d19ae01840ce80191e061c7c10e8cf3053e33842d48ed0843b029c675819d0afe479c10e43bd8376337c0538ceb00fa335c030819d05320a4c6798ce10afe0234769876083770ef414d8ce1054633cc046819d052a338c7e0807d19ae01841508ce703361bac3c2849d0efe1c4406780c508a2336c1bf819b0a2614540dd449d815e33640538ceb09d213e44058cec88a30ef414d8ce1011a067414a8ce31f8201f466b80610542339c0cd86eb0f0a0a8c67980cf015e33640538ceb0a4a0d7c7408ced09d2202a1e7c19b23b50ef60578cd9023e00b400c801f004a00ac11382291b8e163c678435f892246621adce9d19cd05560578cd9005a00ac046808f19c233b424985d904a6059422d40af815e0552123cc491d4233c2057c35b19e602bc66f807d19ae065c04580a719d6067407f801f004a031414c9235048e034407d8cef08fa169c778424786b646ea0aac07d19ae02bc66f815505c6091a0aacce302aa091e673835b241505561238fc106b633cc0578cdf00fa335c0cb808b014e33ac030819d005603141de86e30dd20f3c0aa8781075e338418f849904a617242ec8ced0772114427485130a4a0d7c1bf8cda877b029c675807d19ae007c01280c508f211f40688cef01ea41646248c6319b5091e7e0835b19e602bc66f807d19ae065c0538ceb01fe00b406782a5053e339c67082e30642091c1e7815b090213a4676860f08b50d6e0578cdf00fa335c0cb808b014e33ac0ce857f090a0d6c24e8ce31f8239e41de8c4905c61bec673449d86b6033c0538ceb015e337c03e8cd7032e03fc0628293052e3384673832105c6201c1de871d042e1c0c677849d02b50d6e11580a719d612140578cdf00fa335c0cb808b00c206743748ed506b6338c8f38e79021631240028eea86b701f466b80af19be0ef467282e319ce029c6758485032e067404580610dd61de437487a70dc61c0c1ad857f01fe00b4062838f06f60c7c303815b0b9213a43898c4905723f8c05e8cef08b63d5c67643bd814e33ac242807d19ae065c0ce808b01fe3bc21adc0a719d6121403e8cd7032e022c0ce80ff05be3bc4115c01f004a031491840af805602bc1158fc1077a338a115c0af06b600ac2ce829b05420a546708ce719c608ac1e7459d815e47fa206c48b0a42144a1adc0a719d601f466b801f004a00ac0628479090a11f46798cef05463c547ba822f01a203d48828c48815f00ac05782a1024347ac11340af80fa0524090802b19e202bc10b8fc119de338c7938295219a3f8c166830918920e7c06e8cda815f33c42c7802d0032007c012802b015e338c64a8f26815f01f466b857919ce33c42ca8cf30b1e02bc03080a719d612140cb819d01161ba43d383cf19c2055418f8c8d0b92181a0aac07d19ae022c0cb80ff033a018437483af0dc61c0c7ff835b02aa336c1be816d1f110f3e03e8cd70116065c07f819d00c21ba41d786e30e063f2c1908f9d02da3ffc1be8f8919b502be0538ceb19e6121403e8cd7032e022c030819d01fe00b401582df0bae338c7e0822720f6))) (q (q (ReplayFast.packedGroup 6 0x109c7f54079806633bc035802100363124062848b1aa20344670811f19e6172c064840f00f2337483c90bb11290326245801b189212dc90f8888806733c40108033015f16548fa403380420a9c0629207237633da010cce319e200840578cdf052a166c01940af815e33bc671802100da031406f80c908fe11ec6798ced0532025c06840c98276037c0648ce1050e023400d8c4919ca02bc677821719c60084036813d00be0314781871f0ec20b7c0858cf305323dcc06887d5071e46e2085cce3027a03246708287015e33bc10b801b1892017c09d808d1e061c7c3b082df01be00840368011018a0554676809701a20a5c0858ce682ab338c09e80c919c20a1c0578cef042e006c624805f0276023437587570e5104ee6728ce31f92307206fcce3092a0082064c01b1892032411992108193338c010806d018a032424a8f6a819302bc6778ce3004201b409e8cf1018a338446d871f01be032424a80d08193338404b8891019233b206fcce1011a085c00d8c4900be0a6414b8cf319ce30747d240c98b1a164c2f28cf30b962252057cce319e231d4010c13d19e233ac0648021023e33cc06f84b3086233a41da801b189210c4674803b081e12141fe87790da602ba06fc28f19e200840648ceb003631240a88ce9082633ac67880c90042054467483b5023e33cc242813d0036312402f83fd01be1dcc74e813b0572339c66d829301ba05520a8c431096504ee010801b18920314119826319b9037e2428d2d12a6076c9108cdc80430324675813d018a33bc0108ced0276338404a8f6b1ece337c06f806919ae006c62481510d760a3411541518326066c179413b99d604f400d8c4919de00846768f570eee3b540f6813b19be0a1c3b082430d760b7c6308cd6827707b411e8ceb027a006c6248cef004233b47ab87710f02032467880c500d60efc14a909502763d9c2f28d0b19e6024c14585cb1016336435d815111e507b60108ced19d633bc0f6828f9e56337a0f6c13d003631247ab87711dfe076c7b981ed19e500866758cef08fa006c62482170192017c00880c5012e3d9c66f802101be338415c8f73052e33cc6738c1d242e1c7c403828985be042e171920481bf03148718f6a8043032406280971ece337c675847d042e04f400d8c4900be042c679829901a200840348cd7048633842ec825306ca037c673424388fa006c624821700be33941c78ce7183a0b8c90b871f0ec1042e23e801b1892105410b813d00be0a3c085823319ba33941cf838f19b6339c0ca825519c2369c90b8773249908ae9048ce68217006c624821723c9032667580c908f2033c00d8c4900be0044062810b0d220ae412d826719c2337404681d90466337c6728e73071e336c0c68ce701ba065400782890dd221b4793872f09b2090c115410b819e0d6a064c13d19d6006c62480c919de042c7b9849319da3d5c3bc86d3060600e466e826706410d6e15c832187363392085c47919d604f400d8c49019233bc20a821721f61ac4679810b19be1b1c67840c9819e032406180c51ee90c0e20a91f085e70bcc673413d8606337c678813d1ee633cc2bf8ceb064231d46774321827a323c678813d1ee633cc1818cdf0afe33ac2bc8321203233b400d8c4919c20d6c7638ce886b7172c24d84830076105c6ac90bf0aaa170a190c42919e102be29880ae827b15e406282b5027a33ac0368495238a034209ec30319be0ad41908cef027a33c2190c57919e2031408f8cf30afe33ac24487f7084e00a420343038af233c414a907d21020c0c6778fe3068a09e42fc84390b850c0e2bc8cf1060604f46754303852a00ca17fcec504510bce1ca8cda8037006c6784247850a3c0a033c24702cd006e1798cf3003633ac216857d003a020a00dc2e519de48bc66d878f19da0044062801b0116336463584f91dda1d0a00dd22f19b602a466b82e519de085c0338ce322ee10fc23e819300c23c0c3b982ff1332006c7508cdf0462337217fc2e519de10fc208914519d10bce0338ce305ca47ca033d1cf1cea0b94677922f19b610b4675878f00ce33b2172c43d106108ae0b38cd8843b11f42088f5e803711f40428faf010602ec674801b08220ed4114857907f9075e30b91ba806733c48c082e4801f33940198ce3052a0bfc06e82df00d60bd40078cd719de075c8e38f7f2099075e07d8295018a11e489a8f6700fa33ca019c289047a023417f80dd05be01ac02f8011018a0a9c0eb823719ca33c466e922d03c211e410e803300ee08ac674805905e500ce23c806b002200cc01d8ce905e744b46f28ced090233aa10ec37f0d9208743a78247863e400a115c40f082633ac2cd8fba843b004406286c90d9e1d3c38b8f9d23be486c66c41d785fe0b7c6718fc1002203148f58ce706fe08740eb8ce505ea0bdc1778cd724263cf483f421d99ce33840498cd91b820c8444341d785fe0b7c7e08011063e0b248018751075e1b3477d92130606335a0e7c86d01f633bc0ddcce5001f0b7c17a82f105ee0bbc66b800f19cd067611a8fc10d9a01ea0b0ccd703363d8a090c5430ae901e601c82851f82309c03c8cdf0d9201ac393812082ab33840ca921682430314142903d184e33846a88cde823f055407a8c49023e338c6788ce50242058466f823505023f040ce85790b2633ac21c867b0b8e) (ReplayFast.packedGroup 6 0x6005800519be0004001d1eb0152335c00780d30176006c6248227045a3b2c66e823719c633c407d80f70b3633bc66d8ceb02661dd2000c0a919ae000c064800b000a337c000800d19c6003c90690588007002c0028cdf000202a466b800f01a6006c624805f1dd6000c01c8ef119ba0b7c03340018152335c00780d30176006c6248011018a023404580ab000200246708cd900ea0cc483a86c9191a1bd42fb813723c221447d64005800e003c069802119c600a41be8733000e003c069801b189201d40368001000900a60108ce3000e002c0148005001e02a466b819319b64164906800a80db003c0548cd70326336c82c80d3003631243f7807b19d247bc42d8cea800b008467180070152335c00780d3017a006c624805f0efe3c0c7758c410d921c7c002807b0436103c1fb8579081633aa014c0a919ae003c069801b1892023404580ab19c233641eb8edc8043001c00580a919ae003c069801b189203dc66d81931dba339416f838f001a023404591e8801b02a466b800f01ee336c0c980fb19de034c05e801b1892017c3bf8eeb0d9200ec006807a800f02a466b800f01a602f400d8c4900be08d41198ce319e2337407d80f719de336c0c980210efe3c0c36487730fde00a4674800700063bc410987e1101e33aa014c00f01a602f400d8c490fde01dc006cce9082a4034675400b8152335c00780d3017a006c624805f19ce066c0058ce301f633bc0148cdf05c62304678800d19b900a60058ce30052339c035c01b18923b2466e8039001e073c0548cd701f633bc0cd80d300be3c9c83d8cf103d633842cc92170d9a44aa005c029003631240058237046a01b466e81e119bd002e00780d3003631240548cd719ce066c005911b19bd002e014801b1892002c01c8cdd00cf078400780bb044d002e0548cd719ce066c00d8c4900be003c0698eeb0052339c0548cd7001e02ec0468001001633840338cdd03c601b403586c91dca01f445b8cde80fb0b8c10c406d801e02ec00d8c49046a089c66f406b801e034c00d80751891019e01480a919ae339c00d8c49046e019c66f82e31105019e92380298152335c673819b001e034c05b801b1892004416f802919be01b4046808f0012338467681e900ce33a47108cdd00d633bc07d807c80d700440468ce103d2023c676800f016e388466e800905be02a466b819b01a6006c624806b00fb01f467140af8a4a0d7a03ec1371db645b2033c06d0012000416f80a919ae066c00780d3003631240338ce301f633bc20b907f00ed019e036808b19b20234670800905be02a466b819b001e006c6248011018a01f482c8cdb06fe04dc79886fd02da0ebc033407d99e202bc840406d85be02a466b819b001e034c05d801b1892017c3bf8f030d921c443b986f900fa01ac0368ce319d2037c11b8cf119ba42e483c8ceb0af2087203ec0a919ae066c00780d30036312402f8011018a33bc82c80fb19b6338c773837f1ffe336490e91de80db02a466b819b0036312402f800f01a61dfc36480bd016e02d4008849b00d6338c07e8ce505de0bdc0368cdd1fa2108c675406d83c2410a035c01b03763122014c2df0152335c673819b001e034c05e801b1892017c88d88c1046a33746788ce301f633bc006c0210efe3c0c77886c90e3e000c00687ef00ee087c67484150af23f846754021811a4882007c00f00fa33bc0148ceb00da00840548cd70336065c6738cd901263ef48fa400f80fa33bc035802919d600840078cdf0502006c62482351f82039c674803b082e1b9476c808f13d9039e035802919d600840078cdf0502006c62482351f82017c1e080e71e06023c676810b0af23b642078e86821700a4675808f19da123c92740e7805233ac073840500fa33bc0148ceb0042125c8fa40e780363124010800f19be103c0ce40df8076105c8f840c98326336a03ec02919d612242598029244a33aa03cc07919d501ae03e806b19dd01f6010800f19be0a047e0801b189208d4054816119ce00a4675806d08fe11ec6798ced012e3ef2035c02919d601ac67984831ea901e69128e8680d700840078cdf05023f0400d8c49046a02a40b08ce7005233ac036807d1f7900ce2438150805300a4677803300d3047c679403380363124010800f19be00a46778281046a3f04613840f105900a6010800f19be0a0400d8c49046a3f0406280e703ae105423e8cf30052338404a829f01a201a466b83cf102a00ca014c00f19be006c624802101ce33cc01491da8067017c3bf86c900f500a60078cdf03b6023423e801b1892008414082351f82017c00880c5102e3c0c38f82890431003e0108029054633cc8f9800f087233c2007ccf1001e3db4675400f806600a414d8021054e003c4298270801f006c6248029053633841508ce7001e336c672867b0a5a139a019c029054633cc242829b19c202341508ce704fa033c0108fc1003631242bc822302a233a401d83b508263dc42bc84851f82006c624805f0022031411b8cdd208e33a420983fd0ee60504781819b19ad00a603580211f82006c624805f018a00cc6778ef719da023c0148ceb00f212041dc823719e2047c66e8ce519e641e477488b705ea0bbc17b82850af2163c6738cd70c92066c781877307fa104c9294029806633bc03580c5091203440148cf10b36)) (q (ReplayFast.packedGroup 6 0x1ab41a38eee85cf17a47df420f8586083c1ab82e698971a044194c498bee3e6a620cd95192608cc6ce461f8686187a613c5f91cd9308e2fb8e6c983b194c60e48a78f6e1ce488988a6983b17a42fe83ae97df1a048ad48378d4e414200ac83709be00525f1c5f310652df629a9010803f17a400f46998bee094449983390c8a1a4c34c8818962b19346674293867e0d947d5829291cb452c10c426984d2334c4728e4a95db194c32b8ab88b57191432086470b6241ac2d5426984d247446664a198c1224924f6d0c3131b1f6430e45cd8b9a186a4a9c5f1214124ee23087d6920f024c64c48db9b7634bc8038d5a9183348c0ba8daa916b02240478cfe912b022c77e44f589ea12448944891811a02240478d189113396c26a48878d4e454a265c6490993132c26480309107131c324487b8be21dd242cc00d09262062429c5f107b641ca143c5031bc5076e0ed8287048920c67cd84e6904314842574817868209447a54815812a308a2e6c46908ba1732408cc4b0cd9203e1b2880b867e0cd2404cec3203a0082403cf41061d1ffe71e8e1d1be91fde2fb85de8fdf023413f8f028fdb1aa41b280068fc307ec64091028fab07d478c422383f6088a3e0c5f110051e9e29a88f68f2f0d244c7478f8bde426a3c0c6810d062c523bec64d0bde42223bbc64d1b6d05860b083bc8eeb129431147678c1240023afcd831a1205bc68147578b7232c23a8c4a9190d1cd624984548e6717a44df472f8bde17c45bf47298bde095a390ce1f22c51c7606a8d7e8b0f194c2c3471396fa14145344711869a458a384c64505e91c0e0fd90d48dff17bc57046fd8bde284237dd16509a91bde1a48ca7022911e623c8a328dd3046491f4029894200a2372c3d509a915c60c8857082170b3408546e183223692369c34123111b461a38ef48d8f13fc41046bb868e32fa0bcc50502f11ace24091088d63117491b435f81f60d7a34ec47d1f851a5e06a91688c33121c80f443b8876474a303c5f51fb11796044911882d706940b545db81de402a2ebc37322a1175627f90208b970d0c7d845bf868a45222d4c64f1e91169e1658e148b3b0f0492b459981d6402a2c7c64b0c9e2ce22c4c0eb18a5029e27c80a68afb015475f457181ae46f22aec19722f91566029853187860fc226cd1011c651276097812d0c310a86150822c88f326344fb44718ce61fcc3db87f50c96259454d81e288df1edc325850311ee17cc31887b084ef194c13b42658366099222dc5031d5d11463be841888631574311442d8f6212a443d44278c8e13dc62f442383860ec2205c22920fa151c2b844079e4617421f9c8330cda18c45f143d78b76237a09dc5f102750f3e11281f282a317c40a843cd8bce39b21dfc6671d660b241b88d10877b14040a79036875f417c33643a58a6a1efa1d0c3772161077e0ef83d51d861fcc45787f086bf123425b435b8d1a1a5c2f043218a921534129430b811a3c4217fc0f703a10bde1b2860918990bd6184830b05420bfa179c2a1045d0b8e2b385c285730ab4709429b9d8a34f2149c36504310a3e28184a50d390a360d98f6e824317d4090425783f6095a145c6a9067e22d2144c6170a39098e3ee87c30f7d095e32790d2848f06340c283430db9090e2818e0e846b10e4257422b832606da111c2bf2215087e2ca8e3e843719643cb87c11011086635483ab0752085e8a686a283db0f3420241e985423f320f1c7e50c6215620ebc34104a23ee40118d68839f17dc6a741bb822205a20cec05101490586316883282ab178c24990b282a3128c7b7404d809a020a09ec5f704a20d0413c413b894a186a099ce051bba08cc66a411f86ca42a2085cd771a160d8c08b9081061d039e3188e6281bf0d240c340c98bde4672062c75f0c3902de1a083348163195450c40ad8caa194c5f740ab805a007409840a9812e124483740a78352421a03ecd3d0bbd01e61fb858880db1ab41a3890680d715242a185be80d3198c033cc65061100a627f85ed089211bc41040218bd23f7200fc5fd0c35006e2fc85748023128c238400f855a3162006c5f704a2178a005c6450c7a0c1a004c0e3048d001e1a383ac800b012c7f2400380a644b2000c00305be001c66f80a919ae000400780051d923374920923a800b006c00280010012003a001c01b000a000400780030013338c07e828500d1000e0038cdf000202a466b800f0016339c0018ce1248233740f080a68007002c67380030152335c00d8c49000a003c06980110012336479d80392471002e00780fb19de001c66f80030152335c00d8c49000202c405680d305221bfc67980750d9234a48884009a3c241d2003cce50152335c00d8c49000a003c069800719ba00e4000828d19ce0a04671838f050e3384001801104ae0c4c16f8f3b19b2063483a400780020a0467182872441000e000801b1892000c66f8281050e08cc9194003800202c400780b500363124062800319ce0a0c91e8ce319de06ec0354003800202c400140058002003c07b8ce30506339c13f8ce1050a33cc140922b19bd00060078001230e000400d8009001e03f40028ced000e01e2002c0a919ae006c2418004801300040038ceb001e02f405d80c501f644d46778cf308f633b41e48fa319e1001e0548cd7001e006c23e848519de4164002c01f19e5) (q (ReplayFast.packedGroup 6 0x3d843f6825b0845154e04081c709cd108e7458318872b0d9413582610fda05ec8db42178d520e5410b41d38102074c2a983470d324274096865f0d5224ec8bc898d075644c42878422931b02040e986a90d3224ec8bc84e1095e154c1a3909d025a25ac0d487430a1e263465a83ac931b0e3c07e8c989277154c26781d309c21a6409180810cbe0d1c35486930bce0154024826b000e0ec41b483670cf642b48048ca5154a2b045688ad5057e3d9234cc081038e1aa40d883470d26179c34c455383a602041a385531276315c0c3493b8102074c1a384e10d521a4c2f381b10d3301545018a0113f6193486e45538cbe0d1c354869309aa154c0c6805307e209ac1e2893b000d154e26a916503ba0d1c2708c6d03861a640c5865f0d5244f42878907193223948a98c4d0622183c169cb5b05a6154a34cc1bd0cbe1564029817b09f60fc434c90ea92770d9c8d9447f88fe062a475cfa10d45208e003882307611a661b38b5a83a7074c27345d586d206fa0e9c0810d520d1c34981d3105e0d9c47583438a16095e2868cb483a70d1c354869303a614244c641d384d6068618c8c52810327a449d808103a61a9485585e70d3226c44fd864d0d4a42ac2fb865f034227fc0b184c31e1a192415d8256834317dc2f3834300aa2fbc27f8ead0f821e6c2ea81491d6606840918c7f138d17562ea8ad7177106861a1818b1ea6061c13081a095af175479a8bc68d3301545e28bb30a062c8c3278698927713840e9c1d309cd1c0e1ea8d331b5d074e4d8808106863e6c2fb81d30cce0b241b88eb318ca472a1e6c4ff13f5074e35383cd0a12280c02a81d3220e14dc38184ff176e2d2c5d684bd1b5d1c0e29b8055178602c45a686731b7e36bc3f983d50e7234ca0e9c64f00aa34e45dd8bc917862d3c25e81d281030204501893b15ae1a944d882bf1cda17dc12bcb0f04ae2b443818bb484af17bc02a8256961f2f1c3818ad484af140c12b899895af17bc02a8b0f16ee2b5c2818b7292771384040488786ee221a040c08109cd246e5ad83f0921b13f48c548a39c52209641289be8dbb3e0c13942db98ca40c20f4d1b303d9020635386dd0246228c0f4850d025a0204858890d05460b6a486c6dd0246228c284850d0a1606fa040c6a70dba048c45181e90a1214340968743028204bc28583170b8e38ac6ba8d8f00c2066c084808b02da39b42fb81bf1fce02ec13e8e39010212cc65e8e3b01c211ec3bf8c830daa382449d82611a45228e469891b121a228c15f86551abd07a6286850b0a1207a41bb81be83d31b74097850d062e07a41bd80bb052e02042e38bfb13311b7628685090692337c36e8525030d337e26a8525031a061c02990e70e8522261b286a920a61a8a00ac0151111205600a8814920f005448348e5802a2392265c0150995132600a84c885270054149457d802a15f210bc015042d127600a849c8433005410c40a9802a02a2001c0150005337600a8e8299b700548114cd9802a371a476c01511d9335e00a9160999f00548c64cbf802a3fca65ac01522b9326600a914a8b9700542e54c0d802a30320dfc015037d0b3e00a82ce87db00541f648cf802a233a64ac01520e1323e00a900e8d7f005435f4c87802a3ef261bc0151ee9034600a80d0806300540184c35802a396a43dc1b321e51976156887a83a719740e946998f621f6c34c4bc18f7e20625dfce870b691a6634c887a853b094c8c1829d0d452b5e12b8ac0931b071c2868fc48d330ab456b4423802a08641b588e522ba108a192c34b06491a1e1a283b088e30d0434c435b8d0e1a14238406b84a237e40064055991e01ac1ad8dd70986015426a8c950a63014c09e435b992a005403584c300aa427c647835b0a8644ec16786490cbe243a1adcc8f00d6130c02a84d50bee0944816853106b524460d9845a80ab323c488805500a204f464a491180d62444647894d026205944998c94929b0b440984911802a2444035865f213e130c647867f02c63fbc096812f129a19241678453140d253684f87bf1e192446035890f8a12139a3dfc0151f2d0f4e3048d1e80d701ac35286810cfe2f0464782918bee40b2035c7bf0d0219fc5e08c8f17860a440358818852318a433687fd0ec61a041e98b931222243c3418685129a2efc56982ad07020e1c61b829105be084c4368c34929b1efc340867f1782347c64747bf8d020f4c5c9867f1782323c2fd8609177e25345e1898d06e21efa4c6c6810cfe2f04647898d035209446478c87067126364c690ea929b17ec4a6498d931a1a0433f85f7178126363538c870d251efe5a68ad30d0a18c4156898d0f7d2536314868107a62e4c34283af055a2b4a1e9c015191e19fc31486850d021aa419f836523723264284850d0a162f041e98bc3196a1a8c2fd860f01a20ebc0e4894c996b326428483d30d02323c32086670cca203c5a68bbf1cae2b4c2e2821318690f4e00a86810cfe2f04647836523720f4c17b8c4d06222efc71f8ad3169a084c61a85c31963008c3694c99992a073c2734c958cfe281a649c5f70d25323e34189d6990f1a0c340834116e91b16362851e88ff44f40c64291832a0ebc81f829108fe03947a24c818d02399a07bc0f7191d31d6336905d12a531ce717814098cf104c6fe4c638a7232d2630c3e9024131662f98bee98a7) (ReplayFast.packedGroup 6 0xaae2818a8a848b17b4758420f94b213fc52e413586aa04d417441c5869a1c440b781c4841717a43d8413987da006a063c4c320ed017602e89d300ba27dc4d386570cda1fc43a087f30e72031c4f2834d1a3e26fa063c34100ba269c32b866d0fe61ce44df8177147217e47cd86570cda1fcc39c866b063601744fb89a7018e26fc0bb8a390bf235ec0fa87fd0ec611e40e68d08818f215c32b866d0ffa1d8c3f887410fe61e743a3816d05722794161834d0e22351c0638963041e0ba41c08ebd0416091408482ab0e561cb418586f90e0e1c5c50a813902ae06dc2228e548573195c33687f10e821fcc39c834910ba26fc6bd8c7f1a3e05dc0fa8123069628e4644913b07de172c1268cbe82ef07ec6bd405d80ba271433987f5132619fc335831b0c9617a40bb89790fca340c28089cd0a12272a0bbc6730ff21b0c15685e90c3a17ec60e89d120c60d240bb89cf0bf23e6c15c89cd0952271a0bbc9ab0a6e17ac392405d80ba195c33687f30eae17a432b866d0ffa1d8c3f887410ff21b0c3e287f30e721fd433f864b10361f94681897d146e0ab4861861d07020e1c2fd834b02ee31fc41b89bc946f34444c8497d9372268463f817721e5206e2f486570cfe25dc40f8975103643cc68f866f055a418c28b80e506aa0d4c58f861c8eaf192c4be91b113d50ae62dc88c90eae0ae42108a968e07128c53f405d8e0628dc2f486570cda1fe43e283490bf2348c86190631f3634a4696805d1a5f129425489fa9a5b28c42548a049a5335b451884a51425348e2fc83490cae3e6c4d091a70a06266a68fc6571af61b041188ff4946f1c0c51b8bc986922e5e2fc8f9a946f19ac38186570cda1fcc39c91a7179231fc0918b9712a2265e1f484e68e071c0c4cb86570cda1ff43b187f90d861f144f9871b13460ab486186a70702187451b834b0bf6414258fc5ff1dbd1c0e2f58703233a195c33687f30f6e265c26f89b31baa02024cbcb1f132d3396042804912d6431258fc6570cda1ff43b1867f0e361c0c42a8b1f145e418c28b90f2963f46744dc850313651c0e32b866d0fe61ce43db867f13461c0c4c84997932e195c33687f30f6e2c7c33f8ce5173617a48a08b9919962c6a58fcba719962c7a688c9750e52266a684c387054e08c4139907b1b2d341e097812d11d9340e2828fbe99cb195c33687f519c933fe52f885499ef12a400f4cf38bfa04ea678ca5f0f61117e463845f003d33962f5867f0c9633945e487e498db36044bb4a7d98da29f2677c3411f3533b64c48d5513e51ca632791b086df0dbc39448c58c9e2312675c0d522e9039e31480e680d70d040354ce98cfe26fa45ac02d221d1ba604588b485f70bec37448af8c9e22ba0a5c08b02950ef634183bc8d7319fc845415582aa177a034c31100d1078e32681e280c7018c35c45d78196175a342c5ef1cc5102e14a840a81cf1a1407340e381c64862673c5f72355238e2f988e28e771a0c39d4cbf9f5632fa631c65918c5339633987f30e721edc33f87038a6e1c0c1ee4cd98a022c9a5d8ce311c6a104471d4a859c32382a34fccd91509115e34f8bb108ad338e8c185ae89a313443244ce187aa0f7266fccd9152213fc5424cd98a02141c5ec4cb39066195432b89c8919f3914467850717bd31e61b287c697ab140c2d4468f8d1a1a3c1394ab38cae2aca540ca810a0e2f52636c4fd14fd314e2808adc95c32d942828a66949f293c2838ae096a7195432b8b5695331a0c33f8aca94a329446ae8a5e952f3b242d74a5194a214142838b52850f0a1c56f8505148d298605d81ca94a329842818a64919f391454c452f95ca141c528439982923c920c5c507152d061e1a4815f0b96062c74d8187014214bc1cc90b7119d306618c829297af0c640364a81951a13fc5404bd58a022f525e4cb1f0a062c6a5dbc565176d0e4e8408392978f199c4034bbf996a07248aa430f8a82435c1e08ef285eb199c3e386a305460c3a0d5c3e7177d043e3568e6a801718f4322864305ea043c0a080cb0356002a5e2c0bb20150e4e114829504e50e261c48392977f15041f78b90977714042838bd680fb420403e400b8a8e08a40054bb9931606cc5184bb7899a19225dac3ef11d915de02691450aed2ece2f98cb294071a0c5014bb189221a7e261869e975b130c3244b91986a33625bbc37701a10db61b6836f01a1019e1648067218d2dce2d785ad092a45625a7c1771e392d366328c789697126443a4b2389fa101a587c5f117dd2b5e632830e8c3f0dc430f43eb8932336a1f1c4c30b4e13541f583e3006233642a4910e8c27184c30880d094ef17c486e4a038cfe2e424c6cc0d0c9124ee1a08c188e43263449d8a76829f053c25e87208bbb114c2ee460b8d5a071c003448f8c1642d424790008fdb2efc8004729859206a486346fb9a0e0c3a00ad165002906ee72e816903761bea0efc5350ca6192c0ef40818e521fb404047c7a30a1a8a3dac7b50f8e345a394ca0300aa266439489b0958320cc53ac65513f926362808507175d0206040897e927713fc53a47ed8a0e27ea211c4230a0e14145d8442394f2140c53a41d384d60632040c08103a60d941a386a90d26108c08f8c4d09c2154c1cac7ed06ca46e41ca91790d33057465a4553838606f4740881502c646da211c1d301020d1c35486930aa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178400c801d12a20e8c322876712650e8e006885908a90e6e26184df07da0cea183c6730ff61ebc22d406b84a201ac8db893b09261a62152c5fb1275039e0738bcb106508966708ae4843f0d1c0c5c3190751042e15283ac8037042c0c580c10a82006c10f866b194e0f9c60686690a820c7411281aa8317062c085830707360d241f48f8d19110e6e0c5866b069217e4418439387ce0fbc84f8c0d116a23b45d643379d322052183cbc903150bd61648ad7066d088611083928557254c83985fb129d062e1e78d05021619ac33982f50556062c4cb833a85570bd433983cf1a0a042c10f866b0556062e0c5839a85570b2433383071759062e3fc86c30fe61f2432583a30556062c1f489bf119e3c1c4a842ab8ff61ebc3fa82ab17de30045d1891115210bd61e78d05043e1a9c286850905ea2e2c7df871109be1a7a17ac66705920dc417a8b4d18e50f3e68283888747062c21181cd095e233c23c8fbf094630b21cdd0330c9619cc7df839b0fe5062e33f818b1f7d0c1e7868c65060d0e6e3908a7c860f0c74183429f897a23120c3c53f1052325a085c29f021629941f485f9030e322401380910b7d0e5e3218d0709a90a7e10f8367053d0c1e3218708853f042c1f48573060e299410f86a90cce21d45a583790f8e0a7c685833b0a250e262f485f114290c1e26f810b821609ce3548c2682bb2d2c3338d7702ba335c149416b803204bc23f410b8216299410f816b0a820adc00d900b0bf20d1413c80950a82006c3348ca707ce0e5c6068c8d060d05ae0858a65043e21d414c91848217299410f810b0a8219a41cd83470bf209cc13d801b190a028c0c383e7191a30340b58c8b0746309a0b5c669175a322c334838909a23adc0b580de8737087c08586690a8217e41a2827b00363214805805307ce30345d68f9b1d310e5e1268b908677115c4a8425385960f3a085c66b021617e41a386930d5a139a085ca65043e19ac2fc834504e6094c2fc834504f6042c31e85c5232d0c1659e8f410609094e2e28d45227e094a085cd0b049a17e4085833f06760d8c16483930df6132c0298d44860f0e5c1cd830694cb341410f881d0cd604841f4854307ce46b41f78a65172218247004d318d5a0d9c43a8b4b0a1a2efc3074d2d86ce199c10c41878bf20d1c0c34cbf8a0625a20c3ce6d239232241f383ef030e09341398397197d34a657e84a515c9061e167803109a6061a692c67f15e9347e2f48d1e9a4716d44194c898036341c6444d1f8be22e0a688c5f9021d31fe3548e6a96832c1441942e785ce26fa59dcbab167515ce2dc8572843f17e474b821e9037254457a44578156115a3abc5f116810aae3fa8bef0fe619fc8d882ab0f611c868198c7f0f61062e22f818a8d3f19b43fa88330e42344434f87571b32206a688c64b0a0e2c3c63a8a8f0bfa2a420aac25102a91fb628680d08a6314c4673442380aa108c7df421f80ba344440e821f0fd9345e31490149a230174682c81d024219ac54e46dd88863412110d08104421b72682c5fb12511bee37d90c6978b0ab460e42538b7e2f141294cada102406a536c50714891c4e5368712994309a4220c4410101244e32a8912899723b426541f383e61922060c095012202d406091b486f3199c06583790f8d07ce0f98c3483b73c140ed4a8b945a112450b48298a7e32841188cac8fdb150c2fa86650c1220a43f647b58f6a44ba3b3d1d702d1183e307860d01a116d654590f0853b15242fb86650c1234143b38e710b6907c60f8829c9a131aa41b491529a0b182483d8e6e8dff17c437f4ce39a6204ea559c65515651f7e32587de905320a449485b920f64482532ca650b8d2eae3388d9f21850a36156828c953b0fa42e24a8b89fa140c56e4837982a2a740d98baa8e071824737883704962a2a1f6cf7d22ca46ba184c4a90e050bce3338f41061108be11782f307d92a2e286837a950706a43a145e199ce014409e430395062a2a01cc039060517762f080950f7e17740184cc3a13e330a5e5c62b1795336629a858499871efc5d64cb7991a338a471c53711c5328e6618e43082a390264fd1a904e51bf62f886fc98ff1404633c50517a52f2e3268d6497732ee44fa4b898d021a0c5c44bbb84e209ec2fb91fa963f2a5c6698e431c4635f47518e02952f12a42518ade801715040054a8b93f612945004a838952128c5074a7f9d0e41b4494421fa0f6087c4144a6b94d6327253dc05907e129ae6f784151be529967438593125117862ef85e1012e1efa51bcf27209e0eb24e9c0d501ba34122cbc9d3146d07b62cb81ec94b302ec06581ca946f328c64f84111941274e4e98417082a37ea4e9cc671bfd000601b80350001136626c89d3222a32ea4fbccbd1c76105471a49d39c5a104465b497d81f212d2112c2251915258e14c861490bb374465d82331be5098e131813a90af367c336481b9796140453d475797762a0a396c50309fe141c545472b936613fc4db420f841e141c66c47258e4a141c27f8a6a8e4b2dec2808a688e231954058850109fe29ea37cc4c3018e0f0c27d44458a0213fc53f441b949a140457743239a4a345c1db8483218108fe11f832287db0a8c351438794ca14045ae42e78cfe0b9a185cf3f1d81078e3f987f50f6e078a174c0950122423a161c12308350ae604a809104f1) (ReplayFast.packedGroup 6 0x71456140138026018e28389748027018c2f983551c5207e40ff83c912ca0f541ed83d90aae048c16a83bd0026195c42a866d0d021a0c02a87f10e820bac0ad895109be2bba009c12303fe001c02e801b0102254426f829d00262ae21deca4312a221543408a4a86ab001c02e8aaf000e291428385f310aa1a0c00e8abe80c7001c00d80630a0e2902031c5f315460f241ed866b153e020442a84df00c505e61a5893a82b7195c33687fd0ec61fec3d787f30e721c348d281b311663ae435b83550e0e056c0bc846b0a390496003866b135e018e0e6831718da30aa009c12303f2001c02e86531d8636c43f987f90ffa1a0438687c50ec60ef41e781b3024a22cc75c80630b0e1614032848500261de420383fa879f254453143bd8d061a0400e83bc8793192c1f9862b0c5242421dec951170d0e6e2f785f116550d0e3968a7c84a71534129432589fa111215bc5f11e2d0abe24c8552844702d45df41fd86ce2f1a0aed09f07c5052e0cb8894812b17bc11140078d5202541a380071cda09ac0a581bd1661052e04a814b10ea001c14c866b056e05740fe82af06172d2c28942af969620bc28681be83fb144484f8cdc800f1aa40a58367012a2d2c43a80070da206f440a81fd1a12323c13841fd803602540a583670d521b4443a8007037a20545a5860b0cd617046f480d1054609c4051817b1f1e3294740887506ce1aa43688b4b000e06f406882a30c1e182c25a88b5178e3d043238c0d163e13ec1e483c30881052e0fe86a1012a0d1c0fe8365055e052c83486a91cda09ac19281888297006c04a81fd06ca0abc1a1834b068e19ac6428c9903c61c6c0a5850b1fce125418c839b041241ec18586550cae2acc5828b5316b207ec6e2439b9a3616bc321849d06df22342e3430b8cda1fc43a0836f16523fd4185436f971632ca0a5c2af03fa0d9400d809503c62e2c38d866b0b820a840d083191a76052a1a1c34703861aec0509193064b06340889130855f07f41b28095068e0abc15b90690a1e427464c42af812a0d1c3358c8503fa1aa4157850f19310abe1a381c306320ec20fec095068e1aa4335821f056a07f41578bd7064a0d0c30883191d020eaa1a1c66b012a1aa410f82b503fa461415743258d5246143088511213e336a157c01b03fa1c6c33580950d52087c15a86a30ca22f5c15783251716348c192801b012a19ac354821f056a0abc351866510da170415b83471cda09ac0b583191cfa4762192c0950cd61aa410f86a30c82202c12d8c7e855f1aa4351863f0a22143c7db8cda83fb02540f1c5f718fd052e2da8aed10650256354801b0c960d140a588750bf6078c37f8095050e07dc0fe87eb10661b0c3158653055e1824849836f1a510abe57d813b15c507de43a866706ce0d147f68d0b059235dc1248c51230a062e2d282f4812b006c0f186ff029621d45a583670d52143428481f7012a062c1a18b8b079e192c3168655016229241de8ac483c70c942f7919d02960c940f182af0bde0d143548a5f192626fc58c853706df21d42fd8b4b06ce0d14354864b0fbe1ae4153823d075a09c40d18a59191d078e192814b10ea2d2c1b386a900361434284818b03c60dba04ac3450bee34c404a8017193d0dbe8ce83438c961e0410788330c5a19540588b13077a296a192c14b10ea17ec00d81f7152a0abc19283430c523efa1a1c66d10661fe434186c3171e04ec5bf43258be22842157cb4b10ea0d9c1a286a91fda46fc68582c91aee0dbc65a8249102a31441d6918501e2162c2d28ca483ef2d2c43a83670d5214342848a810316078c5c4864b106618b432a80b1170a0ef454441e38e36249c698418ba37e342c5df881482970d14354801b0316052c14386ff03ee078c15781fd99262a620f1c6ff03fa0a1c1b286d303c62aec33f82af956620ca0f1c6ff050e195c3368657021a21540f181230d0219fc1ea881a83fb0a1c1a286a915562a7c5538457094a195c1b2847883ef0a1c00d8ab710aa1a0c33f8ac9003a2bfa0a5c18b068603241cd818b06861aa43258a5f0bde445c58c89bf09962c245808b0314a62264252909312d2039c3bb88330d1617ec30085ff055e07f40fb83d90ca218bc3a6814b064a1a8a265c18b0686445c1cd8b190bde33fa1cdc01b06ca1b4c38d818b0686467400d834506ca1b4c38d818b0686297c4df839b16122c0c58284a50d5211e6336903f0ff21fec15386c30f5e0eb409d81b105110e6e3358657175636fc1cd8b2d0cca30620c7c18f0a250e6e33887fb0f5e1fe436187f30f9214dc1b286a90b9a17ec351866518422cea1a1c01b152a0d0c88b871b14062d4c419434386ca1b4c38d8365152a1aa43258a390cfe20cc42a87b10ca22d945aa87db19c5062e00d84790dfe132c0c58343221a2a641cd8ab3079f19b441987f30fe21c942978537079e36fa0c5c66b153e2a9c52088810cae141c33687f30efa2a841b2818a89971bfc5278ab70686195c6b18ac888f311e406484ca89a3422458844cb86862c1423c801b221a1c6c58c89bf1b7e0f54419833b041d11e600d834316a6443438d8a0310660e6c540418b868a1aa4285850d196a062a1a1c66b05160d948dc834288af0a1c54f8aa1154e195c3418be288471424540428b86320a2a1f6c5370bd6316a1e7c3d5115d00761288ce70a62)) (q (ReplayFast.packedGroup 6 0x58c238476784aa087a396c64f0fc91c9632790888e431384257471181ba3b7a384c4f91d991c1e3298b7d1d851c0e0e180d08dff192c3458dad10651b9e15d80b684f3198413c4531804614c409046bb8a8216dc3308ef3116e033c151840519911ae617f89628d6f1a94613469f80ba3a9440446998d4a39b2348c2c9195a0bd233ec555010119c616183a2801f003c3f14651819e403231fc6490c5b093422845e1924a0202000c415000103062fc8c5c802f005c013820701811736285850d110e03422dfc205040600c2000c00100ed01ee06e807a8b570a8c8bf85a50b2a0bbc2d545b580ca023c2408f0285030a041188c548b6716dc8cb45af893a13522c5c1a100b901ae1b2806b0da5161e0fa873a83d307a420245738b2641b22b0c5531ab9155e78c855383ea006a2a6c47b08ba203229fc03b00ee3e5406e8d9a8a5f260c50d42ff819e3d72065c2ff01963cb222acd7908a9134614b8c4c89970a8471f8c4c86bf0d7c667447f8cce0d9c182447989321b9a13cc5b70cf9094e126825281ef09e407b827a88c7449469e8c4c866b4204892833487c70f8c1d54309861229e222bc8db1af911463218ca71869111660f87db0f160aaa1fdc6670ac20fea220c681056d0d8e3548363068e34b2211cc47212507865da839680fb078403e441b848e13521fdc3ef099a0f9c4c643f386823aca1f6c64d17650fae28284fd02ad0f8e7b483a887b30d1469643af934226744d28999075e266a1e7c0ab0b390bce01582cb05e50d8e43a836716960de43e3896314c20e9a034c2c906c601a46bb43c98d1a1a441d843bd8d0619fc4f243af87b611443d343998946433a1c3c2c9123d0e06164829d06823ca41b887c686ab33dc3ec8c62860f199c18343258e5a0c921a1c50f01a10c961a1832518cd019e333837100cd0c5e1338012862b09348c8416b814605aa183c37111550bae3cc8d7485ab1aa41a3836521fe3ca41f586a280d701ac40b41a181ce0d1c3358555000e07d443186a903420b5463f826d0bce17dc33983ed0fe626fc3db85b30abe048c1ea895108fd0b56354834706ca087c12a880f067219040d481631111068600380e70cd631fc13381a0858700bc66042898ff61ebc61041ff9cc23b0a092c3870a0a04920e2c41b0a0a381a092c4fd14c5039e2aa80e7002607d486d40e7824a297c00981f50736039a092c01303ea0e6c09280e68027006c0098a11021b17c4009801b021a2a5416a8655106619fc51c801b000e004c0868a95051217c416182eb05aa1954419868303fe071400d8013021a28ba0ffc1ff14dd0b5600d80130be2001c0868a9505120b0c54482eb17e606cc8798ae885872e6c69f86830cfe2db45d4829d85920dc448f42898036001c0098b53021a2a542f8866b10660c5c0e68ced18550436009801b08460a2414e85f11a7e043214ec01300361424864410d8be2004c00d8bf70cfe043441942898026006c211801b00260a2414e85f105d6287432a88330a1207fc5c4429d853a006c00985f10a0e0b0c42a86810a12289a161c0130036273a14ec01b0026108c009801b14ce17c4009801b10aa1a042848a8c8513006c003801313e50a1e84987a9051107fe164815a80c71a9c03141c583660c1a031c50d0c1e42c42858b768027018c00982d5038a46741618287233a0f244b283d502462544819829c838b0b540ff80630026297c00e89bf0cfe0712175c64b0eb61d7468b87b085ab006c38d82c3803a07fe03180130bde07fa14ec8330caa2b6a0ffc29d233a07fc34182871f7d07fe38981ff07920b0c4b2429d9622297c34181c59a7e2c92009c013053a071416486670a1a1a9c284837121620d0437d90c70bae461472e85a4853b00740e2c0630bde07148ce8a470a1207fc3418c531f7d07fe3928fbf0d022dea0e2cb110d061424592820f1a7d056e48f8d9101b1018e031801306e217cc0e285030a0e00740ad8a5f233a29320adc4ff0be61a9c28480b12162337c0ad866d0bf614dc2318da2838b018c0098371059217cc00d83c907aa0f6c04081ff233a2594091895109be071414e90c702920b548a090171a490b562f983c907aa2594091895105aa1a0433f8bf085ab17cc1e483d512ca048c4a8919d0c9620cc401862d0f362bac72f8ae6853b17cc8ce83710592192c8028833218e18b432a80b107322baa0ffc5f3038a26fc33f8fbe838b0074031415b99be02c46df410d8c5a192c2848e690161018e2f9810d233a018c0ad41798e4a1424389415b8be604340e283c907aa25940918951233a3efc3408ac6821b056c08685f300360f241ed808102f207163418fbe82f329540e2862902f107164198655162505e633687fb0f5e137c28d8b16821b001c08685f3233a295c58685070d0620cc32a8b1c821b001c55f868314da17cc7df40c984620eba009c013019243f40ad40c9838a0434009800700ba032432b866d0fe61ff439c876302ee07fc09e80d901da0a9c7b98179070107fe00d864b07361342064c0c9160507160868013000e2d1c32b8b1b210605da086c0130be64674086815b94be0496284820e821b17cc009919d000e017400d866b062a043442a8c3d0b8204941e98702821b001c02e801d16021a0c5a0401380262ac432b8007159a19b43f98747148e0174553810d003a) (ReplayFast.packedGroup 6 0xc78540e989a637b40258def0006119c235845d08d2343c1868051033a365c0b6817f1b0a03a473e8c9c81d306446188f950d921c047a18d6709ae32048bd40e387ea0c0c6f9409f9e1e365a04dc4391be901ee21e8df480df0df464e80e1011601bc428839d1bd6378464182831bbe2ccc12f8bda80df09bc13582611bc22f6c86c8dde80c3124c02bc6051bed012e2148df4808310cc6fa4039800639f201acf8f1a1d0026235879518ed000e01a80fb013e37cc06980571b2e00fc0018ded0082327429f803b0d921b2c36787010dae1c5c0258d85001231dc48081b71a1e14540768e991bc213a41bf81571bd6042401c40098012343c02b8d97009636140b78d4300a200d408980610261012e0018ded01f6027c02b8041193a14fc364876500c200d46f980b9023a05a463580ee8013000c6f680fb013e015c0208c9d0a7e1b243b280611b2e00d46f980b902e200246c28df1023a05a427485808083018402b8d97006a02e40748d0f008205c40ba8d851a864754025894c80c305b40018ded013e37cc0308c9d18de0284687406182da01060018ded006a015c6cb803f0c8a190404f8df301a602e407980e91bc2343c020846b18ee1b6c38b86171bee1a846f5837f050606e424f8c7300c204fa001c03500ae365c01f80fb013e37cc0698003193a03cc0748de11a1e022442d84351bde019423e806f01c6350c01e809b0daa0e9c3bf8deb050a01ea071c43512d501be0ba87de807f06540c98deb00730bec6b3400982ea00fa001c0571b2e03ac6b3819300de017c01a809f1be6034c42d8def08fa03f407680531bc200e436687ef1bbe07bc004808f011637c46c2811d0005002603780571b2e216c6f780fd01da378402f80eb1ace064c04f8df308fa014c01c86cd01c637ac004807b8d4237da01cc06f006a027c6f9803900f6079482240e380de015c6cb885b1bde03f40768de1013e37cc23e805f01f6038c364803905fa01ea075c03502323d0202bc1111bda02d405e80bb192a378405c8c8f1a1e03c464e80350c82191c07d809f1be61a5c364872701d611846f883c30e12404c6c285c9100205cc6a1811300ae00c42be81ef1b7a40f46ef4111817a02ec05c8c8f1a1e03c464e80fb013e37cc235908481df13a42c08df080f7327407d869700f6343c0768bfa81d703ec842403f8222350a01ac1ed1bde03ac6878035007e37b404f8df301e6378420f8065013e37cc23e846b076603c46cb80f31bc2022407186d501de37d20acc67d07c100fe7d7803581d6343c04f8df303da37bc07d80bd017602d464e80fd1b2e32540ac8df5007e00d417e8dec806b07d405a80bd0176365c64a8de1013e37cc01a80fb076a1f5c36c87730eda1a7410e83e10c2e196466c902f20c900fe6f08dbd00723ce401f42fd886615ac040415981d602d405e80bb03da37bc07e8d97192a37840758d0f013e37cc2308df109ea185c6fb8f1b248503f66878c9d006a027c6f9847d01f6034c0d8842501fa1b6438287150f061e4c15386970d920f7c6f68159095a15c42308d8507fe37c20acc089013e37cc23e806501a630c428a85171d3213a417e846108da37c427c8d8502e206440da81590efe0d3c19542fd81a602e460d809d0d660bf21efc6970d961dac01a846b07bd03ae0f680fb01a603a464e84651bda03ac03b80370fbd03ae36481ed01d611946f68d9701da378404f8df31bde11f403280fb0c2e37dc6fa843307660e9e1a5837f01c60e9c47c446581d6365c0768de101d2327404f8df31bde11f403280fb01a602f405d803b1ff601dc2bc86c90d9a1d9430b8df70d4218546f585c9032a485c3588ddf0bb237c20f6c0bd1bea10a40f68fba889b134c6f6442581f61b3434b441f8c2e37da01ccc9d17b600e46de406180c2359a17ecd43022237c207dcdf501f6103c2b980fb017a37dc17e900d1bd90bf604f8df3082e327407986171bc103ee207809f1be629ac6f78411228a37b207cc7810dc503be01f8ea11b79027e06980fb01de03d46f08d0f193a00d407c82fd00ee1c746de840f17c2027c44d856b0e42171a04fc09f1bee03ec6f080f5193a03bc68780f90e3a2f8401a80d300ee103c2b9440d8a420fd611a8df481f31b2c36b80f91b2e03bc68783f518e2350a1fac6cb0dae03d464e80ef1a1e00d407c8d9701a602e4206809b022305b40b88d8502220fd2206cdf1081a107c6f7440d8d92027c6fb80f5193a017c0778d0f011203e46cb80fb1bc21204206441f9be21b2c36b80ef1a1e03ec6f08ffd083e37b2206c0e307671a846f5409f81ea32740778d0f006a034c3cc83b3113601dc1d98def090a03ec6f0828501ea327402f80ef1a1e022407c8d9701a61b2404f877f032236121d9c7991bda03ec6f080ef1a1e02f405c8425080a103474383b309d237c42418465089a1e1436f8ffc813f1b2c36b86c90f3237b407d8de1050a03d464e805f01de343c01a808901f2365c06987e50efe064c6b3809f08ca37c442f816d19d51f9624284831bde428c6f84799883e37bc24280fb1bc20a1407a8c9d00be03bc687808901f2365c06987990dc61b5c63887df89a6350a3ccc0f91b2e1e060c881930d7336146328d6688971ae428b844a8d731a2440944c9899232ac018413382661ae465247799a8231a41198d4888e3))) (q (q (ReplayFast.packedGroup 6 0xee156844a807308b433290ac806b258c10f4033994a0a6c7128cd5046e3772004ce031c9a15fc72540058006012c0004003800600fc6f94003806637c40028ded076e000c64e80e1082e117433e90f8800b00041e08405092a0002001c001000600ea000c0351b2e00040cf81450a4a00d46cb800308fe0742000c0351b2e000c0028f8b02da3e3c68788410001001664e8009006a365c002840f0a5229aa002c0351b2e14940d180051a8600dc0198df11bde0ee4240840d1be6038403b86c90ede1d948b586b3089e17f427490531bed00266b380351b2e000c0048df30916027a004c0331be200d46cb846108ba343c6f680530b3216240b68d850012038473d8c9c8013065c24d80051a8604040198df11bde120403280351b2e023c0d18e7b193a29ac01b807700de00243644035806a010401c804f008a0184535404f808200fe001882c80730104001882d000a350c0278c9d006e037403b86c90e021bd40198df1006a37bc2408065011e011468780391ace04040c981370efe01440d481af1b0a37ac1ab8f98807300e40228d0f00a6024402089fd006a37bc0198df109020ee40028d43009e327401b80dd00ee1b243b783fd0cb201940478003186230cc0d68051032200fc0ca8d851bd6045c81d8c87060237dc1e2857b006207543578105020e18ec26e4051812200cc6f8848107721dbc1fe8065011e000c3bf827d01a2126402b404f80720104001804e808b00146a18175000100e600180450916010401c84b6808b00cc6f880351bde12041dc80411bda00e4028805f07fa01940478df301ca117407c8579000a350c02280331be209f43028df7093218542e480810aaa42fa01ccded008200cc6f880351bde12040028d430a2a14846f980e508ba00e42568c9d0f221b5c60d80618092343a02fc041006637c401a8def077212043b887730f26014428a85211be6039422e84ac80a300146a18045006637c400180511cee37ca028c76b08ba0562020c04100a201046f680331be214542908df30072327421f8df480a3026c6f6840f006637c401a8def077212046f980e508ba37d421f8c9d1f2a3fec36486cd0af21dbc3b28581089e13a42fe8df70932063c07440358096125420283cb000a216c26a40338066343c01a8d97000a350c0ba807b000100ce248807b1be600d46cb80051a86017c0198def1ce23a1c85184e9085636143708c9c806700d40028033193a1ad41a480510a46037c64984f91fcd01460198c9d0d6a00d400280a701bd00ce03d8df308fa00cc6f683b500ca017c01a8d9701ca00146a18045088630c46198f951ff61b243b787010d3a196402885150a2e029c6c2808b020606440b7812702ae3e643578e53097a0afc29e87e880a301ec6f980331bda3e54367871708fa019401a8d9701ca025c0028d4300060144068827d00c2361427c870908b200b41e8860f10322a0a030c08b032205bc388405f806637b420784111d0e37ba01ac00301aa37cc01a8def00963a1a01ac0331bda00d464e8f950d921dbc36680e100be000c10e807f1ace02940cf81451b0a022c03081991bd60ddc054406188fa025c0018f0304fa0184068407f88fa00cc6f68035193a3e5436680e100be000c29280a70152361413e808b032e3c0a01ac035000a00cc6a180af1b0a05cc000884101ad00ce0028d4300fe343c019800102ea05cc6cb80af1b09029608b8fe880ff00146a1800300a602940b6807f193a00dc071840f085e37cc07080770d963b5c07740e380a6000c0528559184e038c6f984870a5612c2071c00300a602941e18559000a350c03f8c9d006e05b40718def012e105407080770d963b5c09480ff0202040c0188d671b0a44fc0d283fb028d01fe029800300fd036e3078bc08067000c0198df4800300146a180eb1be6036c0028d43007a03ec64e80011be23d1c82b400181f632740798df301b600146a1803d0132038c6f786ef000103ee7d780f39be600146a1803d1bda31dc36c86f101df04a40028d4301d7040408186b881c7108474340d7800a350c6c28173193a000c6f68c6f1be60356243809f8a5a12d203dc4870006148425a4051800a350c0d681a30352359c6cb8d8502de08aa01dc42b010900e67ca8f4f0a9900160028d0f00a2000c7858c9d007637cc01c840f084242142358dec807300e46f88e8700a100e601d8df300063c2c64e847b007100160018005033901460018f0b193a37bc01d8df308fa00e601c844c807714840714039800a038c28a80eb1f2a3d3c406400581c614540b680051a1e01440c1817f1b2e36140c884d31bda00ec6f980e5036e1c543668f950072327201dc4d31bda001468781831b2e05fc6c2819101c605b428a800300f6327401d80dd036e1c5436680ef00ed01ee001848b00f612ca002c005089900260cb86f50e021dfc773905504fa0d5c16f831f06f637aa002c00501aa035c04f8c9c800b05b4071851500063d0c6b380f3087600148ab8df31bde103c23e800881e70f540b68515000632746378df30a5a365c11587150d9a1a5c077c89b1bea122479040ed89320342075c00308d6067468740e9877216d48b5844f04fa18142e491851bed038e07183f51be6282c2528a1a81c7134c6f683f51be6038c207804b1bde0ed407480eb193a00ec8748f9481d7) (ReplayFast.packedGroup 6 0xa626f8001005228bc85785ef143617443f887410ff21b0c32a884d109207fc0fa800f03be277c06c829d015e007415389cd141e27c40b691a30d8234ac31182bd094e04d41a986031dbd00a626f84e30002286c2e887f30e72006c2fa8543005207d403e85430192003c18e8d5d01ae02944e6400189c6014c030800f00f2024404d83e90bea150c2b7807d085219cc3f987390182032418e80d7014a00046ae89c88003003c0008d5d0caa19cc3fe87630fe61e7400789c513260ab48798d5319a206cc108844b0362048c319897900be09dc8688a0c81af003c78c8d5d05ae270c15d8667191503260078f190a8601946ae82d713860aec333888303f9019635480648183003c78c89e3014a35744e840a59fda0c74183409b8ce61fcc39c800f1e32436c4f08d5d053a273a048c079001e018402986730fe61fe4361809b0ce61fcc3fd87af0121026e39c8f190f6e17bc832809b13c501e633981f50fe61fec3d780790123006c007864b14221bf4009850308b6110439289650362289c1c589e080f307d400781fb0bde014c03080790122287c4f186832282284a048c05300c201e42f7800f03be265203cc5ef0ff21b0c057809100f2026e06c82a70eea284a048c0d9054e1dd44f54079801e1ff43b185ef01b2056c153864708960d6c6d840718be22f52030c0530052018403880610caa19b43fd87af0bde3084007919d133501c632a866d0ff61ebc6108a1080c3014c2a48609001e282c28185f10ce61fcc392881913b5014e0298a0b144217a433f806080a7195433687f30ff21fc439c87470f921f14361805300e2024400780790d1213f4282861b0c3a127c2558a15070620ec50989811eb6008446385390436130c13f84430d6616147f784fb0f061e144ec81490e3e1bac15f894b06b20a0416b407980e20e2403c409180a601c450a85fd142501e669f867f142901c632a809a80a7195404d86551ada014a02bc06700b9014e33687f30f6e284450a800f1996266a014c3e90149003e00780531375003e04889c1001e138c2708029136212bc18189b51f7640d44de402989c600a2001c3130996084c001400f80ae26cc04889c10b7a26c425185b700e201e41a5800f137a26c44c8882b136a3eec1fb80c0801f26442f889af001e03a2060c1af06ce0da42658dff05ca30dc0c34079936602444e0805700e216f44d885b7137a17c462685fb136a196403c87c30fba03a409d89af1cca26e2038c5b7137a26441048213135601c4039c31108fd01c62db89bd0b7a26c42f889af01d21f743bd87c300e204844da83d508320382038c9bd137e318c4da4057936602444e085bd1362128c2db89bd13221a9432f85f103ea158c2b4856b018226bc02b80e90fb61f743f1879d0e461d8c11c8e4f04760824108820d135601cc03880c9135a43cc78f8195069631342fd80d712a21bdc34940d78d0626cc2f88827136e1cac849862709d613b40a98446819337241b882c9042a046c5e340c1812227042db85bd136215ac02680c1132226f44d589b3019226fc2fe853909c2098c4dc40c9812227044c885b7137a16f44d8856b009a03044d582130ad2158c03e84e1095e29fc2cb40c186223eec41084d881531aa486f40a58b72181a014c4e100520f5406040298b6e26d44dc89b30a0626c425089250c22286467489bf095e17c4330882b005226dc28880a5187e3c02052c541175a0fbc1f3830f1e261be416781eb09924752029c0531382029407589b900a62704054816d09c626cc18189b118420f6c28185ef0f521eac3d687b70f121dec361855f08ee10c420e40a980a627042f7864d015226e44bb81cd135e31b42548751185e08d4616405381ae19ac02981a10bde465443a89bd0bf626443298d9301921c1a029c0531365017e4868f35097a127c255814b1225014e4e085ef135e014c4de80e30ca626e42528057207d014e02f89b90a06014c3418ce907a626b2029c5ef00a5017e4e085ef136a142402f8655189626da075c9b309ca26c428489b70e561a0432689af0e6e2642071c5350d4e26cc07589c101c6194c09585f703ea39b400940eb81d613944d840eb935e26cc2f987a70f6e1f6c074c4a300ae188a052c555014a26ca033c31d00cd038e4e080d7937e17ac33f805f1a7e26d2057cfed0341029605780a5137502be4dd80af09c6035c070c4e11371035e4d889ad0d0617cc32685030859035618883d8815f26ec2f989c10342001c0fa8d93137a465441240a5868a20ac0528667053a3a2c164887500d226fc11e82d50bf627043da81f5021902964d581a11382264405283db0153138c4d840a586ca31342fd85f3014a26f427182f71362238c4df40a5874a40bc88e409f8fb2430a048c091179226d432a89b31372026e144866c812326d432a89b312ee141c04884df137212947554091936625dc28389b50caa17c4335864b1362128c2e887f30ff231d484486c30bf626b431182a700ae26bc43a828a80ff2a2c51f407b9a1a34541198c4e80ef0b2437d406f83920704684850b01a101962fa902a801b150c0068203040a3ee4229803080c3140c7df405f93661cac28185091371015e156899080a73efc4e0405180b2138c1f8404f8ca6215c2c2404b87f214ec2c1404586e20bd2020c1f521d900fe2fe82ad13d9)) (q (ReplayFast.packedGroup 6 0xd2405180a101b61a94045808f011a3f9c6c482611cd9036e499825105a20ce41ba80da833b2344612889e82ff1a940bd817f0692308c613869304c2138c0ce855909aa25442628e84833b12bc047808d1b42383431285171242128c48a406d833a1384036896f033901b6036887f0c4a141c497406d833a01b4886897080db22e403681d112ce256c3e8874d184a07020e8cd11033907061b288f480db22e40ce808b011e14244a38939097a01b447a8c250e961e8c0dcc4f109fe24ba036c08700da23340dbc66705920b52036c19d19ea01b20d6cc25117106964a08c24833f1414281886e833b213474b86250a0620fa0ccc8ff0a12240a0c8c66b09cd063e33581088063190c26384c3098a05c41d181070061061e12580a10a220d0a0c1c00f1e3a00a209ac135001d05c601785f70aa2093c0b84177996a0f220b9cdcd040d05c62ef87350bc505ae16b800e82d300c47c6813082af3efc319815682b3466c007415785ae0b9a076c1a301d9055615a87c682a715a42e1414d854221b41d4414b879e10120a3c9f7000504fe41986ff160904ee33383411d660dc474581a9066e1a8a09bc6891c5104d678e89de82670ab44f9412b85321342093cca500e1047660b8cba8237068c8134119823211ec6d941199b6a12046dc411786ca31e405486a3017603fc0e540e38a061f02070c64d1eb100a601489df09c20182014c02901c627942f483bd01c225ec2828061085a138c00140e38002045c08c80e313c1046600184a90a2a018450c860713c63b1c4ed84af2069045e4ec8061022e27842de800309521454257867b187603844bd85f100c2045c4f085bd0006145425784a90b6e278c282842d13b629fc1fb8c42822f0004071c9d9000603844bd85050bee038c3d68c2081c3045c4f280e100c1045e08c811713c50466030811913c224942fd85e900c216dc33f85150236000c25489d9095e140c211411b89c6018208cc9d90a6e0184271800311ee1ef43d78242822f276c03084e306aa000a075c64b094a03ac314903e8227195c80a41118c962c3c00d8ead1ae101864f389db00c2042600084e680c31954325866d0fea14244ee8b0f13b100fe2f4803e806717bc1ed83988007003c08880810006282402a80330212000c0304033800628242a980710066281c2fa80031412044c34986a90d4e27a401d8a008227000c50481130e7e1ff453a866c82273c641a089d681af3ab43fa88ef05ad000e0198a07039e035c0198a070102286450282df000601c206bc9c713d2003c3278033140e01542fb8071055a035c4fd85f101d63e6c50040d781ae04462f889fa81af0d244bf80710066281c4f482ad001e0a744eb864f029a138450040338066031684c808080670204019807113d20ab42f4811100aa16dc50285fd0c3a1f6c3f187390ec6003c32790f30f6203141a0834913ae2d3c4bf40c581ae0442019c07113d20ab42f481110b92044c50285390bfa18743ed87dd0e721f243e185cf218608f44e38663001e0314040834b0bf215dc01981f51e320b5c37389d6806717e48cb81330c86102c01941138102044441c85f9227e317408981ab0625044e75481119412015408885e91581044608883cd13fd04462848a010a0627ea038c0711336140c27f89a10a12267a086c001121e01c44cf84ff133501c6038804f1346266c2f9800f021a2694271899907b61ddc4d385f707a6038c60f899480e3013c4d1899b0be6003c4d485a903ea001c18e90f7187a00042e3404f809e01c44d4864b133a17443fa8509133e2c3c4cd407189c2013e03886b700e226844ba899d0222138c4cc84a9001e193c4cd84af009e269c50c8a7f134a0fdc62282b6809f01c42718999134212a4007864f0a0a013a088c5f1133501c64d4800f1342006c0fa8071133504362bc84e109c60eba07bc68d01ee44da084c1f50dfd00368d6800c809719640254107869205aa07dc6ad01f504162a085b281ff071c15740fd8bee055207dc0b9044503e635b808081e72b6407981f500360202079caa515b22b4402a80f30be21bfa079cad10a0613fc569850915a903be2db80ef0a82465a077c5b70d7617e42a240eb894a32fa074c86302d1038e2f886c30f161eec47b83db0a660aaa070c5f70d31035e352896c81931a9432f838081830f9446440af868e1aa436883ad0346184a052cc51066500360068530813733144a8400b863a002a048c67b1a9501f61ed85f303f624dc0bb40798b6e4382030c01b1411017e1a28c9280a707ec4d4400189be138c0008a17234200740078a350be230843d485030e4a279c3278053147e11c42208a2c80a717c4281864f009f19fc78040298c9e003a00ec00109c600a451d864d09be28d400e8a3f0cfe013a00ec00109c600a451d85ef0c9a137c5438a35003a279c3418052803b28ec51a801d142e07d461087a90f6e41941e98a3c80a7468478040298002138c26f8a35005228b4340800f0c9e013e15b8a1680530fa400084e309be2a1c4a8812300521ea43d78739001e193c16e81f5024228fc33f8cae8053000427184df146a308450b400189be000450d86550ba21fcc3f88029146617a485785fd0a72210c007804f0412014c517858b03be199c4ef83410089014e22184df07d222bc50789df08921ca45128fef130d) (ReplayFast.packedGroup 6 0x28ec029806513f1022e02989f9010e022c03083650da5022e04689d5010e263c02989f90d52022c30486650d460d2c50b800f0a0e023c51a8509145a053c511408f8a0e1a0c2f7864f094a3aec68e80db02de1d348b1408b801e02344ea82bd0115023602989f9001e46547f68a3d00520afc87789a8811728f4877810c810f014c0f189f880d70d941a3806b04a224ec05083390352183a036c05313f2141c281898f021e28d2029c053147e01b45168681001e193c50b8dcf0f821e6c3638a2280a726a40368dcf001e193c5168681142e17c43d887db0d161d8c0298061055a3c7c30e834b0549014e0368dcf142e003c0438a3b0be6014c39d408780da373c50b800f011607d4043408b8bea150c6e78a17001e048463083d5000617c43928444810f17c439d406d8a120422010c20f05cd004603680110fe619ca008c011010e0a74010806d022219b2043c0210e8e01b43368655115a309446e4021801e00843a38c2500da1ce4008808711ae022c16b8d7b057622ec8a780a70a86006c6538203186a199c324408b8e8e3094010806d03ea006c05381fb11090086008873900da0d042fb8087004211c4349801303ea375c16b82bb1266059466186951781008601087fd0ec61ce4008808b03ea056c32382bb0c8a0b6407e89428117004439c806d01121e7416b86370c7218bc342808b011e0672044c53103ea0b5c15d800d801a075a008c0e30fe61e24089808d01f224ac2f9808f0112137c48b83db0021044e07c806d00420df402e89550ce61fcc38687470f3a22cc49a887d0c3e044a07cc08d00da256c3e587f50ce5023607c832701c61fcc3a3806d011a06644048112833303e419380e30fe61e24036808d1012222c1a08f9b12aa11cc49540f981c61fcc3e4879d0e8e01b4010837d00ba022c047808d01f2258405382c90bd2174c0cc8635033b13cc49e40f98e8e01b4010837d00ba021c0ce80f905923fe431682c92246314419e419d8e8e01b4010837d00ba0dc407c419981c61fcc3e4806d00420df402e8667011e02342618bad1ff214cc4b085e90ba5058e33f820a822301b432b86551185008603680210ce5029e4588c2511d100863f980a700da04440d080210d52222c74a40218f92023c046867f0bd2174c01083830c6a18dc19385fb00da06843ce87470116023c04686a90cca1a8c1a5836509e60ca447088e90a12309c4ef8d0310cd044605387f3022217bc3a387c912b6058c007806d184a4674442416380da3fb44df919d1125044e4df8c2511e104463f990990f921d1c4588c2511d23fb44b08b2f0705029e05381110225029e0b1886b00da242433f85e911fa34fc68180a682230a74088411382261fcc3a3819c82c7044c3f987c90e8e0d24088806d010e0674164829d2246242434f824d12b60c9c48284511ff1044e036866d0caa23f2088c89f117e01b402e8163120a044c3a4819d11f6003408888fe82c701b445f865700ba022c04780e70cda23ec3f987470f3a067423888ff09fe13c425e88fc81c719cc03640a78a020662036c861014e023c07186a502c601b4439887710ca21c427e8e550c4a1e943a68c25205a219a036c0e3108a01b40b188610d4a023c2808625034a240c47e8e550f4a1d34816819c834b1404312816310c2003c352808b011e069449884bd09e21e943a68c25205a277a0d2c5010116023c459870b0f3613ba0cfc6a50275058e270886081f303e401440e381c62184053806d0d4a058c0d288d10682067a0d2c1a502c622cc38787b30a3506960718861014e219c28486a5068221dc0cfc693033e1892071c0a7103e038c0b1c5091099038e07188b30e161d1407ccc25001d038e036883481b7193464840a781b61424053892f01f2036c0478089128e038c27f87a10f161f340b189710046259c2f9847507b6137c48c4163814e05b43cb80db12b62e5c4b340f9814e23d405380db035a1d2c3d180e30a12251a071c0a70116023c49c84bd0371036e05389591172036c4a380f90f4a1d340718c2511e9038e05380e3119a22e44ac80db128e13f4340864f01f21e8c402829d17d503e60458f351271036e05380e3119a036c30f88f481b7029c45c864f12b21a0c06d8c2481c7029c45c80a712b2038c281892e81c7029c32780e312e219fc49785ed2049038e05380e311ea0af4011847112ce251c34083d3064e196c2f7878f162a3a2425d8a9a81c7029c036890b0c9e022c341834d22c6036e497874501c5029e03684e102c6029c06d808b0112023407c81a9035e1ba467c895d189903e6053816301b6421c32f86e90e86412c62b802b0c92144c044808f011a34640678499092a0c8407c832682c7029c06d81630cbe12447f3845504a2069419785e4834b04f4011893b1e3619c20b1c0db0112029c047808d1a321ba419890f481f3349c1148d12814f036c1a4808b0112029c0b184710dd206246b58cfd216e41247898d0119f6104427180f8814f036c1a480a682ff04bc2ee40a78986197c3528c9303e21794053889081b70d24045808f011a05fc35280db03821a4c64982610c4a22846c4861909221be46c58c291b0e048c23381a511ad0706352817f0692022c047808d1cda324c1308fe71b11036e043817f0d4a036c05083490a2242ac130850f06720dcc06840db810e)))) (q (q (q (ReplayFast.packedGroup 6 0x20426c8b5b008901be2928d090346197c1c69069072201bc03f80c30a1e11e4354827907ae068c32f864303961274083891b09a901fe64280d080df1aa41c8827907ae1a8432f9117017a070c0f48d5700bf152c022c5251d32031c19d91651c35007684c801c807b00f40c98384806b1264351401d831e00d400e8347008a19ac354882f038e017c2858cb5015217541d6405f86d62f5a01ac01d16960d9c01a882f04ae182a01ac01d06ce199c1a380450d520c2c4758007035209b40c4401d803a01bc022805f068a0d94369807f0c82317c407801304aa00d4074407f8d52175c63c406f808a01fc43a806e80ff017c8b8807f0026023c8cf82c3217a29ec650408f891a1d5203fc6a9008a0d14047805f00fe18545a5806f83422a04037407f80fe183400980cd211a32d2066c3450d521a841d6407f80fe1aa41a2808f00be45c402280b9019a1854836801302e23de407c820680ff1aa41a2807f011f0a64085407f891a017c30a910d095d01be00981f5171203cc7df406d811e27da02fc1910a1634243329171008a1aa41a2806d00fe068402f8a810d462dcc07a806f04ae0ec4774801281eb06845c4864b112e227449f816110f101fe1a283670a1a03ec0688c85062e3a5a02fc04503422a0402f406d8a1634241b291b901f61fb202fc0450c120684864871b002607d409f404580da011484c86a90026218c161915f00be031a036c347213e078c288850f2132142433586a9196a03d40e18c9901a201b403f821f07420a8c2e088b5000e12d44038e7f0586477460680f980b2328207ac3470d52208a079c39b1aba038e2f88b54808b0d9472c8427067e19ac354807f01c61a8c18c82c90d22169402240e380fe086206dc5f10b51035639c86831e3233c2062cb2d0be21294556906321322c82060c1db0ec102ce3408fd4815b02b42a08669059219248df84510406094a058c52709b102b600786730fe61ce400d81f51e3202b405891ad239a23cc46c824510d102c600d820303ea003c33987f30e7202ca056c01b03ea003c33987f30e72080c05891ad006202b2058cd6d0692006c101800f0ce61fcc39c81f51e321fe43618d1f016202ce22880ad8a8219a40d580ad0c9102c646988d9190a128c1538622815b191c15d88e709a9029e102801a802300443b4409f802202ca043c0110efd01f604f8cf680c319ec26c405586220d9c0534033801e008c423803313de03544e58a0d00fa267a019c00f00660ab44cf40338046283401981fb133d00d60d180a88047026400780f5006a018404380ad003607d40118055177a2ebc2f885030dfd008e2fc834100360ba410282030162008c02e866706e23a2c2e58249018208a402240b1803607d46ae80b116a22d745a48ab50be2036a058c341063a0efa056c00f006a021c04c858f015a01545c98bbd01e62ebc156828e815b006c0fa80ad0cda1fcc3fc87390d863c644ef8b6b158e19745bd40ad9ada02b2043c00f0162021c26f8b75057e19b43f987390aa60b5a043c5f919dd01ae05d80bd037d01860008080806b003c04c803500c202c415f866d0fe61ce416b81f5000d00d601a84df018900d604c80c506ca3e1c0358345006a03e4320880f01fa021c74980a8810f199c0d08665054e095404380e3180a2d7c5d58c0681fb19046f3851281f300d41b28f870d521a8c24c80fd196a03e40d491b681fb0d9435488eb015103e612a8012806b0d947c383450d5203e43518499006a34240578cdb0352451c003403586ca1aa435184991f0e06dc035803481f30d947c381b7034201ac18a86a90c8218f4332880f18be08f40af80f9180e202460240f98ece04e2035c36500d61b4a07ac09900022f0a075c7390111038e57a8c1d15e5036e15680ea814f197c17984630609026627189fe811731f4045408f865a021407a91451762000a045cf8f068a473c02683c904f501fe32f86670632426403f86a90cca199c0a683ab0cbe17047c9862080ff01fc28486a90cca199c0a680050cbe1904047895f1cd6179c04c81a101162d5c5a1868322822d5204cca3d16ce2af458587e11689023e03f86a90cca199c0a6800507520eac32f808f16ce2af458581fb0d2617041338dd2811f14240d886670cca06840458b5715c2101a03fc6a90cca199c0a683ab0cbe01fc7c9808f0b82188402981a1139d023e732807e8117304457c821316c901fe35483ab0cca199c0a686670cca022c0d0808f213201fc5fa408f8cce022c0d0808f2132199403f8c04811f199c04581a103621994591909900fe3042045c65f0cca28f484c807f9d4e01fa043c65f0cca18f42fc8575153a465a03fc65f0cca170434d87fe80db34241a140658212014e032850900fe285c036898f0a0e014c4fc8a3f1cca28ec29b800100060f6c429878d109501b603680531a2227e2036ca17147601b41ed8001141101b62848065147e014c4fc81c7068e285c2f68a2d1b9e01fc0368189013211d43c3879b1ca6288a036c065147628fc0a4806d0f3e1ee41ee406d80ca28b450b8a3f212e288a032c08703ea003c0328029057e429c0458a3b0bea285c03685f1001e019401486830e59021e0438a3500a644344fc4087811628ec043898f001e019401486830c9e141450b808d894a17c409083d50fa61b7484940658116) (ReplayFast.packedGroup 6 0x19fc59f8f16805f00bc25283f302923fc4011861f03ee2cfc8a0883714ed00be1b883f30682199c35280c9189a04ec27b802e80cf0074033406d810215948df866701020dc41cb8076801746fc005808080c30464043405d8a12008a026c1d9002100b603c804d003a19ac18d807f00ba01142fa8543235a01f403c8003040a080c228808f005a018474f811500da15ac2e285910fee097474780b080db134c30340618a2a000c26a856b197a353401b80611d0e01b48b385db0a5a05146d589d311820baa030c5f5000624a44658ee300c1023e10285bf026244ea03fc05d00f2011403e81f514a219cc3f98739001e35742d48f1901121d5a03ec05d008a17d43358349106101e600d805c80df039c893818e80c3149c036405d803a01840c7805d01cd01864e7866b09ce0074006805da24e0172029c4d9000500fe1f383ef181900ce03f813c8047008c01f80330d4a309c513402380c2019401f801b00de0d242fc82e900a60174011840f00e615941cb406180c2019402986730fe61edc01189bf166a3754593406180ca01bc02986730fe61edc0118061173e2e8c6ea8b9480c30194011803f00de014c02e86730fe61edc0308c07128a2f6423787a7180201a4605406180ca014c01f802300de017433987f90f8a17a4030893f17da318c602806917fa419c1568af080d314342e6806700d501862f48065004619cc3f987b7233a375456e405380ca063c893803f80c200fc270805280c3003c4c2801303ea283428380da80830d34362403f807e023c4f7403f944a00fc52e80b7004500fe01f8a25130a193c28281b30082008c25482650a3e0ab43d48163158e2bc457a868300d22b72020c0330c9e008c25480e7171a17bc0d98f6f0a0a1a0c3be8286807f0104054806115de00fc0198bfc807f023c5ce800f00f235ec0fa8531020a300401f8bfe80f3023c5ce873d0e721b0c3ad8f1f0696313404c85fb12a62f4a030c08f008200cc0308b9f159e008c35280a9014a43842db8ba100fa0a445d140618082008c207803300c2029404780790af202bc2e190e0815f018401180b70a0a06cc057864f02c628ac03080a9004602dc28281b3015e1ce46bd81f50a6102de0d98aa9055a05445934079895201e45548b35166e0a3450c873280f306cc282864f015e058c514807907a6301a03cc08f00f102be3d4802309521472054c061014a023c5838b49024a2d7455a864f10f61d6c39c8163014e2d840448b5e80830184052808f015201040578b0716922d745b1887b01ce1d6c0758b5e815f00340548041011e01845d28b39180621ec3ad8739014e022460440a9811e163c03080a500ba3d346078ba5180617a43a8802280830184052808f00822e940068b488083008c020812516ba2d8c0d984a909710106011800f057a02a40068c09180617bc0d984a91ede0a9c1e980d9008228f2054c56115ed01860528a6300c200345494061814a298c52580a914ba023c5388033151a28645478061069632c2054c08f14e2292c5318a91007e2a3c019807915190296333837101520b2405780a5180502be05480af064a0dc406380b70b1e058c1c38c0e816f199c1b882c9014b31341f980b700ee03242cf80a4818f1ea401184a9053a031c52581b30a39031e3ed875b09520ab48798623036617a454840af811e067c5d240a9811e192c33987f3053a02a40638a7302c62e8a054c64b011e19cc3f9829d0682003c0578c010d3e02a405381c4818f008c33987fb0f5e1fcc32584a9018e1a2483181c4818f058c28f81b3152102be0b18c00811f023c03740a997fe02b45fe40a783f6229a047c4e1144a138c001800f130a193c28284a90a321ea40b181cf1455023600981f5152a04dc52f400d802607d46ae800e80170b240068f0d02ca23b41f7800b12a102061a082c90cce18fc745407f8142028c1c382c906da24cc42c815f0f7d01ce0538667003602b410185c5186a15144c6406f803a0192034c64f0be2161c04640639b96473c64d40618cb63c7c3ac8eb480bf357407185a8804b0d2413a81870049015650187b080a30a74286850900d6018a027c7331e32347a022c01d00b900e6054836523720cfc35480390a12071c0e480450d46175c07640458072071c0d1833f0c82317c2848f9b09be17e40dd4039804e0422017c2c90315009e271865f004e01a41498525073e0d94626811f0346445c2948c7d111203fc2138f8b14b2052c06980390d52197c0348293228619ec1b2831f06fa045c2d890d70a96328404080511946329454b8e2305060acc398874f06ba066c6be402789c631f40228ea9004e00bc292865f222e1aa4027805f111e01540a9806110a21f1a030c1a30cbe02ec06790e511c9017e5a5887523820d8a02ac65f0996223c10b8bda808b149432f86a9222e00bc01383910f8e1adc52c402f804e445c2718fbb0a52020463e802f00c209a2017c65f03ba4594266805505a5009e684865f0d52011402f8227004e1afc01786a3124a0e4475483d70b36136c2f081dd09b100be684804500be089c017803918ae445c29281a30c22031c289405f917a165443a404580e614940d1865f222e01bc62690a912fa3b843098217015e0114271867b0cbe07a42d890d700bd01160d18ee10c2603c432f91170d523aa41eb82790b26)) (q (ReplayFast.packedGroup 6 0x18c6ed80231bb100b67e783b08007104400140258826000a011c4150005008620b8002803f0fdc001401d89f6008a00dc5bb1f65004e270811a80233e3c042896b01e202e420d400d9d8a08ba005c1e702e5001e03280070692007c0054007801a002c0038543235a17dc33580730059003626f8007001e002c1f486730fe61ce4044801303ea001c00780710c96007404d80d700461d74587800d0aae1cfc3fe8672801b277c5b4887b14d1001e00686730ff21b0c3f9873900160a7400d801d001e01c4003801303ea056478c8010801b006c006800f000e2b8401080128037002c2fb8f9b06821424011800f0ce61fcc3fa873900261f5400d402183ea017a00dc0070c962dfc3978bee80232dfc32e8b6c8017006c0058011008a0074038866b002e0d2401086a71a6a019c2848023008a19cc3fa87f1000e192c0358bef0b9a2dfc5f28b2b179e25cc03c4021803a001c02286730ffa1d8c3fc86c305be19ac6098ba7129217a415690f320c63c7c30e819501ca17fc300809f0ea60d8418f80428037002c00886730fe6001c325801b18262a540b1401b801619ac00e86730fe6142402b80070c961c6c54080548017006c00981f500161424010400b808a02b400d801303ea004433987f30e720074335800b02b100860118681008a19cc3f987390cd6192c033804f00423c640bc87b080370044022802f004a006a017c2c906e246fc4ab815f03c20202012c1f50ce61fcc39c8bc902b1004602286730fe61ce400e80710cd600440568025003607d4005804f005e006c0fa8045015a19cc3fa86670c9602cc0118393013626fc5e280c4805f19cc3f98739009e145432580d50e26055a012c01d008a0044056866b00360094005c203059246fc1a0800b066a01b2012c6730ff21b0c3f98739003a00944df855716e100960128557163633cc590402596de33cc5b440118a2a011400e8071000e19ac0088ba900862ea42f4867f173614540178b98802300ec33987f3000e192c0b18a38800f192c00886730fea001c2618024800f001c037858a800f00c400980070ce61fd4008864b0c3e009662c8022800f00940918007008e19cc3f987390f6e00440198b19137e37540258002806700442f981fb1e3a2a645658ac522820f740308134804b001c02386730fe61edc00885f309aa0f541ee82e1137e18ac31881fb0cde140c27f805d15f9001e003866b063a00c40098033009a19cc00884d507aa308c6b780070fea17cc325805117de008c1a485f70572172416f80f7044200140608e0904b20092028c04d09aa17dc334848f201a213a026c5550cd60dba019c03100260d242fb82b9006619cc3f987390246060a025c4df07da04d2023c0110be6228a003c007006300442f986730fe61edc0fa855b0c6e1ce40b54011803a039c1a480110b16007e624818e8023012c33987f30f6e1ce40088647057600c402886830cd617bc45187c90c96007c274850900d226fc4528b250a6e0f7432a87e7008e12fc26084e7081e013419140698ce61fcc39c87b7014e0b64091822509a901465888b8305b22a6c1ee401f8062012c00882bb0ce61fd43f985ef0c96008c5c580b301c2014400f808d00d22e0a00fc6730fe6192c00f8077164901a62f7866b009600c432586730fea008c05987f317160384028808d03be2fa4496806880a3008c33987f11c4e003c4ef807d179900c633987f50fe60d242f7864b0bee3e6c01880230166003c0538ade80630d242fb8f9b1f1a308c00882cd0596191432386730ff21b0c2aa8173004a0a9c8998f81234603dc2fd817e802319cc3f987390f6e1fd41a4804b0c9600440288f8d00fe00c433386490a66153c2a8884b07aa1354097812d02d101fe2f78b8317be199c05989bf00463c742618bad024601fa028c0110692012c2f7866b003e436c0fa808f00a22e0c0ef850900d22fa2028c0110692007c86d81f500a2023e49685f70571007e4df88a900a1004633987f90f8a1fcc3db87f10692012c2f7864b0cfe14dc89783dd008e007c0468b111152229459285090caa008c03584bd0b9a1af459682c5058e0042046c6730fe61edc89783dd008e0f5429b867f0ff21f1439c87f10096192c0fc8d33011a23545bc88d90a12195403586bd0b9a0b045c0801198c617f4008408d8ce61fcc39c87f10cd617bc4578f1d03be19540918bd1123a2544034401f9f1a19cc3f9864b02c60f543358667003e003c3f887f30c96023c32a88ae803f0f543fc86c30fe61f2489c84e9098602342738b81081e007c63d88c6811f1fcc39c87f516f22f3478e80b30246021e4a88022809719ac04380568023012c008408d8b5e1922043c5f706823e6c0c7406b817201aa03fc5330dca212a03ec53700f3195414f40778caa12f4654406187b6137c0014059807e2eda015c0591f5100560158014808717a42e48b3f00862fe45f98bcf0ce6140c02a87f2808717a433f85c90cce01dc5958be717ba248c5bf8673003a19546b082bf1a7e1fcc5cc88110246023470c844b0e8e08fc0fa804312a20a9c15682b10df205243e7894b047a09041a5835106fe1a3c1388201006a05ec0508719096a30a4806806080ef17a433f807713be003c60a82bf0ce619544198d5f0fe61fe40468a8502461f24361845f1822057427340778bd2) (ReplayFast.packedGroup 5 0x3c2db914500e2002c65d80171ba2047411b81fb000a38444f98a2f1e5e032c17f829504ca03448f089888037001c00684e1004e003c04386a51d5209e4038801b00a63a841dd80448037001c35286610ae6006c35184030061009e0038ea9000e01c4013896b0cea133c7dd85b70b36402442e402789a625ac0294023a28a25ac04340158ebe34da006c007002a0c44271800d01de012c8b281430cee13340058d4f0cf6011c8a284d309c20df401390ad0046049c13580710606310403d8779007a35f2013c007002a0c44271800d01de012c1a28677099a002c8a2867b004e138415a8a590072049a006c0070096133400a86770d560c4400684e3228a19ec0e79099005601c4652838f02a900560038345009640a400a84e305c63aa200ac007002a237a025c0070096005427190990b8501361af80068097001c27184e1009625ac042804d010d012e003802709c6011c00184950295011e00384e30e41000e0018021804a3922001c021198e000c66640259c9600946694039800e1aac7628a36804f001c01184e309c212bc003827318fe138c1a3804b19ca19dc02388bd0072328424a839503d1008e0138006804300840118e468097001c7548047800e138c3558015184e170a01cc007068e40a42fc85f7000e138c266804b0cee002c0278051068e011c45e803903ba246c05182711776194465b404f800e01441a386ab009e009c1d640518096134c1a3839f03a5013e003804b0cee133402388bd1c2e138c1a38ce5071e01c4652856d0055012e00384e3008e237c763834709c233942578146808f001c00a84e305c500d601a913b0ace10240294035800e138c257403389c2001a016c0930065007601a85a2802b138411a8027068a005426685bb008e19ec27086ab0cc20eac1d89029003a099c00280710606047200ac0150b76011c33d86ab00a60d1434383ab052e012c016804f01563eca027c345238606240d3849501a1012e355867b068a012c016818c80971aac33d86610b76011c029859b0b1a0d1434384d5029640a401686470186099c12d805b03e500c60d785a2802b16ec023867b0d5602d405d80b9017a00542698053029639ac0188176802b19ec27086ab002a0d1405e80b9017602d41f180310755005633d86610526005200ec2f91df100562dd866109c219ec2db8047016a007400c8014803b02f402580b9017602d400e81670062478200ec0bd1f3e1334026801d0d4210042a48c28809b02f405c85a2809702f4029859d0809011e33d808a808b38446e881fb0265010e32286410b5a125c41e403b8cce2632019c097003900c60de8702805f))) (q (q (ReplayFast.packedGroup 4 0x347c0404b801a0bfa024c00d1e5d011e2318006808b003467640419dc2001a01ed0a9000d00e66268006806f1a9400340358cc6001a018c661000d00ae2db8006804f0034189401f8cf6001a00dc3491f9e063200bc0070122356a009ce03046608c46698fdb1c45001600384e3001a001c0138d4b09c200147dd8e33002e014c02480131a4236a40ba802b09aa06140d48246802f001c00680051f7638cc27080271a96005c33c801b197600dc01881b1216e073465c816d007a007c51889f5006a363408181290dda1bd438080391ae6065c773905507d6010201cc00d0072073201ec00d039a05b465c90b71a9600dc50d80351b1a040c09486ed0dea15746b9803986920b6a01ac16d036230e461d8c6502f6241c0be8d731a42034c34981010bce04a475d86f10a061b6404e4031800e00340028fbb1c6613846d4803102da14bc00f8bb88063001c6d48027000a3eec71984e10056037c00384e1000a3eec7198da90056009c00d8cbb006203746a58037002e19e463281811ae61a4c01a81010326074c2ac81291c2238dc37886f30b6a1c5436781b5055201d2018cda901ba352c01b8d2102ea00ac0c28c651ae6040409486f1078d00ae006852f003e262a00dc437002f3aa40034005800e3aa4003800d0036133433084e1004e) (ReplayFast.packedGroup 3 0x1645db80bf005a0bb400e4003800200cc25780110066000c09183030025000e001849524b100460028033003e0b7c7c78c7d1082008c042896b0106004405c801922e6050400a802108ad00760198037003900a600282f10b5600e2013c0270009000e002801f000500467d78010802f005c022400580660004257830300090096018802b21ad00866978308802f02540144013800a00040138025006e005c4b5801f09a6133c01085a700a60154021814b00ae376c009807080af309c0b94055a0823eca029c2ef0b41009600b80011f7600144b5801f004a134c72440078256001a006c00d1771014600680ca809f)) (q (ReplayFast.packedGroup 2 0x240064011800a000c26984cd0002002c7d783d500e2007c01a8011002600f401c801d1f3e16ac0248ca480270014019803706e20bc465280510036310400b800e8023001400184cd00163ebc038801f006600dc40e83ef07ce010401f803b1ff2151c0238379194a012c2d1400b800a000c01a84cd0016) (q (ReplayFast.packedGroup 1 0x3ebc038801f006600dc00084cd09a600440168fb5005232943bc82a700a2012c003804d009e006c620807b001e05d401781fb008a2074012802112c6) (ReplayFast.packedGroup 0 0x9c002800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28762 : (runProg 6 (evenMask 217) (s28762,get4 s28762 0) p28762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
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
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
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
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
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
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h102 h106 h107 h108 h110 h111 h120 h127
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
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R (R Z4842 u12 12) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1794,Z5819,Z1794,Z1794⟩,⟨(R u56 Z2829 56),(R Z7616 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4128 u84 84) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5006 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z6766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u1 Z389 1),Z4442,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R Z5313 u90 90),Z1386,Z1386⟩,⟨(R u62 Z2358 62),Z6927,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3441⟩,⟨⟨Z686,(R (R (R Z4740 u12 12) u76 76) u102 102),Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5537 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,Z7300,Z2633,Z2633⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3976 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R (R Z4872 u12 12) u76 76) u107 107),Z954,Z954⟩,⟨(R u108 Z1846 108),Z6007,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7717,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4267 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1172 71),(R (R Z5074 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z6811,Z2041,Z2041⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z436,(R Z4527 u102 102),Z436,Z436⟩,⟨Z1461,(R Z5347 u90 90),Z1461,Z1461⟩,⟨(R u111 (R u108 Z2485 108) 111),(R Z6996 u28 28),(R u111 (R u108 Z2485 108) 111),(R u111 (R u108 Z2485 108) 111)⟩,Z3505⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1650,Z5627,Z1650,Z1650⟩,⟨Z2655,Z7428,Z2655,Z2655⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4014 u12 12) u76 76) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1041,(R (R Z4905 u84 84) u90 90),Z1041,Z1041⟩,⟨Z1867,Z6611,Z1867,Z1867⟩,⟨(R u121 Z2957 121),(R Z7780 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4334 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5103 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2099 57),Z6849,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3333⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4631,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z5420 u102 102),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u121 Z2535 121),(R Z7093 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨Z794,(R (R (R Z4797 u12 12) u76 76) u90 90),Z794,Z794⟩,⟨(R u65 Z1689 65),Z5683,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7496,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4043 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1112 86),(R Z4955 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1928,Z6740,Z1928,Z1928⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z341 7),Z4391,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R (R Z5142 u84 84) u102 102),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6889,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3382⟩,⟨⟨Z632,Z4679,Z632,Z632⟩,⟨(R Z1579 u63 63),Z5484,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2589,Z7175,Z2589,Z2589⟩,Z3618⟩,⟨⟨(R u65 Z840 65),(R (R Z4820 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5736 u102 102),Z1735,Z1735⟩,⟨(R Z2769 u125 125),(R Z7578 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4847 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1815 u107 107),Z5826,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u127 Z2862 127),(R (R Z7650 u28 28) u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5023 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),Z6774,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z398 1),Z4455,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z5320 u90 90),Z1390,Z1390⟩,⟨(R u127 (R u111 Z2430 111) 127),(R Z6944 u52 52),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3447⟩,⟨⟨(R Z702 u110 110),(R (R Z4745 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1633,Z5560,Z1633,Z1633⟩,⟨(R Z2638 u52 52),Z7337,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z4878 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1852 108),Z6151,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u57 Z2938 57),(R Z7736 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4272 u90 90) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1187,(R (R Z5080 u84 84) u90 90),Z1187,Z1187⟩,⟨(R u56 Z2047 56),Z6822,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4535 u102 102),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1473,(R (R Z5366 u90 90) u102 102),Z1473,Z1473⟩,⟨(R u111 Z2489 111),Z7017,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3519⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1654,Z5639,Z1654,Z1654⟩,⟨Z2659,(R Z7448 u28 28),Z2659,Z2659⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4021 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1051 86),(R (R Z4912 u84 84) u107 107),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7810 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4352,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1274 121),(R Z5109 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351⟩,⟨⟨Z599,Z4649,Z599,Z599⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5435,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u121 Z2544 121),(R Z7105 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3593⟩,⟨⟨Z804,(R (R (R Z4804 u12 12) u76 76) u107 107),Z804,Z804⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,Z7515,Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1116 86),(R Z4968 u102 102),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1936,(R Z6746 u52 52),Z1936,Z1936⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R (R Z5159 u84 84) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6893,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z647,Z4695,Z647,Z647⟩,⟨(R u127 Z1588 127),(R Z5510 u102 102),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2599,Z7220,Z2599,Z2599⟩,Z3632⟩,⟨⟨(R u65 Z849 65),(R (R Z4826 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1752 106),(R Z5743 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7587,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,(R (R (R Z4853 u12 12) u76 76) u102 102),Z924,Z924⟩,⟨Z1819,Z5838,Z1819,Z1819⟩,⟨(R u127 Z2868 127),(R Z7692 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5032,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6788,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u65 Z418 65),Z4483,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R (R Z5329 u90 90) u102 102),Z1427,Z1427⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6964,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3469⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5573,Z1638,Z1638⟩,⟨Z2644,Z7378,Z2644,Z2644⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3994 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z4884 u12 12) u76 76),Z971,Z971⟩,⟨Z1856,(R Z6409 u28 28),Z1856,Z1856⟩,⟨(R u57 Z2942 57),(R (R Z7746 u28 28) u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u56 Z1202 56),(R (R Z5091 u84 84) u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2078 u102 102),(R Z6837 u52 52),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3318⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4595 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,(R (R Z5388 u90 90) u107 107),Z1487,Z1487⟩,⟨Z2500,Z7037,Z2500,Z2500⟩,Z3545⟩,⟨⟨Z758,(R (R (R Z4787 u12 12) u76 76) u90 90),Z758,Z758⟩,⟨Z1658,(R Z5656 u102 102),Z1658,Z1658⟩,⟨Z2663,Z7463,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),(R Z4917 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1897,Z6731,Z1897,Z1897⟩,Z3018⟩,⟨⟨(R u71 Z333 71),Z4371,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R (R Z5127 u84 84) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z6869,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3357⟩,⟨⟨Z615,Z4655,Z615,Z615⟩,⟨Z1556,(R Z5456 u102 102),Z1556,Z1556⟩,⟨(R u121 Z2551 121),Z7145,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩,⟨⟨(R Z809 u76 76),(R (R Z4808 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5720 u102 102) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2743,(R Z7526 u28 28),Z2743,Z2743⟩,Z3809⟩⟩,⟨⟨⟨Z157,(R Z4087 u107 107),Z157,Z157⟩,⟨(R u86 Z1123 86),Z4983,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1947,Z6751,Z1947,Z1947⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4407,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R Z5166 u84 84),Z1372,Z1372⟩,⟨Z2320,(R Z6899 u52 52),Z2320,Z2320⟩,Z3415⟩,⟨⟨Z654,Z4715,Z654,Z654⟩,⟨(R u127 Z1592 127),Z5517,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2608 u122 122),(R Z7250 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3644⟩,⟨⟨(R u65 Z856 65),(R (R Z4831 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u102 102),(R Z5792 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7591 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R (R Z4868 u12 12) u76 76) u107 107),Z938,Z938⟩,⟨(R (R Z1839 u44 44) u52 52),Z5959,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u56 Z2894 56),Z7707,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z247,(R Z4253 u90 90),Z247,Z247⟩,⟨(R u71 Z1165 71),Z5038,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6801,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u65 Z427 65),Z4507,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5336 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2475 u44 44) u47 47) u64 64),Z6976,(R (R (R Z2475 u44 44) u47 47) u64 64),(R (R (R Z2475 u44 44) u47 47) u64 64)⟩,Z3488⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1642,(R Z5602 u102 102),Z1642,Z1642⟩,⟨Z2648,Z7416,Z2648,Z2648⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4004 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4890 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z1861 108),(R Z6549 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z2947 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4307 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5097 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6841 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3325⟩,⟨⟨(R Z515 u12 12),(R Z4615 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1497 u125 125),(R Z5395 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2518 57),Z7077,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩,⟨⟨Z782,(R (R (R Z4792 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨(R u1 Z1672 1),(R Z5676 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2695,Z7474,Z2695,Z2695⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4034 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1105 86),(R (R Z4941 u90 90) u102 102),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1921 u102 102),Z6735,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z337 7),(R Z4380 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5136 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2209,Z6885,Z2209,Z2209⟩,Z3375⟩,⟨⟨Z623,Z4667,Z623,Z623⟩,⟨Z1565,(R Z5477 u107 107),Z1565,Z1565⟩,⟨(R Z2581 u52 52),Z7158,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3614⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4815 u12 12) u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R Z5728 u102 102),Z1718,Z1718⟩,⟨Z2761,(R Z7550 u52 52),Z2761,Z2761⟩,Z3826⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,⟨(R u86 Z1127 86),Z4995,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1977,Z6757,Z1977,Z1977⟩,(R u108 Z3114 108)⟩,⟨⟨(R u71 Z369 71),Z4423,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,(R Z5172 u84 84),Z1378,Z1378⟩,⟨(R u111 Z2336 111),Z6920,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3425⟩,⟨⟨(R Z676 u30 30),(R (R Z4736 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1598 127),(R (R Z5533 u102 102) u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2613,Z7273,Z2613,Z2613⟩,Z3651⟩,⟨⟨Z873,(R (R Z4836 u12 12) u76 76),Z873,Z873⟩,⟨Z1779,(R Z5805 u107 107),Z1779,Z1779⟩,⟨(R u126 (R u86 Z2816 86) 126),Z7598,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z897 86),(R (R Z4843 u12 12) u76 76),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1803,Z5821,Z1803,Z1803⟩,⟨(R u56 Z2831 56),(R Z7625 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4131 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5007 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),(R Z6769 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5316 u90 90) u102 102),Z1387,Z1387⟩,⟨(R u62 Z2362 62),(R Z6930 u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨Z689,(R (R (R Z4742 u12 12) u76 76) u107 107),Z689,Z689⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5538 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7305 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R (R (R Z4874 u12 12) u76 76) u107 107),Z956,Z956⟩,⟨Z1847,Z6073,Z1847,Z1847⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7725 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4268 u90 90),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z1174 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2042 56),Z6813,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z440,(R Z4529 u102 102),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z5357 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 (R u108 Z2486 108) 111),(R (R Z6999 u28 28) u52 52),(R u111 (R u108 Z2486 108) 111),(R u111 (R u108 Z2486 108) 111)⟩,Z3510⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1651,Z5628,Z1651,Z1651⟩,⟨Z2656,(R Z7434 u28 28),Z2656,Z2656⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4018 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),(R Z4906 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1871,Z6633,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z7789 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4335 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R Z5104 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6854 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3335⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4635,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),Z5425,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2538 121),(R Z7097 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3579⟩,⟨⟨Z798,(R (R Z4799 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7499 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4050 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1113 86),Z4958,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1929,Z6741,Z1929,Z1929⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z342 7),Z4392,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R (R Z5143 u84 84) u102 102),Z1358,Z1358⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6890,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3384⟩,⟨⟨Z635,Z4680,Z635,Z635⟩,⟨Z1580,Z5486,Z1580,Z1580⟩,⟨Z2590,(R Z7186 u52 52),Z2590,Z2590⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R (R Z4821 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),(R Z5738 u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2770 u125 125),Z7581,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z919,(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),Z919,Z919⟩,⟨(R Z1816 u107 107),Z5828,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2863,Z7668,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4147 u84 84) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6783 u28 28),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4463,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1391,(R Z5325 u90 90),Z1391,Z1391⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6949 u28 28),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3451⟩,⟨⟨(R Z703 u110 110),(R (R Z4746 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1634,Z5562,Z1634,Z1634⟩,⟨Z2640,Z7338,Z2640,Z2640⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z4879 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1853 108),(R Z6311 u28 28),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2939 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4278 u90 90) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1199,(R (R Z5081 u84 84) u90 90),Z1199,Z1199⟩,⟨(R u56 Z2050 56),(R Z6829 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4539 u102 102),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1475,(R (R Z5367 u90 90) u102 102),Z1475,Z1475⟩,⟨(R u108 Z2497 108),(R Z7020 u52 52),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3521⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1655,Z5641,Z1655,Z1655⟩,⟨Z2660,(R (R Z7451 u28 28) u52 52),Z2660,Z2660⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4022 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1053 86),(R Z4913 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1883,Z6715,Z1883,Z1883⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7825 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4356,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5111 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352⟩,⟨⟨Z602,Z4650,Z602,Z602⟩,⟨Z1553,(R Z5443 u102 102),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z7132 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩,⟨⟨(R Z806 u76 76),(R (R Z4805 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5717 u102 102) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z7520 u52 52),Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1118 86),Z4971,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1937,Z6747,Z1937,Z1937⟩,Z3071⟩,⟨⟨(R u71 Z362 71),Z4400,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R (R Z5161 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u47 47),Z6894,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3390⟩,⟨⟨Z651,Z4696,Z651,Z651⟩,⟨(R u127 Z1589 127),Z5513,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2602,Z7222,Z2602,Z2602⟩,Z3633⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4827 u12 12) u76 76) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1753 106),(R Z5748 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u62 Z2777 62),(R Z7588 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3895 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R (R (R Z4854 u12 12) u76 76) u102 102),Z926,Z926⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨(R u127 Z2869 127),(R (R Z7695 u28 28) u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4175 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5034,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R Z6791 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z421 65),Z4486,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5331 u90 90) u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u111 (R Z2449 u107 107) 111),Z6965,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3470⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,Z5590,Z1639,Z1639⟩,⟨Z2645,Z7404,Z2645,Z2645⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u12 12) u76 76),Z35,Z35⟩,⟨Z973,(R (R Z4885 u12 12) u76 76),Z973,Z973⟩,⟨(R u108 Z1858 108),(R Z6411 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z2944 57),(R Z7749 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4295 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u22 22),(R (R Z5093 u84 84) u107 107),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6838,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3319⟩,⟨⟨Z506,(R Z4603 u107 107),Z506,Z506⟩,⟨Z1490,(R Z5390 u90 90),Z1490,Z1490⟩,⟨Z2507,Z7048,Z2507,Z2507⟩,Z3547⟩,⟨⟨Z774,(R (R (R (R Z4788 u12 12) u76 76) u90 90) u102 102),Z774,Z774⟩,⟨Z1659,(R Z5657 u102 102),Z1659,Z1659⟩,⟨Z2664,Z7468,Z2664,Z2664⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4030 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z4937 u90 90),Z1075,Z1075⟩,⟨Z1914,Z6732,Z1914,Z1914⟩,(R u57 Z3020 57)⟩,⟨⟨Z334,Z4376,Z334,Z334⟩,⟨(R Z1282 u90 90),(R Z5130 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6876 u52 52),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3359⟩,⟨⟨Z618,Z4658,Z618,Z618⟩,⟨Z1558,(R Z5457 u102 102),Z1558,Z1558⟩,⟨Z2556,Z7147,Z2556,Z2556⟩,Z3610⟩,⟨⟨(R Z810 u76 76),(R (R Z4809 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1706,(R Z5725 u102 102),Z1706,Z1706⟩,⟨Z2744,(R (R Z7529 u28 28) u52 52),Z2744,Z2744⟩,Z3823⟩⟩,⟨⟨⟨Z160,Z4091,Z160,Z160⟩,⟨(R u86 Z1124 86),Z4984,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1948,Z6753,Z1948,Z1948⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4408,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5167 u84 84),Z1373,Z1373⟩,⟨(R Z2321 u47 47),Z6900,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3417⟩,⟨⟨Z657,Z4716,Z657,Z657⟩,⟨(R u127 Z1594 127),(R Z5521 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2610 u122 122),(R Z7252 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3645⟩,⟨⟨Z859,(R (R Z4832 u12 12) u76 76),Z859,Z859⟩,⟨Z1767,(R Z5796 u107 107),Z1767,Z1767⟩,⟨(R u62 Z2789 62),(R Z7592 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3973 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z4869 u12 12) u76 76) u107 107),Z940,Z940⟩,⟨(R (R Z1842 u44 44) u52 52),Z6001,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z7711,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4256 u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1167 71),Z5040,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R Z6804 u52 52),Z2030,Z2030⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R u65 Z428 65),Z4508,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5341 u90 90) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2477 u44 44) u47 47) u64 64),(R Z6982 u28 28),(R (R (R Z2477 u44 44) u47 47) u64 64),(R (R (R Z2477 u44 44) u47 47) u64 64)⟩,Z3498⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,(R Z5619 u107 107),Z1643,Z1643⟩,⟨Z2649,Z7418,Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4005 u12 12) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4892 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z1862 108),(R Z6551 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2948 57),(R (R Z7761 u28 28) u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4315,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5098 u84 84),Z1235,Z1235⟩,⟨Z2083,(R Z6843 u28 28),Z2083,Z2083⟩,Z3326⟩,⟨⟨Z519,Z4626,Z519,Z519⟩,⟨(R Z1498 u125 125),(R Z5398 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2521 57),(R Z7080 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3566⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4793 u12 12) u76 76) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5678 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2700,(R Z7481 u52 52),Z2700,Z2700⟩,Z3780⟩⟩,⟨⟨⟨Z87,(R (R Z4035 u12 12) u76 76),Z87,Z87⟩,⟨(R u86 Z1106 86),(R (R Z4943 u90 90) u107 107),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z1923,Z6737,Z1923,Z1923⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z338 7),(R Z4386 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1312 u28 28),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6886,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3376⟩,⟨⟨Z625,Z4675,Z625,Z625⟩,⟨Z1574,(R Z5479 u107 107),Z1574,Z1574⟩,⟨(R Z2582 u52 52),(R Z7165 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3615⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1724,(R Z5730 u102 102),Z1724,Z1724⟩,⟨Z2764,(R Z7559 u52 52),Z2764,Z2764⟩,Z3827⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4103,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u86 Z1128 86),(R (R Z5003 u102 102) u107 107),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u71 Z370 71),(R Z4427 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,(R Z5173 u84 84),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z6924,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3427⟩,⟨⟨Z680,(R (R Z4737 u12 12) u76 76),Z680,Z680⟩,⟨Z1600,(R Z5534 u102 102),Z1600,Z1600⟩,⟨Z2625,(R Z7276 u52 52),Z2625,Z2625⟩,Z3654⟩,⟨⟨Z879,(R (R (R Z4838 u12 12) u76 76) u102 102),Z879,Z879⟩,⟨Z1787,(R Z5809 u107 107),Z1787,Z1787⟩,⟨Z2825,Z7605,Z2825,Z2825⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z909 86),(R (R Z4844 u12 12) u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R Z1813 u107 107),Z5823,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2832 56),(R Z7632 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4135 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R Z5008 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6770,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u1 Z395 1),Z4447,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1388,(R (R Z5318 u90 90) u107 107),Z1388,Z1388⟩,⟨(R u62 Z2364 62),(R Z6936 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩,⟨⟨(R Z700 u110 110),(R (R Z4743 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5553 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2635 u52 52),(R Z7322 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R (R Z4876 u12 12) u76 76),Z958,Z958⟩,⟨(R u108 Z1849 108),Z6075,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2935 57),(R Z7732 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4269 u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1175 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2044 56),(R Z6816 u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z446,(R Z4531 u102 102),Z446,Z446⟩,⟨(R Z1470 u30 30),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 (R u108 Z2487 108) 111),Z7002,(R u111 (R u108 Z2487 108) 111),(R u111 (R u108 Z2487 108) 111)⟩,Z3512⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z5630,Z1652,Z1652⟩,⟨Z2657,Z7437,Z2657,Z2657⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4019 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R Z4908 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1873,Z6635,Z1873,Z1873⟩,⟨(R u121 Z2962 121),Z7798,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4342,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),(R (R Z5106 u84 84) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6858,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3337⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4636,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5429,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u121 Z2541 121),Z7100,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩,⟨⟨Z799,(R (R Z4800 u12 12) u76 76),Z799,Z799⟩,⟨(R u65 Z1694 65),Z5687,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7502 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1114 86),Z4959,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1931,Z6742,Z1931,Z1931⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z343 7),Z4394,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R (R Z5144 u84 84) u102 102),Z1361,Z1361⟩,⟨(R u108 Z2285 108),(R Z6891 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3385⟩,⟨⟨Z644,Z4686,Z644,Z644⟩,⟨(R u127 Z1583 127),Z5488,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2596,Z7195,Z2596,Z2596⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R (R Z4822 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z5739 u102 102),Z1741,Z1741⟩,⟨(R Z2771 u125 125),Z7583,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R (R (R Z4851 u12 12) u76 76) u102 102),Z921,Z921⟩,⟨(R Z1817 u107 107),Z5830,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2865 127),Z7673,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z6785,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z402 1),(R Z4480 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1392,(R Z5327 u90 90),Z1392,Z1392⟩,⟨(R u127 (R u111 Z2437 111) 127),(R Z6957 u52 52),(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3452⟩,⟨⟨(R Z704 u110 110),(R (R Z4747 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1635,Z5564,Z1635,Z1635⟩,⟨Z2642,(R Z7357 u28 28),Z2642,Z2642⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3990 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R Z4881 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1854,Z6331,Z1854,Z1854⟩,⟨(R u57 Z2940 57),(R Z7741 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4279 u90 90) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1200 56),(R (R Z5083 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2052,Z6832,Z2052,Z2052⟩,(R u126 Z3306 126)⟩,⟨⟨(R u106 Z473 106),(R Z4540 u102 102),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1476,(R (R Z5368 u90 90) u102 102),Z1476,Z1476⟩,⟨(R u108 Z2498 108),Z7026,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3522⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1656,(R (R Z5654 u102 102) u107 107),Z1656,Z1656⟩,⟨Z2661,Z7454,Z2661,Z2661⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4023 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1054 86),(R Z4914 u84 84),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1893,Z6726,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7848 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4363,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),(R (R Z5116 u84 84) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6867 u52 52),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3353⟩,⟨⟨Z605,Z4651,Z605,Z605⟩,⟨Z1554,Z5446,Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩,⟨⟨(R Z807 u76 76),(R (R Z4806 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),(R (R Z5718 u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2740,(R Z7524 u28 28),Z2740,Z2740⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4078 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1119 86),Z4972,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1940,Z6748,Z1940,Z1940⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4403,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,(R (R Z5163 u84 84) u107 107),Z1368,Z1368⟩,⟨(R Z2318 u47 47),Z6895,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3412⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨Z1590,Z5515,Z1590,Z1590⟩,⟨Z2605,Z7241,Z2605,Z2605⟩,Z3635⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1754,(R Z5790 u107 107),Z1754,Z1754⟩,⟨(R u62 Z2780 62),(R Z7589 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z928,(R (R (R Z4855 u12 12) u76 76) u102 102),Z928,Z928⟩,⟨Z1825,Z5841,Z1825,Z1825⟩,⟨(R Z2874 u120 120),Z7698,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z6796 u28 28),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u65 Z422 65),Z4487,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5332 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R Z6969 u52 52),Z2454,Z2454⟩,Z3471⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5600 u102 102),Z1640,Z1640⟩,⟨Z2646,(R Z7409 u52 52),Z2646,Z2646⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3999 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R Z4887 u12 12) u76 76),Z976,Z976⟩,⟨(R u108 Z1859 108),(R Z6443 u52 52),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2945 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4296 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u86 Z1210 86),(R Z5094 u84 84),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6839 u28 28),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3321⟩,⟨⟨Z512,(R Z4607 u107 107),Z512,Z512⟩,⟨(R Z1495 u125 125),(R Z5391 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2509 57),Z7055,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩,⟨⟨(R Z779 u12 12),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5659 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7469,Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4032 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1103 86),(R Z4938 u90 90),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1919 u102 102),Z6733,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z335 7),(R Z4377 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1296,(R Z5131 u84 84),Z1296,Z1296⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6883 u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3372⟩,⟨⟨Z620,Z4659,Z620,Z620⟩,⟨Z1559,(R Z5458 u102 102),Z1559,Z1559⟩,⟨Z2560,Z7153,Z2560,Z2560⟩,Z3611⟩,⟨⟨Z811,(R (R Z4811 u12 12) u76 76),Z811,Z811⟩,⟨Z1712,(R Z5726 u102 102),Z1712,Z1712⟩,⟨Z2757,(R Z7530 u28 28),Z2757,Z2757⟩,Z3824⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4094,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1125 86),(R Z4991 u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1949,(R Z6754 u28 28),Z1949,Z1949⟩,(R u108 Z3105 108)⟩,⟨⟨(R u71 Z367 71),Z4415,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R Z5168 u84 84),Z1375,Z1375⟩,⟨(R u111 Z2332 111),Z6910,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3422⟩,⟨⟨Z663,(R (R (R Z4733 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨(R u127 Z1595 127),Z5524,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2611 u122 122),(R (R Z7255 u28 28) u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3647⟩,⟨⟨Z864,(R (R Z4833 u12 12) u76 76),Z864,Z864⟩,⟨Z1770,(R Z5802 u107 107),Z1770,Z1770⟩,⟨(R u126 Z2803 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3974 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R (R Z4870 u12 12) u76 76) u107 107),Z942,Z942⟩,⟨(R (R Z1844 u44 44) u52 52),Z6003,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z7713,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z269,(R Z4260 u90 90),Z269,Z269⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2031,(R Z6808 u28 28),Z2031,Z2031⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z4520 u102 102) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5343 u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6985,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3500⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1646,Z5625,Z1646,Z1646⟩,⟨Z2651,(R Z7421 u52 52),Z2651,Z2651⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4006 u12 12) u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z4896 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1863,(R (R Z6563 u28 28) u52 52),Z1863,Z1863⟩,⟨(R u121 Z2955 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4316,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5100 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3327⟩,⟨⟨Z531,Z4627,Z531,Z531⟩,⟨(R Z1499 u125 125),(R Z5401 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2522 57),Z7088,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3568⟩,⟨⟨Z787,(R (R (R Z4794 u12 12) u76 76) u90 90),Z787,Z787⟩,⟨(R u1 Z1675 1),Z5680,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2706,(R Z7491 u28 28),Z2706,Z2706⟩,Z3782⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u12 12) u76 76),Z88,Z88⟩,⟨(R u86 Z1107 86),(R Z4944 u90 90),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1925,(R Z6738 u28 28),Z1925,Z1925⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z339 7),(R Z4387 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5140 u84 84) u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6887,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3378⟩,⟨⟨Z628,Z4676,Z628,Z628⟩,⟨(R Z1577 u63 63),Z5481,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2584 u52 52),Z7166,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3616⟩,⟨⟨(R u1 Z825 1),(R (R Z4818 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1725,(R Z5732 u102 102),Z1725,Z1725⟩,⟨(R Z2766 u125 125),(R Z7566 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4107,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R Z5004 u102 102),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z6762 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3119 u122 122)⟩,⟨⟨Z386,(R Z4435 u107 107),Z386,Z386⟩,⟨Z1381,(R Z5174 u84 84),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z6925,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3428⟩,⟨⟨Z681,(R (R Z4738 u12 12) u76 76),Z681,Z681⟩,⟨Z1606,(R Z5535 u102 102),Z1606,Z1606⟩,⟨Z2629,(R Z7285 u52 52),Z2629,Z2629⟩,Z3658⟩,⟨⟨Z880,(R (R (R Z4840 u12 12) u76 76) u107 107),Z880,Z880⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨(R u56 Z2826 56),Z7607,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4845 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1814,Z5824,Z1814,Z1814⟩,⟨(R Z2851 u63 63),Z7636,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z194,(R Z4136 u84 84),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5010 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),Z6772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u1 Z396 1),Z4451,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1389,(R Z5319 u90 90),Z1389,Z1389⟩,⟨(R u62 Z2368 62),Z6939,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3446⟩,⟨⟨(R Z701 u110 110),(R (R Z4744 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5559,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z7335,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3985 u12 12) u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z4877 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1850,Z6149,Z1850,Z1850⟩,⟨(R u57 Z2936 57),(R Z7734 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4271 u90 90) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1182,Z1182⟩,⟨(R u56 Z2046 56),(R Z6819 u28 28),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z461 u12 12),(R Z4532 u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1472 u30 30),(R (R Z5365 u90 90) u102 102),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2488 111),Z7016,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3517⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1653,Z5632,Z1653,Z1653⟩,⟨Z2658,(R Z7446 u28 28),Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4020 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R (R Z4910 u84 84) u102 102),Z1049,Z1049⟩,⟨Z1876,(R Z6681 u52 52),Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R Z7801 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4348,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1254 57),(R Z5107 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6861 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3339⟩,⟨⟨(R Z545 u107 107),Z4643,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1542 126),(R Z5432 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z7102,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩,⟨⟨Z800,(R (R Z4801 u12 12) u76 76),Z800,Z800⟩,⟨(R u65 Z1695 65),Z5689,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7512 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1115 86),Z4960,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1935,Z6743,Z1935,Z1935⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z344 7),Z4396,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R (R Z5157 u84 84) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6892,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3386⟩,⟨⟨Z646,Z4687,Z646,Z646⟩,⟨(R u127 Z1586 127),Z5497,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2598,(R Z7217 u28 28),Z2598,Z2598⟩,Z3627⟩,⟨⟨(R u65 Z847 65),(R (R Z4824 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1746 106),(R Z5741 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2772,(R Z7586 u52 52),Z2772,Z2772⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,(R (R (R Z4852 u12 12) u76 76) u102 102),Z922,Z922⟩,⟨Z1818,Z5833,Z1818,Z1818⟩,⟨(R u127 Z2866 127),(R Z7690 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5031,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z415 65),Z4481,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5328 u90 90),Z1393,Z1393⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6961 u28 28),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3458⟩,⟨⟨Z705,(R (R Z4749 u12 12) u76 76),Z705,Z705⟩,⟨Z1637,Z5566,Z1637,Z1637⟩,⟨Z2643,(R (R Z7360 u28 28) u52 52),Z2643,Z2643⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3992 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z4883 u12 12) u76 76),Z969,Z969⟩,⟨(R u108 Z1855 108),(R Z6343 u52 52),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2941 57),(R Z7743 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4286 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1201 56),(R Z5089 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6834,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3317⟩,⟨⟨(R u106 Z484 106),(R Z4547 u102 102),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1485,(R (R Z5371 u90 90) u102 102),Z1485,Z1485⟩,⟨(R u108 Z2499 108),(R Z7029 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3524⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1657,(R Z5655 u102 102),Z1657,Z1657⟩,⟨Z2662,Z7461,Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4024 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1056 86),(R Z4915 u84 84),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1894,(R Z6729 u52 52),Z1894,Z1894⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z332 71),Z4364,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),(R Z5119 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6868,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3355⟩,⟨⟨Z609,Z4654,Z609,Z609⟩,⟨Z1555,Z5452,Z1555,Z1555⟩,⟨(R u121 Z2550 121),Z7140,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3606⟩,⟨⟨Z808,(R (R Z4807 u12 12) u76 76),Z808,Z808⟩,⟨(R u65 Z1703 65),(R (R Z5719 u102 102) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2741,(R Z7525 u28 28),Z2741,Z2741⟩,Z3808⟩⟩,⟨⟨⟨Z141,(R Z4079 u102 102),Z141,Z141⟩,⟨(R u86 Z1121 86),Z4973,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1945,Z6750,Z1945,Z1945⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4404,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z5165 u84 84),Z1369,Z1369⟩,⟨(R Z2319 u47 47),Z6896,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3413⟩,⟨⟨Z653,Z4704,Z653,Z653⟩,⟨Z1591,Z5516,Z1591,Z1591⟩,⟨(R Z2607 u122 122),Z7243,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3642⟩,⟨⟨(R u65 Z854 65),(R (R Z4830 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),(R Z5791 u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7590 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3939 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z4857 u12 12) u76 76) u102 102),Z935,Z935⟩,⟨Z1831,Z5957,Z1831,Z1831⟩,⟨(R u56 Z2888 56),Z7705,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5037,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z6799,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨(R u65 Z424 65),Z4499,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5333 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2469,Z6975,Z2469,Z2469⟩,Z3472⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,(R Z5601 u102 102),Z1641,Z1641⟩,⟨Z2647,(R Z7413 u28 28),Z2647,Z2647⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4002 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R Z4889 u12 12) u76 76),Z982,Z982⟩,⟨Z1860,(R Z6527 u52 52),Z1860,Z1860⟩,⟨(R u57 Z2946 57),(R Z7754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4299 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u86 Z1222 86),(R Z5096 u84 84),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R Z2081 u120 120),(R Z6840 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3323⟩,⟨⟨(R Z514 u12 12),(R Z4614 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1496 u125 125),(R Z5392 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),(R Z7066 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3563⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4791 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5661 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2694,(R Z7472 u52 52),Z2694,Z2694⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4033 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1104 86),(R Z4939 u90 90),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z1920 u102 102),Z6734,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z336 7),(R Z4379 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5132 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2204,Z6884,Z2204,Z2204⟩,Z3373⟩,⟨⟨Z621,Z4666,Z621,Z621⟩,⟨Z1564,(R Z5475 u107 107),Z1564,Z1564⟩,⟨Z2570,(R Z7156 u52 52),Z2570,Z2570⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z4814 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1713,(R Z5727 u102 102),Z1713,Z1713⟩,⟨Z2758,Z7547,Z2758,Z2758⟩,Z3825⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4095,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1126 86),Z4994,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1950,Z6756,Z1950,Z1950⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z368 71),Z4416,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R Z5170 u84 84),Z1376,Z1376⟩,⟨(R u111 Z2334 111),Z6919,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3424⟩,⟨⟨Z665,(R (R (R Z4735 u12 12) u76 76) u90 90),Z665,Z665⟩,⟨(R u127 Z1597 127),Z5525,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2612 u122 122),Z7267,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3649⟩,⟨⟨Z868,(R (R Z4834 u12 12) u76 76),Z868,Z868⟩,⟨Z1773,(R Z5803 u107 107),Z1773,Z1773⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z7596 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3975 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R (R Z4871 u12 12) u76 76) u107 107),Z943,Z943⟩,⟨Z1845,Z6005,Z1845,Z1845⟩,⟨(R u56 (R Z2901 u52 52) 56),(R Z7716 u52 52),(R u56 (R Z2901 u52 52) 56),(R u56 (R Z2901 u52 52) 56)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4263 u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1171 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2038 56),Z6810,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R u65 Z431 65),(R Z4526 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5345 u90 90),Z1447,Z1447⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6994 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3501⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z5626,Z1649,Z1649⟩,⟨Z2652,Z7427,Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4007 u12 12) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z4899 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u108 Z1864 108),Z6609,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z2956 121),Z7777,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5102 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2097 57),(R Z6847 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3328⟩,⟨⟨(R Z540 u76 76),Z4628,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1530 126),(R Z5406 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2524 57),Z7090,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3570⟩,⟨⟨Z788,(R (R (R Z4795 u12 12) u76 76) u90 90),Z788,Z788⟩,⟨Z1680,Z5682,Z1680,Z1680⟩,⟨(R Z2713 u120 120),Z7494,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4042 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1108 86),(R Z4945 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1926,Z6739,Z1926,Z1926⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z340 7),(R Z4388 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R Z5141 u84 84) u102 102),Z1341,Z1341⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6888,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3380⟩,⟨⟨Z631,Z4678,Z631,Z631⟩,⟨(R Z1578 u63 63),Z5482,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2586 u52 52),Z7174,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3617⟩,⟨⟨(R u1 Z827 1),(R (R Z4819 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1734 u42 42),(R Z5734 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2767 u125 125),(R Z7568 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4115,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),(R Z5005 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z387,Z4439,Z387,Z387⟩,⟨Z1384,(R Z5179 u84 84),Z1384,Z1384⟩,⟨(R u62 Z2356 62),Z6926,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3430⟩,⟨⟨Z683,(R (R Z4739 u12 12) u76 76),Z683,Z683⟩,⟨Z1614,(R Z5536 u102 102),Z1614,Z1614⟩,⟨Z2632,Z7294,Z2632,Z2632⟩,Z3661⟩,⟨⟨Z884,(R (R Z4841 u12 12) u76 76),Z884,Z884⟩,⟨Z1791,Z5818,Z1791,Z1791⟩,⟨(R u56 Z2828 56),Z7613,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28762 ok28762)
